import OMAStatements.S_mo_364189

/-!
# Proof of `mo-364189`: Intersection equals product for two determinantal ideals

Given a field `K` and `1 ≤ k ≤ n ≤ m`, let `M` be the generic `n × m` matrix over `K`,
`J₁ = I_n(M')` (maximal minors omitting column `k - 1`), and `J₂ = I_k(M_k)` (maximal minors of
columns `0..k-1`). We prove `J₁ ⊓ J₂ = J₁ * J₂`.

## Strategy
1. For `m = n`, every `c : Fin n → Fin n` avoiding `k - 1` is non-injective, so `J₁ = ⊥`.
2. For `m > n`, apply the cyclic column permutation sending column `k - 1` to `0`, `0..k-2` to
   `1..k-1`, and `k..m-1` to `k..m-1`. This shifts `J₁` to `J₁' = I_n(cols 1..m-1)` and `J₂` to
   `J₂' = I_k(cols 0..k-1)`.
3. Under row-major lexicographic order (`MonomialOrder.lex` on `Fin n ×ₗ Fin m`):
   - Every strictly increasing `n × n` minor of `J₁'` is monic with diagonal leading monomial
     supported in `{(i, j) | i < j}`.
   - Every strictly increasing `k × k` minor of `J₂'` is monic with diagonal leading monomial
     supported in `{(i, j) | j ≤ i}`.
4. By strong induction on `r + s`, every homogeneous diagonal-free polynomial in
   `MvPolynomial (Fin r × Fin s) K` vanishing on all rank-`≤ (r - 1)` matrix products `A * B`
   is identically zero (using `Matrix.adjugate` when `X (0, 0)` is absent and `t`-weighted block
   products in `Polynomial (MvPolynomial _ K)` when `X (0, 0)` is present).
5. Combining `MonomialOrder.div`, homogeneity, and (4) (directly for `J₁'`, transposed for `J₂'`)
   shows that every nonzero `f ∈ J₁'` (resp. `J₂'`) has leading monomial divisible by some
   generator of `J₁'` (resp. `J₂'`). Since their supports `{i < j}` and `{j ≤ i}` are disjoint,
   well-founded induction on `lex.toSyn (lex.degree f)` gives `J₁' ⊓ J₂' = J₁' * J₂'`.
-/

namespace OMA.P_mo_364189

open MvPolynomial Matrix Finset
open scoped MonomialOrder

/-! ### Section 1: Rank-`(r - 1)` minor vanishing -/

private lemma det_mul_eq_zero_of_lt {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin r) (Fin (r - 1)) R) (B : Matrix (Fin (r - 1)) (Fin r) R) :
    (A * B).det = 0 := by
  let jlast : Fin r := ⟨r - 1, by omega⟩
  let A' : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j => if h : j.val < r - 1 then A i ⟨j.val, h⟩ else 0
  let B' : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j => if h : i.val < r - 1 then B ⟨i.val, h⟩ j else 0
  have hmul : A' * B' = A * B := by
    ext i j
    simp only [Matrix.mul_apply, A', B', Matrix.of_apply]
    have hsum :
        ∑ x : Fin r, (if h : x.val < r - 1 then A i ⟨x.val, h⟩ else 0) *
            (if h : x.val < r - 1 then B ⟨x.val, h⟩ j else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.val < r - 1),
            (if h : x.val < r - 1 then A i ⟨x.val, h⟩ else 0) *
              (if h : x.val < r - 1 then B ⟨x.val, h⟩ j else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    rw [hsum]
    refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro y _
      refine ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, ?_⟩
      exact Fin.ext rfl
    · intro x hx
      have hlt : x.val < r - 1 := (Finset.mem_filter.mp hx).2
      simp [hlt]
  rw [← hmul, Matrix.det_mul]
  have hA' : A'.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero jlast
    intro i
    simp [A', jlast]
  rw [hA', zero_mul]

/-- The ideal of maximal (`r × r`) minors of the generic `r × s` matrix over `K`. -/
private noncomputable def maxMinorsIdeal (K : Type) [Field K] (r s : ℕ) :
    Ideal (MvPolynomial (Fin r × Fin s) K) :=
  Ideal.span {p | ∃ c : Fin r → Fin s,
    p = (Matrix.of fun i j : Fin r => (X (i, c j) : MvPolynomial (Fin r × Fin s) K)).det}

private lemma aeval_maxMinor_mul_eq_zero {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {r s : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin r) (Fin (r - 1)) R) (B : Matrix (Fin (r - 1)) (Fin s) R)
    {f : MvPolynomial (Fin r × Fin s) K} (hf : f ∈ maxMinorsIdeal K r s) :
    aeval (fun p : Fin r × Fin s => (A * B) p.1 p.2) f = 0 := by
  let φ : MvPolynomial (Fin r × Fin s) K →+* R :=
    (aeval (fun p : Fin r × Fin s => (A * B) p.1 p.2)).toRingHom
  change φ f = 0
  have hle : maxMinorsIdeal K r s ≤ RingHom.ker φ := by
    rw [maxMinorsIdeal, Ideal.span_le]
    rintro p ⟨c, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change aeval (fun p : Fin r × Fin s => (A * B) p.1 p.2) _ = 0
    rw [AlgHom.map_det]
    have hmat :
        (aeval (fun p : Fin r × Fin s => (A * B) p.1 p.2)).mapMatrix
            (Matrix.of fun i j : Fin r => (X (i, c j) : MvPolynomial (Fin r × Fin s) K)) =
        A * Matrix.of (fun t j => B t (c j)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmat]
    exact det_mul_eq_zero_of_lt hr A (Matrix.of fun t j => B t (c j))
  exact RingHom.mem_ker.mp (hle hf)

/-! ### Section 2: Polynomial and `MvPolynomial` coefficient extraction helpers -/

private lemma poly_natDegree_prod_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ι → ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_mul_le)
      (add_le_add (hd a (Finset.mem_insert_self a s))
        (ih fun i hi => hd i (Finset.mem_insert_of_mem hi)))

private lemma poly_coeff_mul_of_natDegree_le {R : Type*} [CommRing R]
    {p q : Polynomial R} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hia : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hia), zero_mul]
    · have hjb : b < j := by
        by_contra hle
        apply hne
        ext <;> dsimp <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hjb), mul_zero]
  · intro hab
    exfalso
    exact hab (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma poly_coeff_pow_of_natDegree_le {R : Type*} [CommRing R]
    {p : Polynomial R} {d k : ℕ} (hp : p.natDegree ≤ d) :
    (p ^ k).coeff (k * d) = (p.coeff d) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show (k + 1) * d = k * d + d by ring]
    have hpow : (p ^ k).natDegree ≤ k * d :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hp)
    rw [poly_coeff_mul_of_natDegree_le hpow hp, ih]

private lemma poly_coeff_prod_of_natDegree_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ι → ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      poly_natDegree_prod_le s f d fun i hi => hd i (Finset.mem_insert_of_mem hi)
    rw [poly_coeff_mul_of_natDegree_le (hd a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hd i (Finset.mem_insert_of_mem hi)]

private lemma isHomogeneous_sum_eq {K : Type} [Field K] {σ : Type*} {D : ℕ}
    {h : MvPolynomial σ K} (hh : h.IsHomogeneous D) {e : σ →₀ ℕ} (he : e ∈ h.support) :
    ∑ i ∈ e.support, e i = D := by
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
  exact hh (MvPolynomial.mem_support_iff.mp he)

private lemma aeval_homogeneous_smul {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {σ : Type*} {D : ℕ} {h : MvPolynomial σ K} (hh : h.IsHomogeneous D)
    (g : R) (v : σ → R) :
    aeval (fun i => g * v i) h = g ^ D * aeval v h := by
  conv_lhs => rw [h.as_sum]
  conv_rhs => rw [h.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ i ∈ e.support, e i = D := isHomogeneous_sum_eq hh he
  simp only [aeval_monomial, Finsupp.prod]
  rw [Finset.prod_congr rfl (fun i _ => mul_pow g (v i) (e i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma aeval_congr_of_support {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {σ : Type*} {h : MvPolynomial σ K} {u v : σ → R}
    (huv : ∀ e ∈ h.support, ∀ i ∈ e.support, u i = v i) :
    aeval u h = aeval v h := by
  conv_lhs => rw [h.as_sum]
  conv_rhs => rw [h.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [aeval_monomial, Finsupp.prod]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [huv e he i hi]

private lemma coeff_coeff_sumAlgEquiv {K : Type} [Field K] {α β : Type}
    (p : MvPolynomial (α ⊕ β) K) (c : α →₀ ℕ) (e : β →₀ ℕ) :
    coeff e (coeff c (sumAlgEquiv K α β p)) =
      coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)) p := by
  simp [sumAlgEquiv, coeff, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private lemma mapDomain_equivMapDomain_symm {α β : Type*} (e : α ≃ β) (x : β →₀ ℕ) :
    Finsupp.mapDomain e (Finsupp.equivMapDomain e.symm x) = x := by
  ext b
  rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]

private lemma degree_sumFinsupp_symm {α β : Type*} [Fintype α] [Fintype β]
    (c : α →₀ ℕ) (e : β →₀ ℕ) :
    (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)).degree = c.degree + e.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  rfl

/-- Evaluating a polynomial in `MvPolynomial (α ⊕ β) K` by keeping `α` as variables and mapping `β`
to `MvPolynomial γ K` yields `0` iff each `α`-slice vanishes under the `β`-evaluation. -/
private lemma aeval_sum_eq_zero_iff {K : Type} [Field K] {α β γ : Type}
    (v : β → MvPolynomial γ K) (p : MvPolynomial (α ⊕ β) K) :
    aeval (Sum.elim (fun a => (X (Sum.inl a) : MvPolynomial (α ⊕ γ) K))
      (fun b => rename Sum.inr (v b))) p = 0 ↔
    ∀ d : α →₀ ℕ,
      aeval v (coeff d (sumAlgEquiv K α β p)) = 0 := by
  let ψ : MvPolynomial α (MvPolynomial β K) →ₐ[K] MvPolynomial α (MvPolynomial γ K) :=
    (MvPolynomial.mapAlgHom (aeval v)).restrictScalars K
  let eL : MvPolynomial (α ⊕ β) K ≃ₐ[K] MvPolynomial α (MvPolynomial β K) := sumAlgEquiv K α β
  let eR : MvPolynomial (α ⊕ γ) K ≃ₐ[K] MvPolynomial α (MvPolynomial γ K) := sumAlgEquiv K α γ
  have hcomp :
      eR.toAlgHom.comp (aeval (Sum.elim (fun a => (X (Sum.inl a) : MvPolynomial (α ⊕ γ) K))
        (fun b => rename Sum.inr (v b)))) = ψ.comp eL.toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (a | b)
    · simp [eL, eR, ψ]
    · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, Sum.elim_inr]
      have h1 : eR (rename Sum.inr (v b)) = C (v b) := by
        have := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr (R := K) (S₁ := α) (S₂ := γ)) (v b)
        simpa [eR, IsScalarTower.toAlgHom_apply, algebraMap_eq] using this
      change eR (rename Sum.inr (v b)) = ψ (eL (X (Sum.inr b)))
      rw [h1]
      simp [eL, ψ]
  have heq :
      eR (aeval (Sum.elim (fun a => (X (Sum.inl a) : MvPolynomial (α ⊕ γ) K))
        (fun b => rename Sum.inr (v b))) p) = ψ (eL p) :=
    AlgHom.congr_fun hcomp p
  constructor
  · intro h d
    have h0 : ψ (eL p) = 0 := by rw [← heq, h, map_zero]
    have hc := congrArg (coeff d) h0
    simpa [ψ, eL, MvPolynomial.coeff_map] using hc
  · intro h
    apply eR.injective
    rw [heq, map_zero]
    apply MvPolynomial.ext
    intro d
    simpa [ψ, eL, MvPolynomial.coeff_map] using h d

/-! ### Section 3: Standard-monomial vanishing theorem (`std_vanish_of_eval_rank_lt`) -/

/-- A monomial `e : (Fin r × Fin s) →₀ ℕ` is diagonal-free if no strictly increasing
`c : Fin r → Fin s` has `e (i, c i) ≥ 1` for all `i`. -/
private def IsDiagFree {r s : ℕ} (e : (Fin r × Fin s) →₀ ℕ) : Prop :=
  ∀ c : Fin r → Fin s, StrictMono c → ∃ i : Fin r, e (i, c i) = 0

/-- Generic rank-`(r - 1)` vanishing on homogeneous diagonal-free polynomials forces `h = 0`. -/
private theorem std_vanish_of_eval_rank_lt {K : Type} [Field K] :
    ∀ N r s : ℕ, r + s ≤ N → 1 ≤ r → r ≤ s →
      ∀ (D : ℕ) (h : MvPolynomial (Fin r × Fin s) K),
        h.IsHomogeneous D →
        (∀ e ∈ h.support, IsDiagFree e) →
        (∀ (R : Type) [CommRing R] [Algebra K R]
          (A : Matrix (Fin r) (Fin (r - 1)) R) (B : Matrix (Fin (r - 1)) (Fin s) R),
          aeval (fun p : Fin r × Fin s => (A * B) p.1 p.2) h = 0) →
        h = 0 := by
  intro N
  induction N with
  | zero =>
    intro r _ hN hr
    omega
  | succ N ih =>
    intro r s hN hr hrs D h hhom hfree heval
    by_cases hr1 : r = 1
    · -- Base case r = 1
      subst hr1
      have hsupp0 : ∀ e ∈ h.support, e = 0 := by
        intro e he
        ext ⟨i, j⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hsm : StrictMono (fun _ : Fin 1 => j) := fun a b hab => by omega
        obtain ⟨i', hi'⟩ := hfree e he (fun _ => j) hsm
        have hi'0 : i' = 0 := Subsingleton.elim i' 0
        simpa [hi'0] using hi'
      have hC : h = C (h.coeff 0) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [coeff_C, if_neg (Ne.symm he)]
          by_contra hne
          exact he (hsupp0 e (mem_support_iff.mpr hne))
      have h0 := heval K (0 : Matrix (Fin 1) (Fin 0) K) (0 : Matrix (Fin 0) (Fin s) K)
      rw [hC, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
      rw [hC, h0, map_zero]
    · -- Inductive step 2 ≤ r, s ≥ r
      by_contra hhne
      have hsupp_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hhne
      have hr2 : 2 ≤ r := by omega
      let p00 : Fin r × Fin s := (⟨0, by omega⟩, ⟨0, by omega⟩)
      set d : ℕ := h.support.sup (fun e => e p00)
      have hd_le : ∀ e ∈ h.support, e p00 ≤ d := fun e he => Finset.le_sup (f := fun e => e p00) he
      by_cases hd0 : d = 0
      · -- Case d = 0: variable (0, 0) never appears in h
        have hno00 : ∀ e ∈ h.support, e p00 = 0 := fun e he => Nat.le_zero.mp (hd0 ▸ hd_le e he)
        by_cases hsr : s = r
        · -- Subcase s = r: use A = Z (r × (r-1)), B = (adj(Z_bot) * v | det(Z_bot) * I)
          subst s
          let τ := (Fin r × Fin (r - 1)) ⊕ Fin (r - 1)
          let A : Matrix (Fin r) (Fin (r - 1)) (MvPolynomial τ K) :=
            Matrix.of fun i j => X (Sum.inl (i, j))
          let Abot : Matrix (Fin (r - 1)) (Fin (r - 1)) (MvPolynomial τ K) :=
            Matrix.of fun i j => A ⟨i.val + 1, by omega⟩ j
          let g : MvPolynomial τ K := Abot.det
          have hg_ne : g ≠ 0 := by
            intro hg0
            let ev : τ → K := Sum.elim
              (fun p => if p.1.val = p.2.val + 1 then (1 : K) else 0) (fun _ => 0)
            have h1 := congrArg (aeval ev) hg0
            rw [map_zero, AlgHom.map_det] at h1
            have hmat : (aeval ev).mapMatrix Abot = (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) K) := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [Abot, A, ev, AlgHom.mapMatrix_apply]
              · simp [Abot, A, ev, AlgHom.mapMatrix_apply, hij, Fin.val_ne_of_ne hij]
            rw [hmat, Matrix.det_one] at h1
            exact one_ne_zero h1
          let vvec : Fin (r - 1) → MvPolynomial τ K := fun i => X (Sum.inr i)
          let wvec : Fin (r - 1) → MvPolynomial τ K := Abot.adjugate *ᵥ vvec
          let B : Matrix (Fin (r - 1)) (Fin r) (MvPolynomial τ K) :=
            Matrix.of fun t j =>
              if hj : j.val = 0 then wvec t
              else if t.val = j.val - 1 then g else 0
          let ψ : Fin r × Fin r → MvPolynomial τ K := fun p =>
            if hj : p.2.val = 0 then
              if hi : p.1.val = 0 then 0 else X (Sum.inr ⟨p.1.val - 1, by omega⟩)
            else X (Sum.inl (p.1, ⟨p.2.val - 1, by omega⟩))
          have hAB_eq : ∀ p : Fin r × Fin r, p ≠ p00 → (A * B) p.1 p.2 = g * ψ p := by
            rintro ⟨i, j⟩ hpne
            by_cases hj : j.val = 0
            · have hi : i.val ≠ 0 := fun hi0 => hpne (Prod.ext (Fin.ext hi0) (Fin.ext hj))
              let i' : Fin (r - 1) := ⟨i.val - 1, by omega⟩
              have hi_eq : (⟨i'.val + 1, by omega⟩ : Fin r) = i := Fin.ext (by simp [i']; omega)
              have hrow : (A * B) i j = (Abot *ᵥ (Abot.adjugate *ᵥ vvec)) i' := by
                simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply, hj,
                  ↓reduceDIte, Abot, hi_eq, wvec]
              rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
                Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
              simp only [ψ, hj, hi, ↓reduceDIte, g, vvec, i']
            · let j' : Fin (r - 1) := ⟨j.val - 1, by omega⟩
              have hcol : (A * B) i j = A i j' * g := by
                simp only [Matrix.mul_apply, B, Matrix.of_apply, hj, ↓reduceDIte]
                rw [Finset.sum_eq_single j']
                · simp [j']
                · intro t _ ht
                  have hne : t.val ≠ j.val - 1 := fun h => ht (Fin.ext (by simpa [j'] using h))
                  simp [hne]
                · intro hmem; exact absurd (Finset.mem_univ j') hmem
              rw [hcol, mul_comm]
              simp only [ψ, hj, ↓reduceDIte, A, Matrix.of_apply, j']
          have hzero := heval (MvPolynomial τ K) A B
          have hcongr : aeval (fun p => (A * B) p.1 p.2) h = aeval (fun p => g * ψ p) h := by
            apply aeval_congr_of_support
            intro e he p hp
            have hpne : p ≠ p00 := by
              intro hpeq; subst hpeq
              exact Finsupp.mem_support_iff.mp hp (hno00 e he)
            exact hAB_eq p hpne
          have hzero' : g ^ D * aeval ψ h = 0 := by
            rw [← aeval_homogeneous_smul hhom g ψ, ← hcongr]
            exact hzero
          have hψ0 : aeval ψ h = 0 :=
            (mul_eq_zero.mp hzero').resolve_left (pow_ne_zero D hg_ne)
          -- ψ maps {p ≠ p00} bijectively to τ, so aeval ψ h = 0 forces h = 0!
          let invψ : τ → MvPolynomial (Fin r × Fin r) K :=
            Sum.elim (fun q => X (q.1, ⟨q.2.val + 1, by omega⟩))
              (fun i => X (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩))
          have hcomp : aeval invψ (aeval ψ h) = h := by
            conv_rhs => rw [← aeval_X_left_apply h]
            have hcomp_hom : (aeval invψ).comp (aeval ψ) = aeval (fun p => aeval invψ (ψ p)) := by
              apply MvPolynomial.algHom_ext; intro p; simp
            rw [← AlgHom.comp_apply, hcomp_hom]
            apply aeval_congr_of_support
            intro e he p hp
            have hpne : p ≠ p00 := by
              intro hpeq; subst hpeq
              exact Finsupp.mem_support_iff.mp hp (hno00 e he)
            rcases p with ⟨i, j⟩
            by_cases hj : j.val = 0
            · have hi : i.val ≠ 0 := fun hi0 => hpne (Prod.ext (Fin.ext hi0) (Fin.ext hj))
              simp only [ψ, hj, ↓reduceDIte, hi, aeval_X, invψ, Sum.elim_inr]
              congr 1
              exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            · simp only [ψ, hj, ↓reduceDIte, aeval_X, invψ, Sum.elim_inl]
              congr 1
              exact Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [hψ0, map_zero] at hcomp
          exact hhne hcomp.symm
        · -- Subcase r < s: reduce to IH(r, s - 1)
          have hrlt : r < s := lt_of_le_of_ne hrs (Ne.symm hsr)
          let s' := s - 1
          have hrs' : r ≤ s' := by omega
          -- Split Fin r × Fin s into α = Option (Fin (r - 1)) [column 0] and β = Fin r × Fin s' [cols 1..s-1]
          let eVar : (Fin r × Fin s) ≃ (Option (Fin (r - 1))) ⊕ (Fin r × Fin s') :=
            { toFun := fun p =>
                if hj : p.2.val = 0 then
                  if hi : p.1.val = 0 then Sum.inl none
                  else Sum.inl (some ⟨p.1.val - 1, by omega⟩)
                else Sum.inr (p.1, ⟨p.2.val - 1, by omega⟩)
              invFun := fun q => match q with
                | Sum.inl none => p00
                | Sum.inl (some i) => (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)
                | Sum.inr (i, j) => (i, ⟨j.val + 1, by omega⟩)
              left_inv := by
                rintro ⟨i, j⟩
                by_cases hj : j.val = 0
                · by_cases hi : i.val = 0
                  · simp only [hj, hi, ↓reduceDIte, p00]
                    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
                  · simp only [hj, hi, ↓reduceDIte]
                    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
                · simp only [hj, ↓reduceDIte]
                  exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              right_inv := by
                rintro ((_ | i) | ⟨i, j⟩)
                · simp [p00]
                · simp
                · simp }
          let h' : MvPolynomial ((Option (Fin (r - 1))) ⊕ (Fin r × Fin s')) K := rename eVar h
          -- Use generic A : r × (r-1), B' : (r-1) × s', and v : Option (Fin (r-1))
          let γ := (Fin r × Fin (r - 1)) ⊕ (Fin (r - 1) × Fin s')
          let τ := Option (Fin (r - 1)) ⊕ γ
          let Agen : Matrix (Fin r) (Fin (r - 1)) (MvPolynomial γ K) :=
            Matrix.of fun i j => X (Sum.inl (i, j))
          let Bgen : Matrix (Fin (r - 1)) (Fin s') (MvPolynomial γ K) :=
            Matrix.of fun i j => X (Sum.inr (i, j))
          let A : Matrix (Fin r) (Fin (r - 1)) (MvPolynomial τ K) :=
            Matrix.of fun i j => rename Sum.inr (Agen i j)
          let Abot : Matrix (Fin (r - 1)) (Fin (r - 1)) (MvPolynomial τ K) :=
            Matrix.of fun i j => A ⟨i.val + 1, by omega⟩ j
          let g : MvPolynomial τ K := Abot.det
          have hg_ne : g ≠ 0 := by
            intro hg0
            let ev : τ → K := Sum.elim (fun _ => 0)
              (Sum.elim (fun p => if p.1.val = p.2.val + 1 then (1 : K) else 0) (fun _ => 0))
            have h1 := congrArg (aeval ev) hg0
            rw [map_zero, AlgHom.map_det] at h1
            have hmat : (aeval ev).mapMatrix Abot = (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) K) := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [Abot, A, Agen, ev, AlgHom.mapMatrix_apply]
              · simp [Abot, A, Agen, ev, AlgHom.mapMatrix_apply, hij, Fin.val_ne_of_ne hij]
            rw [hmat, Matrix.det_one] at h1
            exact one_ne_zero h1
          let vvec : Fin (r - 1) → MvPolynomial τ K := fun i => X (Sum.inl (some i))
          let wvec : Fin (r - 1) → MvPolynomial τ K := Abot.adjugate *ᵥ vvec
          let B : Matrix (Fin (r - 1)) (Fin s) (MvPolynomial τ K) :=
            Matrix.of fun t j =>
              if hj : j.val = 0 then wvec t
              else g * rename Sum.inr (Bgen t ⟨j.val - 1, by omega⟩)
          let val : Fin r × Fin s → MvPolynomial τ K := fun p =>
            Sum.elim (fun a => X (Sum.inl a))
              (fun q : Fin r × Fin s' => rename Sum.inr ((Agen * Bgen) q.1 q.2)) (eVar p)
          have hAB_eq : ∀ p : Fin r × Fin s, p ≠ p00 → (A * B) p.1 p.2 = g * val p := by
            rintro ⟨i, j⟩ hpne
            by_cases hj : j.val = 0
            · have hi : i.val ≠ 0 := fun hi0 => hpne (Prod.ext (Fin.ext hi0) (Fin.ext hj))
              let i' : Fin (r - 1) := ⟨i.val - 1, by omega⟩
              have hi_eq : (⟨i'.val + 1, by omega⟩ : Fin r) = i := Fin.ext (by simp [i']; omega)
              have hrow : (A * B) i j = (Abot *ᵥ (Abot.adjugate *ᵥ vvec)) i' := by
                simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply, hj,
                  ↓reduceDIte, Abot, hi_eq, wvec]
              rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
                Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
              simp only [val, eVar, Equiv.coe_fn_mk, hj, hi, ↓reduceDIte, Sum.elim_inl, g, vvec, i']
            · simp only [val, eVar, Equiv.coe_fn_mk, hj, ↓reduceDIte, Sum.elim_inr,
                Matrix.mul_apply, B, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [A, Matrix.of_apply]
              ring
          have hzero := heval (MvPolynomial τ K) A B
          have hcongr : aeval (fun p => (A * B) p.1 p.2) h = aeval (fun p => g * val p) h := by
            apply aeval_congr_of_support
            intro e he p hp
            have hpne : p ≠ p00 := fun hpeq =>
              Finsupp.mem_support_iff.mp hp (hpeq ▸ hno00 e he)
            exact hAB_eq p hpne
          have hzero' : g ^ D * aeval val h = 0 := by
            rw [← aeval_homogeneous_smul hhom g val, ← hcongr]
            exact hzero
          have hval0 : aeval val h = 0 :=
            (mul_eq_zero.mp hzero').resolve_left (pow_ne_zero D hg_ne)
          have hh'0 : aeval (Sum.elim (fun a => (X (Sum.inl a) : MvPolynomial τ K))
              (fun q : Fin r × Fin s' => rename Sum.inr ((Agen * Bgen) q.1 q.2))) h' = 0 := by
            simp only [h', aeval_rename]
            exact hval0
          have hcoeff0 := (aeval_sum_eq_zero_iff (fun q : Fin r × Fin s' => (Agen * Bgen) q.1 q.2) h').mp hh'0
          -- Apply IH(r, s') to every slice coeff c (sumAlgEquiv h')!
          have hall_zero : ∀ c : Option (Fin (r - 1)) →₀ ℕ, coeff c (sumAlgEquiv K _ _ h') = 0 := by
            intro c
            set sl : MvPolynomial (Fin r × Fin s') K := coeff c (sumAlgEquiv K _ _ h')
            have hsl_hom : sl.IsHomogeneous (D - c.degree) := by
              intro e he
              have hmem : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)) ∈ h'.support := by
                rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
                simpa [sl] using he
              have hhom' : h'.IsHomogeneous D := IsHomogeneous.rename_isHomogeneous (f := eVar) hhom
              have hdeg : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)).degree = D := by
                rw [Finsupp.degree_eq_weight_one]
                exact hhom' (mem_support_iff.mp hmem)
              have hadd := degree_sumFinsupp_symm c e
              rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
              omega
            have hsl_free : ∀ e ∈ sl.support, IsDiagFree e := by
              intro e he col hcol
              have hmem : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)) ∈ h'.support := by
                rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
                simpa [sl] using mem_support_iff.mp he
              have hmem_h : (Finsupp.equivMapDomain eVar.symm
                  (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e))) ∈ h.support := by
                rw [mem_support_iff]
                have hren := coeff_rename_mapDomain eVar eVar.injective h
                  (Finsupp.equivMapDomain eVar.symm
                    (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)))
                rw [mapDomain_equivMapDomain_symm] at hren
                rw [← hren]
                exact mem_support_iff.mp hmem
              let col' : Fin r → Fin s := fun i => ⟨(col i).val + 1, by omega⟩
              have hcol' : StrictMono col' := fun a b hab => by
                change (col a).val + 1 < (col b).val + 1
                exact Nat.add_lt_add_right (hcol hab) 1
              obtain ⟨i, hi⟩ := hfree _ hmem_h col' hcol'
              refine ⟨i, ?_⟩
              have hmap : eVar (i, col' i) = Sum.inr (i, col i) := by
                simp [eVar, col']
              have hval_e : (Finsupp.equivMapDomain eVar.symm
                  (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e))) (i, col' i) = e (i, col i) := by
                rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, hmap]
                simp [Finsupp.sumFinsuppAddEquivProdFinsupp]
              omega
            have hsl_eval : ∀ (R : Type) [CommRing R] [Algebra K R]
                (A₀ : Matrix (Fin r) (Fin (r - 1)) R) (B₀ : Matrix (Fin (r - 1)) (Fin s') R),
                aeval (fun q : Fin r × Fin s' => (A₀ * B₀) q.1 q.2) sl = 0 := by
              intro R _ _ A₀ B₀
              let φ : MvPolynomial γ K →ₐ[K] R :=
                aeval (Sum.elim (fun p => A₀ p.1 p.2) (fun p => B₀ p.1 p.2))
              have h0 := congrArg φ (hcoeff0 c)
              rw [map_zero, ← AlgHom.comp_apply] at h0
              have hcomp : φ.comp (aeval (fun q : Fin r × Fin s' => (Agen * Bgen) q.1 q.2)) =
                  aeval (fun q : Fin r × Fin s' => (A₀ * B₀) q.1 q.2) := by
                apply MvPolynomial.algHom_ext
                rintro ⟨i, j⟩
                simp [φ, Agen, Bgen, Matrix.mul_apply]
              rw [hcomp] at h0
              exact h0
            exact ih r s' (by omega) hr hrs' (D - c.degree) sl hsl_hom hsl_free hsl_eval
          have hh'z : h' = 0 := by
            apply (sumAlgEquiv K (Option (Fin (r - 1))) (Fin r × Fin s')).injective
            rw [map_zero]
            apply MvPolynomial.ext
            intro c
            rw [coeff_zero]
            exact hall_zero c
          have hh0 : h = 0 := by
            apply (renameEquiv K eVar).injective
            simpa [h'] using hh'z
          exact hhne hh0
      · -- Case d ≥ 1: use t-weighted block matrix in Polynomial (MvPolynomial _ K) and IH(r - 1, s - 1)!
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        let r' := r - 1
        let s' := s - 1
        have hr'1 : 1 ≤ r' := by omega
        have hr's' : r' ≤ s' := by omega
        -- Extract top x_{0,0}^d coefficient h_d (with (0,0) erased)
        let hd_poly : MvPolynomial (Fin r × Fin s) K :=
          ∑ e ∈ h.support.filter (fun e => e p00 = d), monomial (e.erase p00) (h.coeff e)
        have hhd_ne : hd_poly ≠ 0 := by
          obtain ⟨e₀, he₀, he₀d⟩ := Finset.exists_mem_eq_sup' hsupp_ne (fun e => e p00)
          rw [Finset.sup'_eq_sup] at he₀d
          intro hzero
          have hc0 := congrArg (coeff (e₀.erase p00)) hzero
          simp only [coeff_zero, hd_poly, coeff_sum, coeff_monomial] at hc0
          rw [Finset.sum_eq_single e₀] at hc0
          · simp only [↓reduceIte] at hc0
            exact mem_support_iff.mp he₀ hc0
          · intro e he hne
            rw [if_neg]
            intro heq
            apply hne
            ext p
            by_cases hp : p = p00
            · subst hp
              have h1 := (Finset.mem_filter.mp he).2
              omega
            · have := congrArg (fun f : (Fin r × Fin s) →₀ ℕ => f p) heq
              simpa [Finsupp.erase_ne hp] using this
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨he₀, he₀d.symm⟩) hmem
        -- Build block matrices over R = Polynomial (MvPolynomial τ K)
        -- τ = (Fin r' ⊕ Fin s') ⊕ ((Fin r' × Fin (r' - 1)) ⊕ (Fin (r' - 1) × Fin s'))
        let γ := (Fin r' × Fin (r' - 1)) ⊕ (Fin (r' - 1) × Fin s')
        let τ := (Fin r' ⊕ Fin s') ⊕ γ
        let u : Fin r' → MvPolynomial τ K := fun i => X (Sum.inl (Sum.inl i))
        let w : Fin s' → MvPolynomial τ K := fun j => X (Sum.inl (Sum.inr j))
        let Agen : Matrix (Fin r') (Fin (r' - 1)) (MvPolynomial γ K) :=
          Matrix.of fun i j => X (Sum.inl (i, j))
        let Bgen : Matrix (Fin (r' - 1)) (Fin s') (MvPolynomial γ K) :=
          Matrix.of fun i j => X (Sum.inr (i, j))
        let A0 : Matrix (Fin r') (Fin (r' - 1)) (MvPolynomial τ K) :=
          Matrix.of fun i j => rename Sum.inr (Agen i j)
        let B0 : Matrix (Fin (r' - 1)) (Fin s') (MvPolynomial τ K) :=
          Matrix.of fun i j => rename Sum.inr (Bgen i j)
        let tX : Polynomial (MvPolynomial τ K) := Polynomial.X
        let A : Matrix (Fin r) (Fin r') (Polynomial (MvPolynomial τ K)) :=
          Matrix.of fun i k =>
            if hi : i.val = 0 then
              if hk : k.val = 0 then tX else 0
            else
              if hk : k.val = 0 then Polynomial.C (u ⟨i.val - 1, by omega⟩)
              else tX * Polynomial.C (A0 ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩)
        let B : Matrix (Fin r') (Fin s) (Polynomial (MvPolynomial τ K)) :=
          Matrix.of fun k j =>
            if hk : k.val = 0 then
              if hj : j.val = 0 then tX ^ 2 else tX * Polynomial.C (w ⟨j.val - 1, by omega⟩)
            else
              if hj : j.val = 0 then 0
              else tX * Polynomial.C (B0 ⟨k.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)
        let val0 : Fin r × Fin s → MvPolynomial τ K := fun p =>
          if hi : p.1.val = 0 then
            if hj : p.2.val = 0 then 1 else w ⟨p.2.val - 1, by omega⟩
          else
            if hj : p.2.val = 0 then u ⟨p.1.val - 1, by omega⟩
            else (A0 * B0) ⟨p.1.val - 1, by omega⟩ ⟨p.2.val - 1, by omega⟩
        -- Exact entries of A * B:
        have hAB00 : (A * B) p00.1 p00.2 = tX ^ 3 := by
          simp only [Matrix.mul_apply, A, B, Matrix.of_apply, p00, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r')]
          · simp [tX]; ring
          · intro k _ hk
            have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
            simp [hk0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hAB_ne00_deg : ∀ p : Fin r × Fin s, p ≠ p00 →
            ((A * B) p.1 p.2).natDegree ≤ 2 ∧ ((A * B) p.1 p.2).coeff 2 = val0 p := by
          rintro ⟨i, j⟩ hpne
          by_cases hi : i.val = 0
          · have hj : j.val ≠ 0 := fun hj0 => hpne (Prod.ext (Fin.ext hi) (Fin.ext hj0))
            have hentry : (A * B) i j = Polynomial.C (w ⟨j.val - 1, by omega⟩) * tX ^ 2 := by
              simp only [Matrix.mul_apply, A, B, Matrix.of_apply, hi, hj, ↓reduceDIte]
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r')]
              · simp [tX]; ring
              · intro k _ hk
                have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
                simp [hk0]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hentry]
            refine ⟨?_, ?_⟩
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2)
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
              simp only [val0, hi, hj, ↓reduceDIte]
          · by_cases hj : j.val = 0
            · have hentry : (A * B) i j = Polynomial.C (u ⟨i.val - 1, by omega⟩) * tX ^ 2 := by
                simp only [Matrix.mul_apply, A, B, Matrix.of_apply, hi, hj, ↓reduceDIte]
                rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r')]
                · simp [tX]
                · intro k _ hk
                  have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
                  simp [hk0]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              rw [hentry]
              refine ⟨?_, ?_⟩
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2)
              · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
                simp only [val0, hi, hj, ↓reduceDIte]
            · have hentry : (A * B) i j =
                  Polynomial.C ((A0 * B0) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩) * tX ^ 2 +
                  Polynomial.C (u ⟨i.val - 1, by omega⟩ * w ⟨j.val - 1, by omega⟩) * tX := by
                simp only [Matrix.mul_apply, A, B, Matrix.of_apply, hi, hj, ↓reduceDIte]
                have hsplit : (Finset.univ : Finset (Fin r')) =
                    insert (⟨0, by omega⟩ : Fin r')
                      (Finset.univ.filter (fun k : Fin r' => k.val ≠ 0)) := by
                  ext k; simp [Fin.ext_iff]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin r' => k.val ≠ 0),
                    (if hk : k.val = 0 then Polynomial.C (u ⟨i.val - 1, by omega⟩)
                      else tX * Polynomial.C (A0 ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩)) *
                    (if hk : k.val = 0 then tX * Polynomial.C (w ⟨j.val - 1, by omega⟩)
                      else tX * Polynomial.C (B0 ⟨k.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)) =
                    Polynomial.C ((A0 * B0) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩) * tX ^ 2 := by
                  rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
                  refine Finset.sum_bij (fun k hk => ⟨k.val - 1, by
                    have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro k₁ hk₁ k₂ hk₂ h
                    have h1 := (Finset.mem_filter.mp hk₁).2
                    have h2 := (Finset.mem_filter.mp hk₂).2
                    have hv : k₁.val - 1 = k₂.val - 1 := congrArg Fin.val h
                    exact Fin.ext (by omega)
                  · intro k' _
                    have hk' : k'.val < r' - 1 := k'.isLt
                    refine ⟨⟨k'.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                      Fin.ext (by simp)⟩
                  · intro k hk
                    have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
                    simp only [hk0, ↓reduceDIte, map_mul]
                    ring
                rw [hrest]
                simp only [↓reduceDIte, map_mul]
                rw [Matrix.mul_apply]
                ring
              rw [hentry]
              refine ⟨?_, ?_⟩
              · apply le_trans (Polynomial.natDegree_add_le _ _)
                exact max_le
                  (le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2))
                  (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by decide)))
              · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
                  Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by decide), mul_zero, add_zero]
                simp only [val0, hi, hj, ↓reduceDIte]
        -- Extract coeff (2 * D + d) of aeval (A * B) h = 0
        have hzero := heval (Polynomial (MvPolynomial τ K)) A B
        have hcoeff_eq : (aeval (fun p => (A * B) p.1 p.2) h).coeff (2 * D + d) = aeval val0 hd_poly := by
          conv_lhs => rw [h.as_sum, map_sum, Polynomial.finsetSum_coeff]
          simp only [hd_poly, map_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e he => ?_
          have hdeg_e : ∑ p ∈ e.support, e p = D := isHomogeneous_sum_eq hhom he
          have hk_le : e p00 ≤ d := hd_le e he
          have hmon_split : aeval (fun p => (A * B) p.1 p.2) (monomial e (h.coeff e)) =
              Polynomial.C (C (h.coeff e)) * tX ^ (3 * e p00) *
                ∏ p ∈ (e.erase p00).support, ((A * B) p.1 p.2) ^ (e.erase p00 p) := by
            have hm : monomial e (h.coeff e) =
                monomial (Finsupp.single p00 (e p00)) (h.coeff e) * monomial (e.erase p00) (1 : K) := by
              rw [MvPolynomial.monomial_mul, mul_one, Finsupp.single_add_erase]
            rw [hm, map_mul]
            simp only [aeval_monomial, Finsupp.prod]
            have h1 : (∏ a ∈ (Finsupp.single p00 (e p00)).support,
                ((A * B) a.1 a.2) ^ (Finsupp.single p00 (e p00) a)) = tX ^ (3 * e p00) := by
              by_cases hk0 : e p00 = 0
              · simp [hk0]
              · rw [Finsupp.support_single _ hk0, Finset.prod_singleton,
                  Finsupp.single_eq_same, hAB00, ← pow_mul]
            rw [h1]
            simp
          have herase_deg : ∑ p ∈ (e.erase p00).support, e.erase p00 p = D - e p00 := by
            have hsum_eq : ∑ p ∈ (e.erase p00).support, e.erase p00 p + e p00 = D := by
              rw [← hdeg_e]
              by_cases hp00 : p00 ∈ e.support
              · rw [Finsupp.support_erase, ← Finset.sum_erase_add _ _ hp00]
                congr 1
                refine Finset.sum_congr rfl fun p hp => ?_
                exact Finsupp.erase_ne (Finset.ne_of_mem_erase hp)
              · have hz : e p00 = 0 := Finsupp.notMem_support_iff.mp hp00
                have her : e.erase p00 = e := by
                  ext p
                  by_cases hp : p = p00
                  · subst hp; simp [hz]
                  · exact Finsupp.erase_ne hp
                rw [hz, add_zero, her]
            omega
          have hprod_deg : (∏ p ∈ (e.erase p00).support, ((A * B) p.1 p.2) ^ (e.erase p00 p)).natDegree ≤
              2 * (D - e p00) := by
            have h1 := poly_natDegree_prod_le (e.erase p00).support
              (fun p => ((A * B) p.1 p.2) ^ (e.erase p00 p)) (fun p => 2 * e.erase p00 p)
              (fun p hp => by
                have hpne : p ≠ p00 := by
                  intro hpeq; subst hpeq
                  exact Finsupp.mem_support_iff.mp hp (Finsupp.erase_same)
                exact le_trans Polynomial.natDegree_pow_le
                  ((Nat.mul_le_mul_left _ (hAB_ne00_deg p hpne).1).trans_eq (mul_comm _ _)))
            rw [← Finset.mul_sum, herase_deg] at h1
            exact h1
          have htot_deg : (aeval (fun p => (A * B) p.1 p.2) (monomial e (h.coeff e))).natDegree ≤
              2 * D + e p00 := by
            rw [hmon_split]
            have hle1 : (Polynomial.C (C (h.coeff e)) * tX ^ (3 * e p00)).natDegree ≤ 3 * e p00 :=
              le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le _)
            have hle2 := le_trans Polynomial.natDegree_mul_le (add_le_add hle1 hprod_deg)
            have hkD : e p00 ≤ D := by
              rw [← hdeg_e]
              by_cases hp00 : p00 ∈ e.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp00
              · rw [Finsupp.notMem_support_iff.mp hp00]; exact Nat.zero_le _
            omega
          by_cases hekd : e p00 = d
          · rw [if_pos hekd, hmon_split, hekd]
            have hkD : d ≤ D := by
              rw [← hdeg_e, ← hekd]
              by_cases hp00 : p00 ∈ e.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp00
              · rw [Finsupp.notMem_support_iff.mp hp00]; exact Nat.zero_le _
            have hidx : 2 * D + d = 3 * d + 2 * (D - d) := by omega
            rw [hidx, mul_assoc, Polynomial.coeff_C_mul]
            have htx_deg : (tX ^ (3 * d)).natDegree ≤ 3 * d := by simp [tX]
            rw [poly_coeff_mul_of_natDegree_le htx_deg (hekd ▸ hprod_deg)]
            have htx_c : (tX ^ (3 * d)).coeff (3 * d) = 1 := by simp [tX]
            rw [htx_c, one_mul]
            have hsum2 : ∑ p ∈ (e.erase p00).support, (e.erase p00 p) * 2 = 2 * (D - d) := by
              rw [← Finset.sum_mul, herase_deg, hekd]; ring
            rw [← hsum2, poly_coeff_prod_of_natDegree_le _ _ (fun p => e.erase p00 p * 2)
              (fun p hp => by
                have hpne : p ≠ p00 := fun hpeq =>
                  Finsupp.mem_support_iff.mp hp (hpeq ▸ Finsupp.erase_same)
                exact le_trans Polynomial.natDegree_pow_le
                  (Nat.mul_le_mul_left _ (hAB_ne00_deg p hpne).1))]
            simp only [aeval_monomial, algebraMap_eq, Finsupp.prod]
            congr 1
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpne : p ≠ p00 := fun hpeq =>
              Finsupp.mem_support_iff.mp hp (hpeq ▸ Finsupp.erase_same)
            rw [poly_coeff_pow_of_natDegree_le (hAB_ne00_deg p hpne).1, (hAB_ne00_deg p hpne).2]
          · rw [if_neg hekd]
            have hlt : 2 * D + e p00 < 2 * D + d := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt htot_deg hlt)
        have hzero_cast : ∀ (f : Fin r × Fin s → Polynomial (MvPolynomial τ K)),
            @MvPolynomial.aeval K (Polynomial (MvPolynomial τ K)) (Fin r × Fin s) _
              (@CommRing.toCommSemiring (Polynomial (MvPolynomial τ K)) _) _ f h = 0 →
            aeval f h = 0 := fun _ hx => hx
        have hzero' : aeval (fun p => (A * B) p.1 p.2) h = 0 :=
          hzero_cast (fun p => (A * B) p.1 p.2) hzero
        rw [hzero', Polynomial.coeff_zero] at hcoeff_eq
        have hhd_eval0 : aeval val0 hd_poly = 0 := hcoeff_eq.symm
        -- Now split hd_poly by border variables (Option (Fin r' ⊕ Fin s')) vs interior (Fin r' × Fin s')!
        let eVar : (Fin r × Fin s) ≃ (Option (Fin r' ⊕ Fin s')) ⊕ (Fin r' × Fin s') :=
          { toFun := fun p =>
              if hi : p.1.val = 0 then
                if hj : p.2.val = 0 then Sum.inl none
                else Sum.inl (some (Sum.inr ⟨p.2.val - 1, by omega⟩))
              else
                if hj : p.2.val = 0 then Sum.inl (some (Sum.inl ⟨p.1.val - 1, by omega⟩))
                else Sum.inr (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
            invFun := fun q => match q with
              | Sum.inl none => p00
              | Sum.inl (some (Sum.inl i)) => (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)
              | Sum.inl (some (Sum.inr j)) => (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩)
              | Sum.inr (i, j) => (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
            left_inv := by
              rintro ⟨i, j⟩
              by_cases hi : i.val = 0
              · by_cases hj : j.val = 0
                · simp only [hi, hj, ↓reduceDIte, p00]
                  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
                · simp only [hi, hj, ↓reduceDIte]
                  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
              · by_cases hj : j.val = 0
                · simp only [hi, hj, ↓reduceDIte]
                  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
                · simp only [hi, hj, ↓reduceDIte]
                  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            right_inv := by
              rintro ((_ | (i | j)) | ⟨i, j⟩) <;> simp [p00] }
        let hd' : MvPolynomial ((Option (Fin r' ⊕ Fin s')) ⊕ (Fin r' × Fin s')) K := rename eVar hd_poly
        -- Note hd_poly never uses p00 = eVar.symm (Sum.inl none)!
        have hhd_no00 : ∀ e ∈ hd_poly.support, e p00 = 0 := by
          intro e he
          have hmem : e ∈ (h.support.filter (fun e => e p00 = d)).image (fun e => e.erase p00) := by
            by_contra hnot
            apply mem_support_iff.mp he
            simp only [hd_poly, coeff_sum, coeff_monomial]
            apply Finset.sum_eq_zero
            intro e' he'
            rw [if_neg]
            intro heq
            exact hnot (Finset.mem_image.mpr ⟨e', he', heq⟩)
          rcases Finset.mem_image.mp hmem with ⟨e', _, rfl⟩
          exact Finsupp.erase_same
        -- Embed τ into (Option (Fin r' ⊕ Fin s')) ⊕ γ via Sum.map some id
        let inc : τ → (Option (Fin r' ⊕ Fin s')) ⊕ γ := Sum.map some id
        have hhd'_eval : aeval (Sum.elim (fun a => (X (Sum.inl a) : MvPolynomial ((Option (Fin r' ⊕ Fin s')) ⊕ γ) K))
            (fun q : Fin r' × Fin s' => rename Sum.inr ((Agen * Bgen) q.1 q.2))) hd' = 0 := by
          have h1 := congrArg (rename inc) hhd_eval0
          rw [map_zero] at h1
          have h2 : rename inc (aeval val0 hd_poly) =
              aeval (fun p => rename inc (val0 p)) hd_poly := by
            have := AlgHom.congr_fun
              (show (rename inc : MvPolynomial τ K →ₐ[K] _).comp (aeval val0) =
                  aeval (fun p => rename inc (val0 p)) by
                apply MvPolynomial.algHom_ext; intro p; simp) hd_poly
            exact this
          rw [h2] at h1
          rw [← h1]
          simp only [hd', aeval_rename]
          apply aeval_congr_of_support
          intro e he p hp
          have hpne : p ≠ p00 := fun hpeq =>
            Finsupp.mem_support_iff.mp hp (hpeq ▸ hhd_no00 e he)
          rcases p with ⟨i, j⟩
          by_cases hi : i.val = 0
          · have hj : j.val ≠ 0 := fun hj0 => hpne (Prod.ext (Fin.ext hi) (Fin.ext hj0))
            simp [eVar, val0, hi, hj, w, inc]
          · by_cases hj : j.val = 0
            · simp [eVar, val0, hi, hj, u, inc]
            · simp only [Function.comp_apply, eVar, Equiv.coe_fn_mk, val0, hi, hj, ↓reduceDIte, Sum.elim_inr]
              have hAB_ren : (A0 * B0) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ =
                  rename Sum.inr ((Agen * Bgen) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩) := by
                simp [A0, B0, Matrix.mul_apply, map_sum, map_mul]
              rw [hAB_ren, rename_rename]
              rfl
        have hcoeff0 := (aeval_sum_eq_zero_iff (fun q : Fin r' × Fin s' => (Agen * Bgen) q.1 q.2) hd').mp hhd'_eval
        have hhd_hom : hd_poly.IsHomogeneous (D - d) := by
          intro e he
          have hmem : e ∈ (h.support.filter (fun e => e p00 = d)).image (fun e => e.erase p00) := by
            by_contra hnot
            apply he
            simp only [hd_poly, coeff_sum, coeff_monomial]
            apply Finset.sum_eq_zero
            intro e' he'
            rw [if_neg]
            intro heq
            exact hnot (Finset.mem_image.mpr ⟨e', he', heq⟩)
          rcases Finset.mem_image.mp hmem with ⟨e', he', rfl⟩
          have he's := (Finset.mem_filter.mp he').1
          have he'd := (Finset.mem_filter.mp he').2
          have hdeg' : e'.degree = D := by
            rw [Finsupp.degree_eq_weight_one]
            exact hhom (mem_support_iff.mp he's)
          have hsum_eq : (e'.erase p00).degree + e' p00 = e'.degree := by
            have h1 := congrArg Finsupp.degree (Finsupp.single_add_erase p00 e')
            simp only [map_add, Finsupp.degree_single] at h1
            omega
          rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
          omega
        -- Apply IH(r', s') to every slice!
        have hall_zero : ∀ c : Option (Fin r' ⊕ Fin s') →₀ ℕ, coeff c (sumAlgEquiv K _ _ hd') = 0 := by
          intro c
          set sl : MvPolynomial (Fin r' × Fin s') K := coeff c (sumAlgEquiv K _ _ hd')
          have hsl_hom : sl.IsHomogeneous ((D - d) - c.degree) := by
            intro e he
            have hmem : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)) ∈ hd'.support := by
              rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
              simpa [sl] using he
            have hdeg : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)).degree = D - d := by
              rw [Finsupp.degree_eq_weight_one]
              exact (IsHomogeneous.rename_isHomogeneous (f := eVar) hhd_hom) (mem_support_iff.mp hmem)
            have hadd := degree_sumFinsupp_symm c e
            rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
            omega
          have hsl_free : ∀ e ∈ sl.support, IsDiagFree e := by
            intro e he col hcol
            have hmem : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)) ∈ hd'.support := by
              rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
              simpa [sl] using mem_support_iff.mp he
            have hmem_hd : (Finsupp.equivMapDomain eVar.symm
                (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e))) ∈ hd_poly.support := by
              rw [mem_support_iff]
              have hren := coeff_rename_mapDomain eVar eVar.injective hd_poly
                (Finsupp.equivMapDomain eVar.symm
                  (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e)))
              rw [mapDomain_equivMapDomain_symm] at hren
              rw [← hren]
              exact mem_support_iff.mp hmem
            -- Lift to an element e_orig ∈ h.support with e_orig p00 = d ≥ 1 and e_orig.erase p00 = ...
            have himg : (Finsupp.equivMapDomain eVar.symm
                (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, e))) ∈
                (h.support.filter (fun f => f p00 = d)).image (fun f => f.erase p00) := by
              by_contra hnot
              apply mem_support_iff.mp hmem_hd
              simp only [hd_poly, coeff_sum, coeff_monomial]
              apply Finset.sum_eq_zero
              intro f hf
              rw [if_neg]
              intro heq
              exact hnot (Finset.mem_image.mpr ⟨f, hf, heq⟩)
            rcases Finset.mem_image.mp himg with ⟨eorig, heorig_f, heorig_eq⟩
            have heorig_s := (Finset.mem_filter.mp heorig_f).1
            have heorig_d := (Finset.mem_filter.mp heorig_f).2
            -- Build col' : Fin r → Fin s with col' 0 = 0 and col' (i+1) = (col i) + 1
            let col' : Fin r → Fin s := fun i =>
              if hi : i.val = 0 then ⟨0, by omega⟩
              else ⟨(col ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
            have hcol' : StrictMono col' := by
              intro a b hab
              change (col' a).val < (col' b).val
              by_cases ha : a.val = 0
              · have hb : b.val ≠ 0 := by omega
                simp [col', ha, hb]
              · have hb : b.val ≠ 0 := by omega
                simp only [col', ha, hb, ↓reduceDIte]
                have hlt : (⟨a.val - 1, by omega⟩ : Fin r') < ⟨b.val - 1, by omega⟩ := by
                  change a.val - 1 < b.val - 1; omega
                exact Nat.add_lt_add_right (hcol hlt) 1
            obtain ⟨i, hi⟩ := hfree eorig heorig_s col' hcol'
            have hi0 : i.val ≠ 0 := by
              intro h0
              have hp : (i, col' i) = p00 := Prod.ext (Fin.ext h0) (Fin.ext (by simp [col', h0, p00]))
              rw [hp, heorig_d] at hi
              omega
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have hpne : (i, col' i) ≠ p00 := fun h => hi0 (congrArg (fun q => q.1.val) h)
            have h1 : (eorig.erase p00) (i, col' i) = 0 := by
              rw [Finsupp.erase_ne hpne, hi]
            rw [heorig_eq, Finsupp.equivMapDomain_apply, Equiv.symm_symm] at h1
            have hmap : eVar (i, col' i) = Sum.inr (⟨i.val - 1, by omega⟩, col ⟨i.val - 1, by omega⟩) := by
              simp [eVar, col', hi0]
            rw [hmap] at h1
            simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using h1
          have hsl_eval : ∀ (R : Type) [CommRing R] [Algebra K R]
              (A₁ : Matrix (Fin r') (Fin (r' - 1)) R) (B₁ : Matrix (Fin (r' - 1)) (Fin s') R),
              aeval (fun q : Fin r' × Fin s' => (A₁ * B₁) q.1 q.2) sl = 0 := by
            intro R _ _ A₁ B₁
            let φ : MvPolynomial γ K →ₐ[K] R :=
              aeval (Sum.elim (fun p => A₁ p.1 p.2) (fun p => B₁ p.1 p.2))
            have h0 := congrArg φ (hcoeff0 c)
            rw [map_zero, ← AlgHom.comp_apply] at h0
            have hcomp : φ.comp (aeval (fun q : Fin r' × Fin s' => (Agen * Bgen) q.1 q.2)) =
                aeval (fun q : Fin r' × Fin s' => (A₁ * B₁) q.1 q.2) := by
              apply MvPolynomial.algHom_ext
              rintro ⟨i, j⟩
              simp [φ, Agen, Bgen, Matrix.mul_apply]
            rw [hcomp] at h0
            exact h0
          exact ih r' s' (by omega) hr'1 hr's' ((D - d) - c.degree) sl hsl_hom hsl_free hsl_eval
        have hhd'z : hd' = 0 := by
          apply (sumAlgEquiv K (Option (Fin r' ⊕ Fin s')) (Fin r' × Fin s')).injective
          rw [map_zero]
          apply MvPolynomial.ext
          intro c
          rw [coeff_zero]
          exact hall_zero c
        have hhd0 : hd_poly = 0 := by
          apply (renameEquiv K eVar).injective
          simpa [hd'] using hhd'z
        exact hhd_ne hhd0

/-! ### Section 4: Row-major lexicographic order and diagonal leading terms -/

/-- Row-major lexicographic monomial order on `Fin n ×ₗ Fin m`. -/
private abbrev LexIdx (n m : ℕ) := Fin n ×ₗ Fin m

private noncomputable def rowLex (n m : ℕ) : MonomialOrder (LexIdx n m) :=
  MonomialOrder.lex

private lemma lex_lt_of_first_diff {n m : ℕ} {a b : LexIdx n m →₀ ℕ}
    (p : LexIdx n m) (hlt : a p < b p) (heq : ∀ q : LexIdx n m, q < p → a q = b q) :
    a ≺[rowLex n m] b := by
  rw [rowLex, MonomialOrder.lex_lt_iff]
  exact ⟨p, heq, hlt⟩

/-- Strict-mono `r × r` minor on rows `ridx` and columns `cidx` in `MvPolynomial (LexIdx n m) K`. -/
private noncomputable def lexMinor {K : Type} [Field K] {n m r : ℕ}
    (ridx : Fin r → Fin n) (cidx : Fin r → Fin m) : MvPolynomial (LexIdx n m) K :=
  (Matrix.of fun i j : Fin r => (X (toLex (ridx i, cidx j)) : MvPolynomial (LexIdx n m) K)).det

private noncomputable def diagExp {n m r : ℕ} (ridx : Fin r → Fin n) (cidx : Fin r → Fin m) :
    LexIdx n m →₀ ℕ :=
  ∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx i)) 1

private lemma diagExp_apply_of_strictMono {n m r : ℕ} {ridx : Fin r → Fin n} {cidx : Fin r → Fin m}
    (hr : StrictMono ridx) (q : LexIdx n m) :
    diagExp ridx cidx q = if ∃ i : Fin r, toLex (ridx i, cidx i) = q then 1 else 0 := by
  unfold diagExp
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ i : Fin r, toLex (ridx i, cidx i) = q
  · rw [if_pos h]
    rcases h with ⟨i, hi⟩
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hne : toLex (ridx j, cidx j) ≠ q := by
        intro heq
        have : ridx j = ridx i := by
          have := congrArg (fun x => (ofLex x).1) (heq.trans hi.symm)
          exact this
        exact hji (hr.injective this)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hne : toLex (ridx j, cidx j) ≠ q := fun heq => h ⟨j, heq⟩
    simp [hne]

private lemma perm_monomial_lt_diag {n m r : ℕ} {ridx : Fin r → Fin n} {cidx : Fin r → Fin m}
    (hr : StrictMono ridx) (hc : StrictMono cidx) {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    (∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx (σ i))) 1) ≺[rowLex n m]
      diagExp ridx cidx := by
  have hex : ∃ i : Fin r, σ i ≠ i := by
    by_contra hall
    push Not at hall
    exact hσ (Equiv.ext hall)
  let S : Finset (Fin r) := Finset.univ.filter (fun i => σ i ≠ i)
  have hSne : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i0 : Fin r := S.min' hSne
  have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
  have hi0_ne : σ i0 ≠ i0 := (Finset.mem_filter.mp hi0_mem).2
  have hlt_fix : ∀ j : Fin r, j < i0 → σ j = j := by
    intro j hj
    by_contra hne
    have hjm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact absurd (Finset.min'_le S j hjm) (not_le.mpr hj)
  have hi0_lt : i0 < σ i0 := by
    by_contra hle
    have hlt : σ i0 < i0 := lt_of_le_of_ne (le_of_not_gt hle) hi0_ne
    have hfix := hlt_fix (σ i0) hlt
    exact hi0_ne (σ.injective hfix)
  -- At p = toLex (ridx i0, cidx i0): LHS has 0, RHS has 1; for all q < p: LHS = RHS!
  let a : LexIdx n m →₀ ℕ := ∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx (σ i))) 1
  have ha_apply : ∀ q : LexIdx n m,
      a q = if ∃ i : Fin r, toLex (ridx i, cidx (σ i)) = q then 1 else 0 := by
    intro q
    simp only [a, Finsupp.finsetSum_apply]
    by_cases h : ∃ i : Fin r, toLex (ridx i, cidx (σ i)) = q
    · rw [if_pos h]
      rcases h with ⟨i, hi⟩
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hne : toLex (ridx j, cidx (σ j)) ≠ q := by
          intro heq
          exact hji (hr.injective (congrArg (fun x => (ofLex x).1) (heq.trans hi.symm)))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      have hne : toLex (ridx j, cidx (σ j)) ≠ q := fun heq => h ⟨j, heq⟩
      simp [hne]
  let p : LexIdx n m := toLex (ridx i0, cidx i0)
  apply lex_lt_of_first_diff p
  · rw [ha_apply p, diagExp_apply_of_strictMono hr p, if_neg, if_pos ⟨i0, rfl⟩]
    · exact zero_lt_one
    · rintro ⟨j, hj⟩
      have hjr : ridx j = ridx i0 := congrArg (fun x => (ofLex x).1) hj
      have hji : j = i0 := hr.injective hjr
      subst hji
      have hjc : cidx (σ i0) = cidx i0 := congrArg (fun x => (ofLex x).2) hj
      exact hi0_ne (hc.injective hjc)
  · intro q hqp
    rw [ha_apply q, diagExp_apply_of_strictMono hr q]
    have hiff : (∃ i : Fin r, toLex (ridx i, cidx (σ i)) = q) ↔
        (∃ i : Fin r, toLex (ridx i, cidx i) = q) := by
      constructor
      · rintro ⟨i, hi⟩
        have hlt_i : i < i0 := by
          rw [← hi] at hqp
          rcases Prod.Lex.lt_iff.mp hqp with h1 | ⟨h1, h2⟩
          · exact hr.lt_iff_lt.mp h1
          · have h_eq : i = i0 := hr.injective h1
            subst h_eq
            exact absurd (hc.lt_iff_lt.mp h2) (not_lt.mpr hi0_lt.le)
        exact ⟨i, by rw [hlt_fix i hlt_i] at hi; exact hi⟩
      · rintro ⟨i, hi⟩
        have hlt_i : i < i0 := by
          rw [← hi] at hqp
          rcases Prod.Lex.lt_iff.mp hqp with h1 | ⟨h1, h2⟩
          · exact hr.lt_iff_lt.mp h1
          · have h_eq : i = i0 := hr.injective h1
            subst h_eq
            exact absurd h2 (lt_irrefl _)
        exact ⟨i, by rw [hlt_fix i hlt_i]; exact hi⟩
    by_cases h : ∃ i : Fin r, toLex (ridx i, cidx i) = q
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma prod_X_eq_monomial {K : Type} [Field K] {σ ι : Type*} (s : Finset ι) (f : ι → σ) :
    ∏ i ∈ s, (X (f i) : MvPolynomial σ K) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul, one_mul]

private lemma lexMinor_degree_and_lc {K : Type} [Field K] {n m r : ℕ}
    {ridx : Fin r → Fin n} {cidx : Fin r → Fin m}
    (hr : StrictMono ridx) (hc : StrictMono cidx) :
    (rowLex n m).degree (lexMinor (K := K) ridx cidx) = diagExp ridx cidx ∧
    (rowLex n m).leadingCoeff (lexMinor (K := K) ridx cidx) = 1 := by
  let tail : MvPolynomial (LexIdx n m) K :=
    ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin r)),
      ((Equiv.Perm.sign σ : ℤ) : K) •
        monomial (∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx (σ i))) 1) (1 : K)
  have hdet : lexMinor (K := K) ridx cidx = monomial (diagExp ridx cidx) (1 : K) + tail := by
    unfold lexMinor
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin r)))]
    congr 1
    · simp only [Equiv.Perm.sign_one, one_smul, Matrix.transpose_apply, Matrix.of_apply,
        Equiv.Perm.coe_one, id_eq, diagExp]
      exact prod_X_eq_monomial Finset.univ (fun i => toLex (ridx i, cidx i))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K,
        prod_X_eq_monomial Finset.univ (fun i => toLex (ridx i, cidx (σ i)))]
  have htail_lt : tail = 0 ∨ (rowLex n m).degree tail ≺[rowLex n m] diagExp ridx cidx := by
    by_cases ht0 : tail = 0
    · exact Or.inl ht0
    · right
      have hmem : (rowLex n m).degree tail ∈ tail.support :=
        (MonomialOrder.degree_mem_support_iff (m := rowLex n m) tail).mpr ht0
      have hsub : tail.support ⊆ (Finset.univ.erase (1 : Equiv.Perm (Fin r))).biUnion (fun σ =>
          (((Equiv.Perm.sign σ : ℤ) : K) •
            monomial (∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx (σ i))) 1) (1 : K)).support) :=
        MvPolynomial.support_sum
      rcases Finset.mem_biUnion.mp (hsub hmem) with ⟨σ, hσ, hdegσ⟩
      have hσne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hdegσ
      have heq : (rowLex n m).degree tail = ∑ i : Fin r, Finsupp.single (toLex (ridx i, cidx (σ i))) 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdegσ)
      rw [heq]
      exact perm_monomial_lt_diag hr hc hσne
  rw [hdet]
  have hlead_deg : (rowLex n m).degree (monomial (diagExp ridx cidx) (1 : K)) = diagExp ridx cidx := by
    classical
    rw [MonomialOrder.degree_monomial, if_neg one_ne_zero]
  rcases htail_lt with ht0 | htlt
  · rw [ht0, add_zero]
    exact ⟨hlead_deg, MonomialOrder.leadingCoeff_monomial _⟩
  · have hlt : (rowLex n m).degree tail ≺[rowLex n m]
        (rowLex n m).degree (monomial (diagExp ridx cidx) (1 : K)) := by
      rw [hlead_deg]; exact htlt
    refine ⟨?_, ?_⟩
    · rw [MonomialOrder.degree_add_of_lt hlt, hlead_deg]
    · rw [MonomialOrder.leadingCoeff_add_of_lt hlt, MonomialOrder.leadingCoeff_monomial]

/-! ### Section 5: Shifted ideals and Gröbner leading-monomial divisibility -/

private noncomputable def shiftedJ1 (K : Type) [Field K] (n m : ℕ) :
    Ideal (MvPolynomial (LexIdx n m) K) :=
  Ideal.span {p | ∃ c : Fin n → Fin m, (∀ j, 0 < (c j).val) ∧
    p = lexMinor (K := K) id c}

private noncomputable def shiftedJ2 (K : Type) [Field K] (n m k : ℕ) :
    Ideal (MvPolynomial (LexIdx n m) K) :=
  Ideal.span {p | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m), (∀ j, (c j).val < k) ∧
    p = lexMinor (K := K) r c}

/-- Every `k × k` minor in `shiftedJ2` is either `0` or `±` a strictly increasing row minor on `0..k-1`. -/
private lemma shiftedJ2_eq_span_strictMono (K : Type) [Field K] {n m k : ℕ} (hkm : k ≤ m) :
    shiftedJ2 K n m k = Ideal.span (Set.range fun r : {r : Fin k → Fin n // StrictMono r} =>
      lexMinor (K := K) r.1 (fun j : Fin k => ⟨j.val, by omega⟩)) := by
  apply le_antisymm
  · rw [shiftedJ2, Ideal.span_le]
    rintro p ⟨r, c, hclt, rfl⟩
    by_cases hrinj : Function.Injective r
    · by_cases hcinj : Function.Injective c
      · -- First permute rows to strictly increasing r'
        let imgR : Finset (Fin n) := Finset.univ.image r
        have hcardR : imgR.card = k := by rw [Finset.card_image_of_injective _ hrinj, Finset.card_fin]
        let eR := imgR.orderIsoOfFin hcardR
        let fR : Fin k → Fin k := fun i => eR.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
        have hfR : Function.Injective fR := fun a b hab =>
          hrinj (congrArg Subtype.val (eR.symm.injective hab))
        let σR : Equiv.Perm (Fin k) := (Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)).symm
        let r' : Fin k → Fin n := fun i => (eR i).1
        have hr'_sm : StrictMono r' := fun a b hab => eR.strictMono hab
        have hr_eq : ∀ i, r (σR i) = r' i := fun i => by
          have h1 : fR (σR i) = i := (Equiv.ofBijective fR _).apply_symm_apply i
          simpa [fR, r'] using congrArg (fun x => (eR x).1) h1
        -- Next permute columns: c maps Fin k injectively into {j : Fin m | j.val < k} (which has size k)
        let fC : Fin k → Fin k := fun j => ⟨(c j).val, hclt j⟩
        have hfC : Function.Injective fC := fun a b hab =>
          hcinj (Fin.ext (show (c a).val = (c b).val from congrArg (Fin.val : Fin k → ℕ) hab))
        let σC : Equiv.Perm (Fin k) := (Equiv.ofBijective fC (Finite.injective_iff_bijective.mp hfC)).symm
        have hc_eq : ∀ j : Fin k, c (σC j) = ⟨j.val, by omega⟩ := fun j => by
          have h1 : fC (σC j) = j := (Equiv.ofBijective fC _).apply_symm_apply j
          exact Fin.ext (show (c (σC j)).val = j.val from congrArg (Fin.val : Fin k → ℕ) h1)
        have hdet : lexMinor (K := K) r c =
            C (((Equiv.Perm.sign σR : ℤ) : K) * ((Equiv.Perm.sign σC : ℤ) : K)) *
              lexMinor (K := K) r' (fun j : Fin k => ⟨j.val, by omega⟩) := by
          unfold lexMinor
          let M0 : Matrix (Fin k) (Fin k) (MvPolynomial (LexIdx n m) K) :=
            Matrix.of fun i j => X (toLex (r i, c j))
          have hsub : (Matrix.of fun i j : Fin k =>
              (X (toLex (r' i, ⟨j.val, by omega⟩)) : MvPolynomial (LexIdx n m) K)) =
              (M0.submatrix σR id).submatrix id σC := by
            ext i j; simp [M0, hr_eq, hc_eq]
          rw [hsub, Matrix.det_permute', Matrix.det_permute]
          have hcastR : ((Equiv.Perm.sign σR : ℤ) : MvPolynomial (LexIdx n m) K) =
              C ((Equiv.Perm.sign σR : ℤ) : K) :=
            (map_intCast (C : K →+* MvPolynomial (LexIdx n m) K) _).symm
          have hcastC : ((Equiv.Perm.sign σC : ℤ) : MvPolynomial (LexIdx n m) K) =
              C ((Equiv.Perm.sign σC : ℤ) : K) :=
            (map_intCast (C : K →+* MvPolynomial (LexIdx n m) K) _).symm
          rw [hcastR, hcastC]
          have hsqR : ((Equiv.Perm.sign σR : ℤ) : K) * ((Equiv.Perm.sign σR : ℤ) : K) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σR) with h | h <;> simp [h]
          have hsqC : ((Equiv.Perm.sign σC : ℤ) : K) * ((Equiv.Perm.sign σC : ℤ) : K) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σC) with h | h <;> simp [h]
          rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
          have h1 : (((Equiv.Perm.sign σR : ℤ) : K) * ((Equiv.Perm.sign σC : ℤ) : K)) *
              ((Equiv.Perm.sign σC : ℤ) : K) * ((Equiv.Perm.sign σR : ℤ) : K) = 1 := by
            calc _ = ((Equiv.Perm.sign σR : ℤ) : K) * (((Equiv.Perm.sign σC : ℤ) : K) *
                    ((Equiv.Perm.sign σC : ℤ) : K)) * ((Equiv.Perm.sign σR : ℤ) : K) := by ring
              _ = ((Equiv.Perm.sign σR : ℤ) : K) * ((Equiv.Perm.sign σR : ℤ) : K) := by rw [hsqC, mul_one]
              _ = 1 := hsqR
          rw [h1, map_one, one_mul]
        rw [SetLike.mem_coe, hdet]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span
          (Set.mem_range_self (⟨r', hr'_sm⟩ : {r : Fin k → Fin n // StrictMono r})))
      · unfold Function.Injective at hcinj; push Not at hcinj
        rcases hcinj with ⟨j₁, j₂, heq, hne⟩
        have h0 : lexMinor (K := K) r c = 0 :=
          Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
        rw [SetLike.mem_coe, h0]; exact Ideal.zero_mem _
    · unfold Function.Injective at hrinj; push Not at hrinj
      rcases hrinj with ⟨i₁, i₂, heq, hne⟩
      have h0 : lexMinor (K := K) r c = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun j => by simp [heq])
      rw [SetLike.mem_coe, h0]; exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro p ⟨⟨r, _⟩, rfl⟩
    exact Ideal.subset_span ⟨r, fun j => ⟨j.val, by omega⟩, fun j => j.isLt, rfl⟩

/-- Homogeneity of `maxMinorsIdeal`: every homogeneous component of a member is also a member. -/
private lemma homogeneousComponent_mem_maxMinors {K : Type} [Field K] {r s : ℕ}
    {f : MvPolynomial (Fin r × Fin s) K} (hf : f ∈ maxMinorsIdeal K r s) (D : ℕ) :
    homogeneousComponent D f ∈ maxMinorsIdeal K r s := by
  have hhom_gen : ∀ g ∈ {p : MvPolynomial (Fin r × Fin s) K | ∃ c : Fin r → Fin s,
      p = (Matrix.of fun i j : Fin r => (X (i, c j) : MvPolynomial (Fin r × Fin s) K)).det},
      g.IsHomogeneous r := by
    rintro g ⟨c, rfl⟩
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply IsHomogeneous.sum
    intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_eq_C_mul]
    have hprod : (∏ i : Fin r, (X (i, c (σ i)) : MvPolynomial (Fin r × Fin s) K)).IsHomogeneous r := by
      have := IsHomogeneous.prod (Finset.univ : Finset (Fin r))
        (fun i => (X (i, c (σ i)) : MvPolynomial (Fin r × Fin s) K)) (fun _ => 1)
        (fun _ _ => isHomogeneous_X K _)
      simpa using this
    simpa using (isHomogeneous_C (Fin r × Fin s) ((Equiv.Perm.sign σ : ℤ) : K)).mul hprod
  revert D
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g hg D
    have hg_hom : g.IsHomogeneous r := hhom_gen g hg
    rw [homogeneousComponent_of_mem hg_hom]
    split_ifs
    · exact Ideal.subset_span hg
    · exact Ideal.zero_mem _
  · intro D
    simp
  · intro x y _ _ hx hy D
    rw [map_add]
    exact Ideal.add_mem _ (hx D) (hy D)
  · intro a x _ hx D
    rw [smul_eq_mul, ← sum_homogeneousComponent a, Finset.sum_mul, map_sum]
    apply Ideal.sum_mem
    intro j _
    by_cases hj : j ≤ D
    · have hmul : homogeneousComponent D (homogeneousComponent j a * x) =
          homogeneousComponent j a * homogeneousComponent (D - j) x := by
        conv_lhs => rw [← sum_homogeneousComponent x, Finset.mul_sum, map_sum]
        by_cases hle : D - j ≤ x.totalDegree
        · rw [Finset.sum_eq_single (D - j)]
          · have hh := (homogeneousComponent_isHomogeneous j a).mul
              (homogeneousComponent_isHomogeneous (D - j) x)
            rw [homogeneousComponent_of_mem hh, if_pos (by omega)]
          · intro t _ hne
            have hh := (homogeneousComponent_isHomogeneous j a).mul
              (homogeneousComponent_isHomogeneous t x)
            rw [homogeneousComponent_of_mem hh, if_neg (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
        · rw [homogeneousComponent_eq_zero (φ := x) (n := D - j) (by omega), mul_zero]
          apply Finset.sum_eq_zero
          intro t ht
          have htlt : t ≤ x.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hh := (homogeneousComponent_isHomogeneous j a).mul
            (homogeneousComponent_isHomogeneous t x)
          rw [homogeneousComponent_of_mem hh, if_neg (by omega)]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (hx (D - j))
    · have hzero : homogeneousComponent D (homogeneousComponent j a * x) = 0 := by
        conv_lhs => rw [← sum_homogeneousComponent x, Finset.mul_sum, map_sum]
        apply Finset.sum_eq_zero
        intro t _
        have hh := (homogeneousComponent_isHomogeneous j a).mul
          (homogeneousComponent_isHomogeneous t x)
        rw [homogeneousComponent_of_mem hh, if_neg (by omega)]
      rw [hzero]
      exact Ideal.zero_mem _

/-- Every nonzero polynomial in `shiftedJ1 K n m` (with `1 ≤ n < m`) has leading monomial
divisible by the diagonal of some strictly increasing `n × n` minor in columns `1..m-1`. -/
private lemma shiftedJ1_exists_diag_dvd {K : Type} [Field K] {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n < m)
    {f : MvPolynomial (LexIdx n m) K} (hf : f ∈ shiftedJ1 K n m) (hf0 : f ≠ 0) :
    ∃ c : Fin n → Fin m, StrictMono c ∧ (∀ j, 0 < (c j).val) ∧
      diagExp id c ≤ (rowLex n m).degree f := by
  let ι := {c : Fin n → Fin m // StrictMono c ∧ ∀ j, 0 < (c j).val}
  let b : ι → MvPolynomial (LexIdx n m) K := fun c => lexMinor (K := K) id c.1
  have hb_deg : ∀ i : ι, (rowLex n m).degree (b i) = diagExp id i.1 :=
    fun i => (lexMinor_degree_and_lc strictMono_id i.2.1).1
  have hb_lc : ∀ i : ι, (rowLex n m).leadingCoeff (b i) = 1 :=
    fun i => (lexMinor_degree_and_lc strictMono_id i.2.1).2
  have hb_unit : ∀ i : ι, IsUnit ((rowLex n m).leadingCoeff (b i)) := by
    intro i; rw [hb_lc i]; exact isUnit_one
  obtain ⟨g, r, hdiv, hdeg_le, hr_red⟩ := MonomialOrder.div (m := rowLex n m) hb_unit f
  -- Show the remainder `r` is in `shiftedJ1` and equals `0` via `std_vanish_of_eval_rank_lt`.
  have hlin_mem : Finsupp.linearCombination _ b g ∈ shiftedJ1 K n m := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Ideal.sum_mem
    intro i _
    rw [smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.1, i.2.2, rfl⟩)
  have hr_mem : r ∈ shiftedJ1 K n m := by
    have : r = f - Finsupp.linearCombination _ b g := eq_sub_of_add_eq' hdiv.symm
    rw [this]
    exact Ideal.sub_mem _ hf hlin_mem
  have hr0 : r = 0 := by
    -- Split `LexIdx n m` into column `0` (`Fin n`) and columns `1..m-1` (`Fin n × Fin (m - 1)`).
    let s := m - 1
    have hns : n ≤ s := by omega
    let eVar : LexIdx n m ≃ Fin n ⊕ (Fin n × Fin s) :=
      { toFun := fun q =>
          let p := ofLex q
          if hj : p.2.val = 0 then Sum.inl p.1
          else Sum.inr (p.1, ⟨p.2.val - 1, by omega⟩)
        invFun := fun q => match q with
          | Sum.inl i => toLex (i, ⟨0, by omega⟩)
          | Sum.inr (i, j) => toLex (i, ⟨j.val + 1, by omega⟩)
        left_inv := by
          intro q
          rcases Equiv.surjective toLex q with ⟨⟨i, j⟩, rfl⟩
          by_cases hj : j.val = 0
          · simp only [ofLex_toLex, hj, ↓reduceDIte]
            exact congrArg toLex (Prod.ext rfl (Fin.ext (by dsimp; omega)))
          · simp only [ofLex_toLex, hj, ↓reduceDIte]
            exact congrArg toLex (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        right_inv := by
          rintro (i | ⟨i, j⟩) <;> simp }
    let r' : MvPolynomial (Fin n ⊕ (Fin n × Fin s)) K := rename eVar r
    -- Every slice of `r'` along column 0 belongs to `maxMinorsIdeal K n s`.
    have hr'_slice_mem : ∀ c0 : Fin n →₀ ℕ,
        coeff c0 (sumAlgEquiv K (Fin n) (Fin n × Fin s) r') ∈ maxMinorsIdeal K n s := by
      -- Push `shiftedJ1` along `sumAlgEquiv ∘ rename eVar` into `Ideal.map C (maxMinorsIdeal K n s)`.
      let Ψ : MvPolynomial (LexIdx n m) K →ₐ[K]
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin s) K) :=
        (sumAlgEquiv K (Fin n) (Fin n × Fin s)).toAlgHom.comp (rename eVar)
      have hΨ_gen : ∀ g0 ∈ {p : MvPolynomial (LexIdx n m) K | ∃ c : Fin n → Fin m,
          (∀ j, 0 < (c j).val) ∧ p = lexMinor (K := K) id c},
          ∀ c0 : Fin n →₀ ℕ, coeff c0 (Ψ g0) ∈ maxMinorsIdeal K n s := by
        rintro g0 ⟨c, hcpos, rfl⟩ c0
        have hΨ_eq : Ψ (lexMinor (K := K) id c) =
            C ((Matrix.of fun i j : Fin n =>
              (X (i, ⟨(c j).val - 1, by omega⟩) : MvPolynomial (Fin n × Fin s) K)).det) := by
          unfold lexMinor
          rw [AlgHom.map_det, RingHom.map_det]
          congr 1
          ext i j
          have hne0 : (c j).val ≠ 0 := by have := hcpos j; omega
          simp [Ψ, eVar, hne0, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]
        rw [hΨ_eq, coeff_C]
        split_ifs
        · exact Ideal.subset_span ⟨fun j => ⟨(c j).val - 1, by omega⟩, rfl⟩
        · exact Ideal.zero_mem _
      have hmem_all : ∀ x ∈ shiftedJ1 K n m, ∀ c0 : Fin n →₀ ℕ,
          coeff c0 (Ψ x) ∈ maxMinorsIdeal K n s := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · exact hΨ_gen
        · intro c0; simp
        · intro x y _ _ hx hy c0
          rw [map_add, coeff_add]
          exact Ideal.add_mem _ (hx c0) (hy c0)
        · intro a x _ hx c0
          rw [smul_eq_mul, map_mul, coeff_mul]
          apply Ideal.sum_mem
          intro p _
          exact Ideal.mul_mem_left _ _ (hx p.2)
      exact hmem_all r hr_mem
    -- Every slice of `r'` is diagonal-free on `Fin n × Fin s`.
    have hr'_slice_free : ∀ c0 : Fin n →₀ ℕ,
        ∀ e ∈ (coeff c0 (sumAlgEquiv K (Fin n) (Fin n × Fin s) r')).support, IsDiagFree e := by
      intro c0 e he col hcol
      have hmem_r' : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c0, e)) ∈ r'.support := by
        rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
        exact mem_support_iff.mp he
      have hmem_r : (Finsupp.equivMapDomain eVar.symm
          (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c0, e))) ∈ r.support := by
        rw [mem_support_iff]
        have hren := coeff_rename_mapDomain eVar eVar.injective r
          (Finsupp.equivMapDomain eVar.symm
            (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c0, e)))
        rw [mapDomain_equivMapDomain_symm] at hren
        rw [← hren]
        exact mem_support_iff.mp hmem_r'
      let col' : Fin n → Fin m := fun i => ⟨(col i).val + 1, by omega⟩
      have hcol'_sm : StrictMono col' := fun a b hab => by
        change (col a).val + 1 < (col b).val + 1
        exact Nat.add_lt_add_right (hcol hab) 1
      have hcol'_pos : ∀ i, 0 < (col' i).val := fun i => by simp [col']
      have hnotle := hr_red _ hmem_r ⟨col', hcol'_sm, hcol'_pos⟩
      rw [hb_deg] at hnotle
      by_contra hall
      push Not at hall
      apply hnotle
      intro q
      rw [diagExp_apply_of_strictMono strictMono_id q]
      split_ifs with hq
      · rcases hq with ⟨i, hi⟩
        dsimp only [id_eq] at hi
        rw [← hi, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
        have hmap : eVar (toLex (i, col' i)) = Sum.inr (i, col i) := by
          simp [eVar, col']
        rw [hmap]
        have hval : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c0, e)) (Sum.inr (i, col i)) =
            e (i, col i) := by
          simp [Finsupp.sumFinsuppAddEquivProdFinsupp]
        rw [hval]
        exact Nat.pos_of_ne_zero (hall i)
      · exact Nat.zero_le _
    -- Each slice equals 0 by decomposing into homogeneous components and applying `std_vanish_of_eval_rank_lt`!
    have hr'_zero : r' = 0 := by
      apply (sumAlgEquiv K (Fin n) (Fin n × Fin s)).injective
      rw [map_zero]
      apply MvPolynomial.ext
      intro c0
      rw [coeff_zero]
      set sl := coeff c0 (sumAlgEquiv K (Fin n) (Fin n × Fin s) r')
      rw [← sum_homogeneousComponent sl]
      apply Finset.sum_eq_zero
      intro D _
      have hD_mem : homogeneousComponent D sl ∈ maxMinorsIdeal K n s :=
        homogeneousComponent_mem_maxMinors (hr'_slice_mem c0) D
      have hD_free : ∀ e ∈ (homogeneousComponent D sl).support, IsDiagFree e := by
        intro e he
        have he_sl : e ∈ sl.support := by
          rw [mem_support_iff] at he ⊢
          rw [coeff_homogeneousComponent] at he
          split_ifs at he with hdeg
          · exact he
          · exact absurd rfl he
        exact hr'_slice_free c0 e he_sl
      have hD_eval : ∀ (R : Type) [CommRing R] [Algebra K R]
          (A : Matrix (Fin n) (Fin (n - 1)) R) (B : Matrix (Fin (n - 1)) (Fin s) R),
          aeval (fun p : Fin n × Fin s => (A * B) p.1 p.2) (homogeneousComponent D sl) = 0 :=
        fun R _ _ A B => aeval_maxMinor_mul_eq_zero hn A B hD_mem
      exact std_vanish_of_eval_rank_lt (n + s) n s le_rfl hn hns D (homogeneousComponent D sl)
        (homogeneousComponent_isHomogeneous D sl) hD_free hD_eval
    apply (renameEquiv K eVar).injective
    simpa [r'] using hr'_zero
  rw [hr0, add_zero] at hdiv
  -- Since `f ≠ 0`, `(rowLex n m).degree f` belongs to `(b i * g i).support` for some `i`.
  have hdeg_mem : (rowLex n m).degree f ∈ (∑ i ∈ g.support, g i • b i).support := by
    have hsum_eq : f = ∑ i ∈ g.support, g i • b i := by
      rw [hdiv, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← hsum_eq]
    exact (MonomialOrder.degree_mem_support_iff (m := rowLex n m) f).mpr hf0
  have hsub : (∑ i ∈ g.support, g i • b i).support ⊆
      g.support.biUnion (fun i => (g i • b i).support) := MvPolynomial.support_sum
  rcases Finset.mem_biUnion.mp (hsub hdeg_mem) with ⟨i, hi, hmem_i⟩
  rw [smul_eq_mul, mul_comm] at hmem_i
  have hle1 : (rowLex n m).degree f ≼[rowLex n m] (rowLex n m).degree (b i * g i) :=
    MonomialOrder.le_degree hmem_i
  have hle2 : (rowLex n m).degree (b i * g i) ≼[rowLex n m] (rowLex n m).degree f := hdeg_le i
  have hdeg_eq : (rowLex n m).degree (b i * g i) = (rowLex n m).degree f :=
    (rowLex n m).toSyn.injective (le_antisymm hle2 hle1)
  have hgi0 : g i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hlc_ne : (rowLex n m).leadingCoeff (b i) * (rowLex n m).leadingCoeff (g i) ≠ 0 := by
    rw [hb_lc i, one_mul]
    exact (MonomialOrder.leadingCoeff_ne_zero_iff (m := rowLex n m)).mpr hgi0
  have hdeg_mul : (rowLex n m).degree (b i * g i) =
      (rowLex n m).degree (b i) + (rowLex n m).degree (g i) :=
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero hlc_ne
  refine ⟨i.1, i.2.1, i.2.2, ?_⟩
  rw [← hb_deg i, ← hdeg_eq, hdeg_mul]
  exact le_self_add

/-- Every nonzero polynomial in `shiftedJ2 K n m k` (with `1 ≤ k ≤ n ≤ m`) has leading monomial
divisible by the diagonal of some strictly increasing `k × k` minor on columns `0..k-1`. -/
private lemma shiftedJ2_exists_diag_dvd {K : Type} [Field K] {n m k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m)
    {f : MvPolynomial (LexIdx n m) K} (hf : f ∈ shiftedJ2 K n m k) (hf0 : f ≠ 0) :
    ∃ r : Fin k → Fin n, StrictMono r ∧
      diagExp r (fun j : Fin k => ⟨j.val, by omega⟩) ≤ (rowLex n m).degree f := by
  let c0 : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
  have hc0_sm : StrictMono c0 := fun a b hab => hab
  let ι := {r : Fin k → Fin n // StrictMono r}
  let b : ι → MvPolynomial (LexIdx n m) K := fun r => lexMinor (K := K) r.1 c0
  have hb_deg : ∀ i : ι, (rowLex n m).degree (b i) = diagExp i.1 c0 :=
    fun i => (lexMinor_degree_and_lc i.2 hc0_sm).1
  have hb_lc : ∀ i : ι, (rowLex n m).leadingCoeff (b i) = 1 :=
    fun i => (lexMinor_degree_and_lc i.2 hc0_sm).2
  have hb_unit : ∀ i : ι, IsUnit ((rowLex n m).leadingCoeff (b i)) := by
    intro i; rw [hb_lc i]; exact isUnit_one
  obtain ⟨g, rem, hdiv, hdeg_le, hr_red⟩ := MonomialOrder.div (m := rowLex n m) hb_unit f
  have hlin_mem : Finsupp.linearCombination _ b g ∈ shiftedJ2 K n m k := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Ideal.sum_mem
    intro i _
    rw [smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.1, c0, fun j => j.isLt, rfl⟩)
  have hr_mem : rem ∈ shiftedJ2 K n m k := by
    have : rem = f - Finsupp.linearCombination _ b g := eq_sub_of_add_eq' hdiv.symm
    rw [this]
    exact Ideal.sub_mem _ hf hlin_mem
  have hr0 : rem = 0 := by
    -- Split `LexIdx n m` into columns `k..m-1` (`Fin n × Fin (m - k)`) and TRANSPOSED columns `0..k-1` (`Fin k × Fin n`)!
    let eVar : LexIdx n m ≃ (Fin n × Fin (m - k)) ⊕ (Fin k × Fin n) :=
      { toFun := fun q =>
          let p := ofLex q
          if hj : p.2.val < k then Sum.inr (⟨p.2.val, hj⟩, p.1)
          else Sum.inl (p.1, ⟨p.2.val - k, by omega⟩)
        invFun := fun q => match q with
          | Sum.inl (i, j) => toLex (i, ⟨j.val + k, by omega⟩)
          | Sum.inr (j, i) => toLex (i, ⟨j.val, by omega⟩)
        left_inv := by
          intro q
          rcases Equiv.surjective toLex q with ⟨⟨i, j⟩, rfl⟩
          by_cases hj : j.val < k
          · simp only [ofLex_toLex, hj, ↓reduceDIte]
          · simp only [ofLex_toLex, hj, ↓reduceDIte]
            exact congrArg toLex (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        right_inv := by
          rintro (⟨i, j⟩ | ⟨j, i⟩)
          · have hnk : ¬ (j.val + k < k) := by omega
            simp [hnk]
          · simp [j.isLt] }
    let r' : MvPolynomial ((Fin n × Fin (m - k)) ⊕ (Fin k × Fin n)) K := rename eVar rem
    -- Every slice of `r'` belongs to `maxMinorsIdeal K k n` (using `Matrix.det_transpose`).
    have hr'_slice_mem : ∀ c_out : (Fin n × Fin (m - k)) →₀ ℕ,
        coeff c_out (sumAlgEquiv K (Fin n × Fin (m - k)) (Fin k × Fin n) r') ∈
          maxMinorsIdeal K k n := by
      let Ψ : MvPolynomial (LexIdx n m) K →ₐ[K]
          MvPolynomial (Fin n × Fin (m - k)) (MvPolynomial (Fin k × Fin n) K) :=
        (sumAlgEquiv K (Fin n × Fin (m - k)) (Fin k × Fin n)).toAlgHom.comp (rename eVar)
      have hΨ_gen : ∀ g0 ∈ {p : MvPolynomial (LexIdx n m) K | ∃ r : Fin k → Fin n,
          p = lexMinor (K := K) r c0},
          ∀ c_out : (Fin n × Fin (m - k)) →₀ ℕ, coeff c_out (Ψ g0) ∈ maxMinorsIdeal K k n := by
        rintro g0 ⟨r, rfl⟩ c_out
        have hΨ_eq : Ψ (lexMinor (K := K) r c0) =
            C ((Matrix.of fun j i : Fin k =>
              (X (j, r i) : MvPolynomial (Fin k × Fin n) K)).det) := by
          unfold lexMinor
          rw [← Matrix.det_transpose, AlgHom.map_det, RingHom.map_det]
          congr 1
          ext j i
          simp [Ψ, eVar, c0, j.isLt, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]
        rw [hΨ_eq, coeff_C]
        split_ifs
        · exact Ideal.subset_span ⟨r, rfl⟩
        · exact Ideal.zero_mem _
      have hr_span : rem ∈ Ideal.span {p : MvPolynomial (LexIdx n m) K | ∃ r : Fin k → Fin n,
          p = lexMinor (K := K) r c0} := by
        rw [shiftedJ2_eq_span_strictMono K (by omega)] at hr_mem
        refine Ideal.span_mono ?_ hr_mem
        rintro p ⟨⟨r, _⟩, rfl⟩
        exact ⟨r, rfl⟩
      have hmem_all : ∀ x ∈ Ideal.span {p : MvPolynomial (LexIdx n m) K | ∃ r : Fin k → Fin n,
          p = lexMinor (K := K) r c0}, ∀ c_out : (Fin n × Fin (m - k)) →₀ ℕ,
          coeff c_out (Ψ x) ∈ maxMinorsIdeal K k n := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · exact hΨ_gen
        · intro c_out; simp
        · intro x y _ _ hx hy c_out
          rw [map_add, coeff_add]
          exact Ideal.add_mem _ (hx c_out) (hy c_out)
        · intro a x _ hx c_out
          rw [smul_eq_mul, map_mul, coeff_mul]
          apply Ideal.sum_mem
          intro p _
          exact Ideal.mul_mem_left _ _ (hx p.2)
      exact hmem_all rem hr_span
    -- Every slice of `r'` is diagonal-free on `Fin k × Fin n`.
    have hr'_slice_free : ∀ c_out : (Fin n × Fin (m - k)) →₀ ℕ,
        ∀ e ∈ (coeff c_out (sumAlgEquiv K (Fin n × Fin (m - k)) (Fin k × Fin n) r')).support,
          IsDiagFree e := by
      intro c_out e he row hrow
      have hmem_r' : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c_out, e)) ∈ r'.support := by
        rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
        exact mem_support_iff.mp he
      have hmem_r : (Finsupp.equivMapDomain eVar.symm
          (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c_out, e))) ∈ rem.support := by
        rw [mem_support_iff]
        have hren := coeff_rename_mapDomain eVar eVar.injective rem
          (Finsupp.equivMapDomain eVar.symm
            (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c_out, e)))
        rw [mapDomain_equivMapDomain_symm] at hren
        rw [← hren]
        exact mem_support_iff.mp hmem_r'
      have hnotle := hr_red _ hmem_r ⟨row, hrow⟩
      rw [hb_deg] at hnotle
      by_contra hall
      push Not at hall
      apply hnotle
      intro q
      rw [diagExp_apply_of_strictMono hrow q]
      split_ifs with hq
      · rcases hq with ⟨j, hj⟩
        rw [← hj, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
        have hmap : eVar (toLex (row j, c0 j)) = Sum.inr (j, row j) := by
          simp [eVar, c0, j.isLt]
        rw [hmap]
        have hval : (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c_out, e)) (Sum.inr (j, row j)) =
            e (j, row j) := by
          simp [Finsupp.sumFinsuppAddEquivProdFinsupp]
        rw [hval]
        exact Nat.pos_of_ne_zero (hall j)
      · exact Nat.zero_le _
    have hr'_zero : r' = 0 := by
      apply (sumAlgEquiv K (Fin n × Fin (m - k)) (Fin k × Fin n)).injective
      rw [map_zero]
      apply MvPolynomial.ext
      intro c_out
      rw [coeff_zero]
      set sl := coeff c_out (sumAlgEquiv K (Fin n × Fin (m - k)) (Fin k × Fin n) r')
      rw [← sum_homogeneousComponent sl]
      apply Finset.sum_eq_zero
      intro D _
      have hD_mem : homogeneousComponent D sl ∈ maxMinorsIdeal K k n :=
        homogeneousComponent_mem_maxMinors (hr'_slice_mem c_out) D
      have hD_free : ∀ e ∈ (homogeneousComponent D sl).support, IsDiagFree e := by
        intro e he
        have he_sl : e ∈ sl.support := by
          rw [mem_support_iff] at he ⊢
          rw [coeff_homogeneousComponent] at he
          split_ifs at he with hdeg
          · exact he
          · exact absurd rfl he
        exact hr'_slice_free c_out e he_sl
      have hD_eval : ∀ (R : Type) [CommRing R] [Algebra K R]
          (A : Matrix (Fin k) (Fin (k - 1)) R) (B : Matrix (Fin (k - 1)) (Fin n) R),
          aeval (fun p : Fin k × Fin n => (A * B) p.1 p.2) (homogeneousComponent D sl) = 0 :=
        fun R _ _ A B => aeval_maxMinor_mul_eq_zero hk1 A B hD_mem
      exact std_vanish_of_eval_rank_lt (k + n) k n le_rfl hk1 hkn D (homogeneousComponent D sl)
        (homogeneousComponent_isHomogeneous D sl) hD_free hD_eval
    apply (renameEquiv K eVar).injective
    simpa [r'] using hr'_zero
  rw [hr0, add_zero] at hdiv
  have hdeg_mem : (rowLex n m).degree f ∈ (∑ i ∈ g.support, g i • b i).support := by
    have hsum_eq : f = ∑ i ∈ g.support, g i • b i := by
      rw [hdiv, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← hsum_eq]
    exact (MonomialOrder.degree_mem_support_iff (m := rowLex n m) f).mpr hf0
  have hsub : (∑ i ∈ g.support, g i • b i).support ⊆
      g.support.biUnion (fun i => (g i • b i).support) := MvPolynomial.support_sum
  rcases Finset.mem_biUnion.mp (hsub hdeg_mem) with ⟨i, hi, hmem_i⟩
  rw [smul_eq_mul, mul_comm] at hmem_i
  have hle1 : (rowLex n m).degree f ≼[rowLex n m] (rowLex n m).degree (b i * g i) :=
    MonomialOrder.le_degree hmem_i
  have hle2 : (rowLex n m).degree (b i * g i) ≼[rowLex n m] (rowLex n m).degree f := hdeg_le i
  have hdeg_eq : (rowLex n m).degree (b i * g i) = (rowLex n m).degree f :=
    (rowLex n m).toSyn.injective (le_antisymm hle2 hle1)
  have hgi0 : g i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hlc_ne : (rowLex n m).leadingCoeff (b i) * (rowLex n m).leadingCoeff (g i) ≠ 0 := by
    rw [hb_lc i, one_mul]
    exact (MonomialOrder.leadingCoeff_ne_zero_iff (m := rowLex n m)).mpr hgi0
  have hdeg_mul : (rowLex n m).degree (b i * g i) =
      (rowLex n m).degree (b i) + (rowLex n m).degree (g i) :=
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero hlc_ne
  refine ⟨i.1, i.2, ?_⟩
  rw [← hb_deg i, ← hdeg_eq, hdeg_mul]
  exact le_self_add

/-! ### Section 6: Disjoint-support intersection = product and main theorem -/

private lemma strictMono_val_le {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f) (i : Fin a) :
    i.val ≤ (f i).val := by
  rcases a with _ | a
  · exact i.elim0
  · induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (f j.castSucc).val < (f j.succ).val := hf j.castSucc_lt_succ
      have hcast : j.castSucc.val = j.val := rfl
      change j.val + 1 ≤ (f j.succ).val
      omega

private lemma strictMono_pos_val_lt {a b : ℕ} {f : Fin a → Fin b}
    (hf : StrictMono f) (hpos : ∀ i, 0 < (f i).val) (i : Fin a) :
    i.val < (f i).val := by
  rcases a with _ | a
  · exact i.elim0
  · induction i using Fin.induction with
    | zero => exact hpos 0
    | succ j ih =>
      have hlt : (f j.castSucc).val < (f j.succ).val := hf j.castSucc_lt_succ
      have hcast : j.castSucc.val = j.val := rfl
      change j.val + 1 < (f j.succ).val
      omega

private lemma shiftedJ1_inf_shiftedJ2 (K : Type) [Field K] {n m k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnm : n < m) :
    shiftedJ1 K n m ⊓ shiftedJ2 K n m k = shiftedJ1 K n m * shiftedJ2 K n m k := by
  apply le_antisymm _ Ideal.mul_le_inf
  intro f hf
  -- Well-founded induction on `(rowLex n m).toSyn ((rowLex n m).degree f)`.
  have hmain : ∀ d : (rowLex n m).syn,
      ∀ f : MvPolynomial (LexIdx n m) K,
        (rowLex n m).toSyn ((rowLex n m).degree f) = d →
        f ∈ shiftedJ1 K n m ⊓ shiftedJ2 K n m k →
        f ∈ shiftedJ1 K n m * shiftedJ2 K n m k := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro f hd hf
      by_cases hf0 : f = 0
      · rw [hf0]; exact Ideal.zero_mem _
      · obtain ⟨c1, hc1_sm, hc1_pos, hc1_le⟩ :=
          shiftedJ1_exists_diag_dvd (by omega) hnm hf.1 hf0
        obtain ⟨r2, hr2_sm, hr2_le⟩ :=
          shiftedJ2_exists_diag_dvd hk1 hkn (by omega) hf.2 hf0
        let c2 : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
        have hc2_sm : StrictMono c2 := fun a b hab => hab
        let g1 : MvPolynomial (LexIdx n m) K := lexMinor (K := K) id c1
        let g2 : MvPolynomial (LexIdx n m) K := lexMinor (K := K) r2 c2
        have hg1_mem : g1 ∈ shiftedJ1 K n m := Ideal.subset_span ⟨c1, hc1_pos, rfl⟩
        have hg2_mem : g2 ∈ shiftedJ2 K n m k := Ideal.subset_span ⟨r2, c2, fun j => j.isLt, rfl⟩
        have hg1_dl := lexMinor_degree_and_lc (K := K) strictMono_id hc1_sm
        have hg2_dl := lexMinor_degree_and_lc (K := K) hr2_sm hc2_sm
        have hmul_lc : (rowLex n m).leadingCoeff (g1 * g2) = 1 := by
          have hne : (rowLex n m).leadingCoeff g1 * (rowLex n m).leadingCoeff g2 ≠ 0 := by
            rw [hg1_dl.2, hg2_dl.2, one_mul]; exact one_ne_zero
          rw [MonomialOrder.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hne, hg1_dl.2, hg2_dl.2, one_mul]
        have hmul_deg : (rowLex n m).degree (g1 * g2) = diagExp id c1 + diagExp r2 c2 := by
          have hne : (rowLex n m).leadingCoeff g1 * (rowLex n m).leadingCoeff g2 ≠ 0 := by
            rw [hg1_dl.2, hg2_dl.2, one_mul]; exact one_ne_zero
          rw [MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero hne, hg1_dl.1, hg2_dl.1]
        have hmul_le : (rowLex n m).degree (g1 * g2) ≤ (rowLex n m).degree f := by
          rw [hmul_deg]
          intro q
          rw [Finsupp.add_apply, diagExp_apply_of_strictMono strictMono_id q,
            diagExp_apply_of_strictMono hr2_sm q]
          by_cases h1 : ∃ i : Fin n, toLex (id i, c1 i) = q
          · have h2 : ¬ ∃ j : Fin k, toLex (r2 j, c2 j) = q := by
              rintro ⟨j, hj⟩
              rcases h1 with ⟨i, hi⟩
              have heq := hi.trans hj.symm
              have hrow : i = r2 j := congrArg (fun x => (ofLex x).1) heq
              have hcol : c1 i = c2 j := congrArg (fun x => (ofLex x).2) heq
              have hlt1 : i.val < (c1 i).val := strictMono_pos_val_lt hc1_sm hc1_pos i
              have hle2 : j.val ≤ (r2 j).val := strictMono_val_le hr2_sm j
              have hcv : (c1 i).val = j.val := by simpa [c2] using congrArg Fin.val hcol
              have hrv : i.val = (r2 j).val := congrArg Fin.val hrow
              omega
            rw [if_pos h1, if_neg h2, add_zero]
            have := hc1_le q
            rwa [diagExp_apply_of_strictMono strictMono_id q, if_pos h1] at this
          · rw [if_neg h1, zero_add]
            have := hr2_le q
            rwa [diagExp_apply_of_strictMono hr2_sm q] at this
        have hdeg_f_ne : (rowLex n m).degree f ≠ 0 := by
          intro h0
          let i0 : Fin n := ⟨0, by omega⟩
          have h1 := hc1_le (toLex (i0, c1 i0))
          rw [h0, Finsupp.zero_apply, diagExp_apply_of_strictMono strictMono_id,
            if_pos ⟨i0, rfl⟩] at h1
          omega
        have hb_unit : IsUnit ((rowLex n m).leadingCoeff (g1 * g2)) := by
          rw [hmul_lc]; exact isUnit_one
        let f' := (rowLex n m).reduce hb_unit f
        have hlt : (rowLex n m).toSyn ((rowLex n m).degree f') < d := by
          rw [← hd]
          exact MonomialOrder.degree_reduce_lt hb_unit hmul_le hdeg_f_ne
        let qterm : MvPolynomial (LexIdx n m) K :=
          monomial ((rowLex n m).degree f - (rowLex n m).degree (g1 * g2))
            (hb_unit.unit⁻¹ * (rowLex n m).leadingCoeff f) * (g1 * g2)
        have hq_mem : qterm ∈ shiftedJ1 K n m * shiftedJ2 K n m k :=
          Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hg1_mem hg2_mem)
        have hf'_mem : f' ∈ shiftedJ1 K n m ⊓ shiftedJ2 K n m k := by
          have hq_inf : qterm ∈ shiftedJ1 K n m ⊓ shiftedJ2 K n m k :=
            Ideal.mul_le_inf hq_mem
          exact Ideal.sub_mem _ hf hq_inf
        have hf'_in_mul : f' ∈ shiftedJ1 K n m * shiftedJ2 K n m k :=
          ih ((rowLex n m).toSyn ((rowLex n m).degree f')) hlt f' rfl hf'_mem
        have hf_eq : f = f' + qterm := by
          simp [f', qterm, MonomialOrder.reduce]
        rw [hf_eq]
        exact Ideal.add_mem _ hf'_in_mul hq_mem
  exact hmain ((rowLex n m).toSyn ((rowLex n m).degree f)) f rfl hf

private lemma main_proof : ∀ (K : Type) [Field K] (n m k : ℕ), n ≤ m → 1 ≤ k → k ≤ n →
    Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
        (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))} ⊓
      Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
        (∀ j, (c j : ℕ) < k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))} =
    Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
        (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))} *
      Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
        (∀ j, (c j : ℕ) < k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))} := by
  intro K _ n m k hnm hk1 hkn
  by_cases hmeq : n = m
  · -- Case m = n: avoiding column k - 1 forces c : Fin n → Fin m to be non-injective, so J₁ = ⊥.
    have hJ1_bot : Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
        (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))} = ⊥ := by
      rw [eq_bot_iff, Ideal.span_le]
      rintro p ⟨c, hcne, rfl⟩
      have hnotinj : ¬ Function.Injective c := by
        intro hinj
        let img : Finset (Fin m) := Finset.univ.image c
        have hcard : img.card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hmeq]
        have huniv : img = Finset.univ :=
          Finset.eq_univ_of_card img (by rw [hcard, Fintype.card_fin])
        have hmem : (⟨k - 1, by omega⟩ : Fin m) ∈ img := by rw [huniv]; exact Finset.mem_univ _
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hval : (c j).val = k - 1 := congrArg Fin.val hj
        have := hcne j
        omega
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨j₁, j₂, heq, hne⟩
      have h0 : Matrix.det (Matrix.of fun i j : Fin n => (MvPolynomial.X (i, c j) : MvPolynomial (Fin n × Fin m) K)) = 0 :=
        Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
      rw [SetLike.mem_coe, h0]
      exact Ideal.zero_mem _
    rw [hJ1_bot, bot_inf_eq, Submodule.bot_mul]
  · -- Case n < m: move column k - 1 to index 0 via cyclic column permutation and apply `shiftedJ1_inf_shiftedJ2`.
    have hnlt : n < m := lt_of_le_of_ne hnm hmeq
    let colPerm : Fin m ≃ Fin m :=
      { toFun := fun j =>
          if h1 : j.val + 1 = k then ⟨0, by omega⟩
          else if h2 : j.val + 1 < k then ⟨j.val + 1, by omega⟩
          else j
        invFun := fun j =>
          if h1 : j.val = 0 then ⟨k - 1, by omega⟩
          else if h2 : j.val < k then ⟨j.val - 1, by omega⟩
          else j
        left_inv := by
          intro j
          by_cases h1 : j.val + 1 = k
          · simp only [h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          · by_cases h2 : j.val + 1 < k
            · have hne0 : j.val + 1 ≠ 0 := by omega
              simp only [h1, h2, hne0, ↓reduceDIte]; exact Fin.ext (by dsimp)
            · have hne0 : j.val ≠ 0 := by omega
              have hge : ¬ (j.val < k) := by omega
              simp only [h1, h2, hne0, hge, ↓reduceDIte]
        right_inv := by
          intro j
          by_cases h1 : j.val = 0
          · have hkk : k - 1 + 1 = k := by omega
            simp only [h1, hkk, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          · by_cases h2 : j.val < k
            · have hne : j.val - 1 + 1 ≠ k := by omega
              have hlt : j.val - 1 + 1 < k := by omega
              simp only [h1, h2, hne, hlt, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            · have hne : j.val + 1 ≠ k := by omega
              have hlt : ¬ (j.val + 1 < k) := by omega
              simp only [h1, h2, hne, hlt, ↓reduceDIte] }
    have hperm_pos : ∀ j : Fin m, (j.val + 1 ≠ k) ↔ 0 < (colPerm j).val := by
      intro j
      by_cases h1 : j.val + 1 = k
      · simp [colPerm, h1]
      · by_cases h2 : j.val + 1 < k
        · simp [colPerm, h1, h2]
        · simp only [colPerm, h1, h2, ↓reduceDIte, Equiv.coe_fn_mk]
          omega
    have hperm_lt : ∀ j : Fin m, j.val < k ↔ (colPerm j).val < k := by
      intro j
      by_cases h1 : j.val + 1 = k
      · simp [colPerm, h1]; omega
      · by_cases h2 : j.val + 1 < k
        · simp [colPerm, h1, h2]; omega
        · simp [colPerm, h1, h2]
    let e : (Fin n × Fin m) ≃ LexIdx n m :=
      (Equiv.prodCongr (Equiv.refl (Fin n)) colPerm).trans toLex
    let φ : MvPolynomial (Fin n × Fin m) K ≃ₐ[K] MvPolynomial (LexIdx n m) K :=
      renameEquiv K e
    set J1 := Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
      (∀ j, (c j : ℕ) + 1 ≠ k) ∧
      p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))}
    set J2 := Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
      (∀ j, (c j : ℕ) < k) ∧
      p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))}
    have hmap_J1 : Ideal.map φ.toRingHom J1 = shiftedJ1 K n m := by
      rw [Ideal.map_span]
      congr 1
      ext q
      constructor
      · rintro ⟨p, ⟨c, hcne, rfl⟩, rfl⟩
        refine ⟨colPerm ∘ c, fun j => (hperm_pos (c j)).mp (hcne j), ?_⟩
        unfold lexMinor
        change φ.toAlgHom ((Matrix.of fun i j : Fin n => X (i, c j)).det) = _
        rw [AlgHom.map_det]
        congr 1
        ext i j
        simp [φ, e, AlgHom.mapMatrix_apply]
      · rintro ⟨c', hc'pos, rfl⟩
        refine ⟨Matrix.det (Matrix.of fun i j : Fin n => X (i, colPerm.symm (c' j))),
          ⟨colPerm.symm ∘ c', fun j => ?_, rfl⟩, ?_⟩
        · exact (hperm_pos _).mpr (by simpa using hc'pos j)
        · unfold lexMinor
          change φ.toAlgHom ((Matrix.of fun i j : Fin n => X (i, colPerm.symm (c' j))).det) = _
          rw [AlgHom.map_det]
          congr 1
          ext i j
          simp [φ, e, AlgHom.mapMatrix_apply]
    have hmap_J2 : Ideal.map φ.toRingHom J2 = shiftedJ2 K n m k := by
      rw [Ideal.map_span]
      congr 1
      ext q
      constructor
      · rintro ⟨p, ⟨r, c, hclt, rfl⟩, rfl⟩
        refine ⟨r, colPerm ∘ c, fun j => (hperm_lt (c j)).mp (hclt j), ?_⟩
        unfold lexMinor
        change φ.toAlgHom ((Matrix.of fun i j : Fin k => X (r i, c j)).det) = _
        rw [AlgHom.map_det]
        congr 1
        ext i j
        simp [φ, e, AlgHom.mapMatrix_apply]
      · rintro ⟨r, c', hc'lt, rfl⟩
        refine ⟨Matrix.det (Matrix.of fun i j : Fin k => X (r i, colPerm.symm (c' j))),
          ⟨r, colPerm.symm ∘ c', fun j => ?_, rfl⟩, ?_⟩
        · exact (hperm_lt _).mpr (by simpa using hc'lt j)
        · unfold lexMinor
          change φ.toAlgHom ((Matrix.of fun i j : Fin k => X (r i, colPerm.symm (c' j))).det) = _
          rw [AlgHom.map_det]
          congr 1
          ext i j
          simp [φ, e, AlgHom.mapMatrix_apply]
    have hmap_symm_J1 : Ideal.map φ.symm.toRingHom (shiftedJ1 K n m) = J1 := by
      rw [← hmap_J1, Ideal.map_map]
      have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id _ := by
        apply RingHom.ext; intro x; exact φ.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    have hmap_symm_J2 : Ideal.map φ.symm.toRingHom (shiftedJ2 K n m k) = J2 := by
      rw [← hmap_J2, Ideal.map_map]
      have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id _ := by
        apply RingHom.ext; intro x; exact φ.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    apply le_antisymm _ Ideal.mul_le_inf
    intro f hf
    have hφf : φ f ∈ shiftedJ1 K n m ⊓ shiftedJ2 K n m k :=
      ⟨hmap_J1 ▸ Ideal.mem_map_of_mem φ.toRingHom hf.1,
       hmap_J2 ▸ Ideal.mem_map_of_mem φ.toRingHom hf.2⟩
    rw [shiftedJ1_inf_shiftedJ2 K hk1 hkn hnlt] at hφf
    have hback := Ideal.mem_map_of_mem φ.symm.toRingHom hφf
    rw [Ideal.map_mul, hmap_symm_J1, hmap_symm_J2] at hback
    simpa using hback

end OMA.P_mo_364189

theorem OMA.solution : type_of% @OMA.S_mo_364189.main := OMA.P_mo_364189.main_proof

