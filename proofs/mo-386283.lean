import OMAStatements.S_mo_386283

/-!
# Disproof of mo-386283: Absolute center and autonilpotent $p$-groups

Credit: @FransDevelopment

We prove that NO finite $p$-group $G$ of autonilpotency class $2$ satisfies
$G' = L(G) = \Phi(G)$ of order $p$ (even without the hypothesis $|G| \ge p^5$).

Proof outline:
1. Since $G' = L(G)$ and inner automorphisms fix $L(G)$, we have $G' \le Z(G)$.
2. Since $|G'| = p$ is prime, $G$ is non-abelian and $G' = \langle c \rangle$ with
   $\operatorname{orderOf}(c) = p$.
3. For every maximal subgroup (coatom) $M$ of $G$, $G' = \Phi(G) \le M$ implies $M \triangleleft G$;
   then $G/M$ is a nontrivial $p$-group with no proper nontrivial subgroups, hence has exponent $p$,
   so $x^p \in M$ for all $x \in G$. Taking the infimum over coatoms yields $x^p \in \Phi(G) = G'$.
4. Case $p = 2$: $G' = \{1, c\}$ with $c^2 = 1$. Picking non-commuting $a, b \in G$, at least one
   of $y \in \{a, b, a b\}$ satisfies $y \notin Z(G)$ and $y^2 = c$. The map
   $\alpha(g) = g$ if $g y = y g$, else $g y$, is an automorphism of $G$ with $[x_0, \alpha] = y \notin G'$
   for any $x_0$ not commuting with $y$, contradicting $L_2(G) = G$.
5. Case $p$ odd: Since $G' \le Z(G)$ has exponent $p$ and $p \mid p(p - 1)/2$, the map
   $\pi(g) = g^p$ is a homomorphism $G \to G'$. Its kernel $K = \{g \mid g^p = 1\}$ has index
   dividing $p$ and cannot lie in $Z(G)$ (else $G/Z(G)$ would be cyclic, forcing $G$ abelian).
   Pick $y \in K \setminus Z(G)$ and define $\lambda(g) \in \{0, \dots, p - 1\}$ by
   $y g = g y c^{\lambda(g)}$. Then $\alpha(g) = g y^{\lambda(g)} c^{\lambda(g)(\lambda(g) - 1)/2}$
   is an automorphism of $G$ with $[x_0, \alpha] = y^{\lambda(x_0)} c^{\mathrm{tri}(\lambda(x_0))} \notin G'$
   for any $x_0$ with $\lambda(x_0) \ne 0$, contradicting $L_2(G) = G$.
-/

namespace MO386283Disproof

open OMA.S_mo_386283
open scoped commutatorElement

private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n

private lemma tri_add (a b : ℕ) : tri (a + b) = tri a + tri b + a * b := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [Nat.add_succ, tri, tri, ih]
    ring

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n - 1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    cases n with
    | zero => simp [tri]
    | succ k =>
      have h1 : 2 * tri (k + 1) = (k + 1) * k := by simpa using ih
      rw [tri, Nat.add_sub_cancel]
      calc
        2 * (tri (k + 1) + (k + 1)) = 2 * tri (k + 1) + 2 * (k + 1) := by ring
        _ = (k + 1) * k + 2 * (k + 1) := by rw [h1]
        _ = (k + 1 + 1) * (k + 1) := by ring

private lemma dvd_tri_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ tri p := by
  rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : 2 ∣ p := ⟨k, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  · refine ⟨k, ?_⟩
    have h2t : 2 * tri (2 * k + 1) = 2 * ((2 * k + 1) * k) := by
      have h := two_mul_tri (2 * k + 1)
      simp only [Nat.add_sub_cancel] at h
      exact h.trans (by ring)
    rw [hk]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2t

private lemma commutator_le_center_of_eq_absCenter {G : Type*} [Group G]
    (h_eq : commutator G = absCenter G) : commutator G ≤ Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hx' : x ∈ absCenter G := h_eq ▸ hx
  have hconj : MulAut.conj g x = x := hx' (MulAut.conj g)
  rw [MulAut.conj_apply] at hconj
  calc
    g * x = (g * x * g⁻¹) * g := by group
    _ = x * g := by rw [hconj]

private lemma aut_comm_mem_commutator {G : Type*} [Group G]
    (hclass : IsAutonilpotentOfClass G 2)
    (h_comm_abs : commutator G = absCenter G)
    (g : G) (α : MulAut G) : g⁻¹ * α g ∈ commutator G := by
  rw [h_comm_abs]
  intro β
  have hg : g ∈ upperAutoCentralSet G 2 := hclass.2.1.symm ▸ Set.mem_univ g
  have h2 : iterAutoComm g [α, β] = 1 := hg [α, β] rfl
  change (g⁻¹ * α g)⁻¹ * β (g⁻¹ * α g) = 1 at h2
  calc
    β (g⁻¹ * α g) = (g⁻¹ * α g) * ((g⁻¹ * α g)⁻¹ * β (g⁻¹ * α g)) := by group
    _ = g⁻¹ * α g := by rw [h2, mul_one]

private lemma pow_prime_mem_frattini {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (h_comm_frat : commutator G = frattini G) :
    ∀ x : G, x ^ p ∈ frattini G := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro x
  rw [frattini, Order.radical]
  simp only [Subgroup.mem_iInf, Set.mem_setOf_eq]
  intro M hM
  have hle : commutator G ≤ M := h_comm_frat ▸ frattini_le_coatom hM
  haveI : M.Normal := Subgroup.Normal.of_commutator_le (G := G) hle
  have hQ : IsPGroup p (G ⧸ M) := hP.to_quotient M
  have hne : M ≠ ⊤ := hM.1
  have hnt : ∃ g : G, g ∉ M := by
    by_contra hall
    push_neg at hall
    exact hne (M.eq_top_iff'.mpr hall)
  obtain ⟨g₀, hg₀⟩ := hnt
  have hq₀ : (g₀ : G ⧸ M) ≠ 1 := by
    rwa [ne_eq, QuotientGroup.eq_one_iff]
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQ) (g₀ : G ⧸ M)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', pow_zero] at hk
    exact hq₀ (orderOf_eq_one_iff.mp hk)
  let z : G ⧸ M := (g₀ : G ⧸ M) ^ (p ^ (k - 1))
  have hz_ne : z ≠ 1 := by
    intro hz1
    have hdvd : orderOf (g₀ : G ⧸ M) ∣ p ^ (k - 1) := orderOf_dvd_of_pow_eq_one hz1
    rw [hk] at hdvd
    have hle_pow : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt_pow : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hz_pow : z ^ p = 1 := by
    change ((g₀ : G ⧸ M) ^ (p ^ (k - 1))) ^ p = 1
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos, ← hk, pow_orderOf_eq_one]
  let K : Subgroup (G ⧸ M) := Subgroup.zpowers z
  let H : Subgroup G := K.comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne ?_ ?_
    · intro m hm
      show QuotientGroup.mk' M m ∈ K
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]
      exact K.one_mem
    · intro hEq
      obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective M z
      have hg₁H : g₁ ∈ H := by
        show QuotientGroup.mk' M g₁ ∈ K
        rw [hg₁]
        exact Subgroup.mem_zpowers z
      rw [← hEq] at hg₁H
      have hz1 : z = 1 := by
        rw [← hg₁, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hg₁H
      exact hz_ne hz1
  have hHtop : H = ⊤ := hM.2 H hMH
  have hxH : x ∈ H := hHtop.symm ▸ Subgroup.mem_top x
  have hxK : (x : G ⧸ M) ∈ Subgroup.zpowers z := by
    simpa [H, K] using hxH
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxK
  have hxp1 : (x : G ⧸ M) ^ p = 1 := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz_pow, one_zpow]
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact hxp1

private lemma exists_commutator_gen {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card (commutator G) = p) :
    ∃ c : G, c ∈ commutator G ∧ c ≠ 1 ∧ orderOf c = p ∧ c ^ p = 1 ∧
      (∀ z ∈ commutator G, ∃ k : ℕ, k < p ∧ c ^ k = z) ∧
      (∃ a b : G, a * b ≠ b * a) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial (commutator G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨⟨c, hc_mem⟩, hc_ne⟩ := exists_ne (1 : commutator G)
  have hc_ne1 : c ≠ 1 := fun h => hc_ne (Subtype.ext h)
  have hc_pow : c ^ p = 1 := by
    have h1 : (⟨c, hc_mem⟩ : commutator G) ^ Nat.card (commutator G) = 1 := pow_card_eq_one'
    rw [hcard] at h1
    exact congrArg Subtype.val h1
  have hc_ord : orderOf c = p := orderOf_eq_prime hc_pow hc_ne1
  have hc_gen : ∀ z ∈ commutator G, ∃ k : ℕ, k < p ∧ c ^ k = z := by
    intro z hz
    have hz_mem : (⟨z, hz⟩ : commutator G) ∈ Submonoid.powers (⟨c, hc_mem⟩ : commutator G) :=
      mem_powers_of_prime_card hcard hc_ne
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp hz_mem
    have hcn : c ^ n = z := congrArg Subtype.val hn
    refine ⟨n % p, Nat.mod_lt n hp.pos, ?_⟩
    have hmod : c ^ (n % p) = c ^ n :=
      pow_eq_pow_iff_modEq.mpr (by rw [hc_ord]; exact Nat.mod_modEq n p)
    exact hmod.trans hcn
  have h_nonab : ∃ a b : G, a * b ≠ b * a := by
    by_contra hall
    push_neg at hall
    have hbot : commutator G ≤ ⊥ := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_def, hall a b]
      group
    exact hc_ne1 (Subgroup.mem_bot.mp (hbot hc_mem))
  exact ⟨c, hc_mem, hc_ne1, hc_ord, hc_pow, hc_gen, h_nonab⟩

private lemma disproof_prime_two {G : Type*} [Group G] [Finite G]
    (h_comm_Z : commutator G ≤ Subgroup.center G)
    (h_pow_comm : ∀ x : G, x ^ 2 ∈ commutator G)
    (h_aut : ∀ (g : G) (α : MulAut G), g⁻¹ * α g ∈ commutator G)
    {c : G} (hc_mem : c ∈ commutator G) (hc_ne1 : c ≠ 1) (hc_pow : c ^ 2 = 1)
    (hc_gen : ∀ z ∈ commutator G, ∃ k : ℕ, k < 2 ∧ c ^ k = z)
    (h_nonab : ∃ a b : G, a * b ≠ b * a) : False := by
  classical
  have hcZ : ∀ g : G, g * c = c * g := Subgroup.mem_center_iff.mp (h_comm_Z hc_mem)
  have hc2 : c * c = 1 := by simpa [sq] using hc_pow
  have h_dich : ∀ z ∈ commutator G, z = 1 ∨ z = c := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := hc_gen z hz
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left; simp
    · right; simp
  have h_comm_dich : ∀ u v : G, u * v = v * u ∨ u * v = v * u * c := by
    intro u v
    have hmem : ⁅v⁻¹, u⁻¹⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top v⁻¹) (Subgroup.mem_top u⁻¹)
    rw [commutatorElement_def, inv_inv, inv_inv] at hmem
    rcases h_dich _ hmem with h1 | hc
    · left
      calc
        u * v = (u * v) * (v⁻¹ * u⁻¹ * v * u) := by rw [h1, mul_one]
        _ = v * u := by group
    · right
      have hvu : v * u = u * v * c := by
        calc
          v * u = (u * v) * (v⁻¹ * u⁻¹ * v * u) := by group
          _ = u * v * c := by rw [hc]
      calc
        u * v = u * v * (c * c) := by rw [hc2, mul_one]
        _ = (u * v * c) * c := by group
        _ = v * u * c := by rw [← hvu]
  obtain ⟨a, b, hab⟩ := h_nonab
  have hab_c : a * b = b * a * c := (h_comm_dich a b).resolve_left hab
  have hba_c : b * a = a * b * c := (h_comm_dich b a).resolve_left (Ne.symm hab)
  have ha_nc : a ∉ Subgroup.center G := by
    intro h
    exact hab ((Subgroup.mem_center_iff.mp h b).symm)
  have hb_nc : b ∉ Subgroup.center G := by
    intro h
    exact hab (Subgroup.mem_center_iff.mp h a)
  have hab_nc : a * b ∉ Subgroup.center G := by
    intro h
    have h1 : b * (a * b) = (a * b) * b := Subgroup.mem_center_iff.mp h b
    have h2 : b * (a * b) = (a * b) * b * c := by
      calc
        b * (a * b) = (b * a) * b := by rw [mul_assoc]
        _ = (a * b * c) * b := by rw [hba_c]
        _ = a * b * (c * b) := by rw [mul_assoc]
        _ = a * b * (b * c) := by rw [← hcZ b]
        _ = (a * b) * b * c := by rw [← mul_assoc]
    have hc1 : c = 1 := by
      have h12 := h1.symm.trans h2
      exact mul_left_cancel (h12.symm.trans (mul_one _).symm)
    exact hc_ne1 hc1
  have hy_exists : ∃ y : G, y ∉ Subgroup.center G ∧ y * y = c := by
    rcases h_dich (a ^ 2) (h_pow_comm a) with ha1 | hac
    · rcases h_dich (b ^ 2) (h_pow_comm b) with hb1 | hbc
      · refine ⟨a * b, hab_nc, ?_⟩
        have haa : a * a = 1 := by simpa [sq] using ha1
        have hbb : b * b = 1 := by simpa [sq] using hb1
        calc
          (a * b) * (a * b) = a * (b * a) * b := by group
          _ = a * (a * b * c) * b := by rw [hba_c]
          _ = (a * a) * b * c * b := by group
          _ = b * c * b := by rw [haa, one_mul]
          _ = b * (b * c) := by rw [mul_assoc, ← hcZ b]
          _ = (b * b) * c := by rw [← mul_assoc]
          _ = c := by rw [hbb, one_mul]
      · exact ⟨b, hb_nc, by simpa [sq] using hbc⟩
    · exact ⟨a, ha_nc, by simpa [sq] using hac⟩
  obtain ⟨y, hy_nc, hyy⟩ := hy_exists
  have hy_dich : ∀ g : G, g * y ≠ y * g → y * g = g * y * c := by
    intro g hg
    exact (h_comm_dich y g).resolve_left (Ne.symm hg)
  have hP_mul : ∀ g h : G, (g * h * y = y * (g * h)) ↔ ((g * y = y * g) ↔ (h * y = y * h)) := by
    intro g h
    by_cases hg : g * y = y * g <;> by_cases hh : h * y = y * h
    · refine iff_of_true ?_ (iff_of_true hg hh)
      calc
        g * h * y = g * (h * y) := by rw [mul_assoc]
        _ = g * (y * h) := by rw [hh]
        _ = (g * y) * h := by rw [← mul_assoc]
        _ = (y * g) * h := by rw [hg]
        _ = y * (g * h) := by rw [mul_assoc]
    · have hhy : y * h = h * y * c := hy_dich h hh
      refine iff_of_false ?_ (fun h' => hh (h'.mp hg))
      intro hgh
      have h1 : y * (g * h) = g * h * y * c := by
        calc
          y * (g * h) = (y * g) * h := by rw [← mul_assoc]
          _ = (g * y) * h := by rw [← hg]
          _ = g * (y * h) := by rw [mul_assoc]
          _ = g * (h * y * c) := by rw [hhy]
          _ = g * h * y * c := by group
      have hc1 : c = 1 := mul_left_cancel ((hgh.trans h1).symm.trans (mul_one _).symm)
      exact hc_ne1 hc1
    · have hgy : y * g = g * y * c := hy_dich g hg
      refine iff_of_false ?_ (fun h' => hg (h'.mpr hh))
      intro hgh
      have h1 : y * (g * h) = g * h * y * c := by
        calc
          y * (g * h) = (y * g) * h := by rw [← mul_assoc]
          _ = (g * y * c) * h := by rw [hgy]
          _ = g * y * (c * h) := by rw [mul_assoc]
          _ = g * y * (h * c) := by rw [← hcZ h]
          _ = g * (y * h) * c := by group
          _ = g * (h * y) * c := by rw [← hh]
          _ = g * h * y * c := by group
      have hc1 : c = 1 := mul_left_cancel ((hgh.trans h1).symm.trans (mul_one _).symm)
      exact hc_ne1 hc1
    · have hgy : y * g = g * y * c := hy_dich g hg
      have hhy : y * h = h * y * c := hy_dich h hh
      refine iff_of_true ?_ (iff_of_false hg hh)
      calc
        g * h * y = g * h * y * (c * c) := by rw [hc2, mul_one]
        _ = g * (h * y * c) * c := by group
        _ = g * (y * h) * c := by rw [← hhy]
        _ = (g * y) * h * c := by group
        _ = (g * y) * (c * h) := by rw [mul_assoc, hcZ h]
        _ = (g * y * c) * h := by group
        _ = (y * g) * h := by rw [← hgy]
        _ = y * (g * h) := by rw [mul_assoc]
  let f : G →* G :=
    { toFun := fun g => if g * y = y * g then g else g * y
      map_one' := by simp
      map_mul' := by
        intro g h
        by_cases hg : g * y = y * g <;> by_cases hh : h * y = y * h
        · have hgh : g * h * y = y * (g * h) := (hP_mul g h).mpr (by simp [hg, hh])
          simp [hg, hh, hgh]
        · have hgh : g * h * y ≠ y * (g * h) := by
            intro h'; exact hh (((hP_mul g h).mp h').mp hg)
          simp only [hg, hh, hgh, ↓reduceIte]
          rw [mul_assoc]
        · have hgh : g * h * y ≠ y * (g * h) := by
            intro h'; exact hg (((hP_mul g h).mp h').mpr hh)
          simp only [hg, hh, hgh, ↓reduceIte]
          calc
            g * h * y = g * (h * y) := by rw [mul_assoc]
            _ = g * (y * h) := by rw [hh]
            _ = g * y * h := by rw [← mul_assoc]
        · have hgh : g * h * y = y * (g * h) := (hP_mul g h).mpr (by simp [hg, hh])
          have hhy : y * h = h * y * c := hy_dich h hh
          simp only [hg, hh, hgh, ↓reduceIte]
          calc
            g * h = g * h * (c * c) := by rw [hc2, mul_one]
            _ = g * h * (y * y) * c := by rw [hyy]; group
            _ = g * h * y * (y * c) := by group
            _ = g * h * y * (c * y) := by rw [hcZ y]
            _ = g * (h * y * c) * y := by group
            _ = g * (y * h) * y := by rw [← hhy]
            _ = g * y * (h * y) := by group }
  have hf_pres : ∀ g : G, (f g * y = y * f g) ↔ (g * y = y * g) := by
    intro g
    by_cases hg : g * y = y * g
    · simp [f, hg]
    · simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hg, ↓reduceIte, iff_false]
      intro h1
      have h2 : g * y = y * g := mul_right_cancel (b := y) (h1.trans (mul_assoc y g y).symm)
      exact hg h2
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h12
    have hker : f (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    have hcomm : (g₁⁻¹ * g₂) * y = y * (g₁⁻¹ * g₂) := by
      rw [← hf_pres, hker, one_mul, mul_one]
    have heq1 : g₁⁻¹ * g₂ = 1 := by
      simpa [f, hcomm] using hker
    calc
      g₁ = g₁ * (g₁⁻¹ * g₂) := by rw [heq1, mul_one]
      _ = g₂ := by group
  let α : MulAut G := MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hx₀_ex : ∃ x₀ : G, x₀ * y ≠ y * x₀ := by
    by_contra hall
    push_neg at hall
    exact hy_nc (Subgroup.mem_center_iff.mpr hall)
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hmem : x₀⁻¹ * α x₀ ∈ commutator G := h_aut x₀ α
  have hval : x₀⁻¹ * α x₀ = y := by
    change x₀⁻¹ * f x₀ = y
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hx₀, ↓reduceIte]
    group
  rw [hval] at hmem
  exact hy_nc (h_comm_Z hmem)

private lemma disproof_odd_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hcard : Nat.card (commutator G) = p)
    (h_comm_Z : commutator G ≤ Subgroup.center G)
    (h_pow_comm : ∀ x : G, x ^ p ∈ commutator G)
    (h_aut : ∀ (g : G) (α : MulAut G), g⁻¹ * α g ∈ commutator G)
    {c : G} (hc_mem : c ∈ commutator G) (hc_ord : orderOf c = p) (hc_pow : c ^ p = 1)
    (hc_gen : ∀ z ∈ commutator G, ∃ k : ℕ, k < p ∧ c ^ k = z)
    (h_nonab : ∃ a b : G, a * b ≠ b * a) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcZ : ∀ g : G, g * c = c * g := Subgroup.mem_center_iff.mp (h_comm_Z hc_mem)
  have h_comm_pow_p : ∀ d ∈ commutator G, d ^ p = 1 := by
    intro d hd
    have h1 : (⟨d, hd⟩ : commutator G) ^ Nat.card (commutator G) = 1 := pow_card_eq_one'
    rw [hcard] at h1
    exact congrArg Subtype.val h1
  have h_mul_pow : ∀ u v : G, (u * v) ^ p = u ^ p * v ^ p := by
    intro u v
    let d : G := v⁻¹ * u⁻¹ * v * u
    have hd_mem : d ∈ commutator G := by
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top v⁻¹) (Subgroup.mem_top u⁻¹)
      rwa [commutatorElement_def, inv_inv, inv_inv] at h
    have hvu : v * u = u * v * d := by
      change v * u = u * v * (v⁻¹ * u⁻¹ * v * u)
      group
    have hvk : ∀ k : ℕ, v ^ k * u = u * v ^ k * d ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          v ^ (k + 1) * u = v ^ k * (v * u) := by rw [pow_succ, mul_assoc]
          _ = v ^ k * (u * v * d) := by rw [hvu]
          _ = (v ^ k * u) * v * d := by group
          _ = (u * v ^ k * d ^ k) * v * d := by rw [ih]
          _ = u * v ^ k * (d ^ k * v) * d := by group
          _ = u * v ^ k * (v * d ^ k) * d := by
            have hdkZ : v * d ^ k = d ^ k * v :=
              Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hd_mem) k) v
            rw [← hdkZ]
          _ = u * v ^ (k + 1) * d ^ (k + 1) := by rw [pow_succ, pow_succ]; group
    have huvk : ∀ k : ℕ, (u * v) ^ k = u ^ k * v ^ k * d ^ tri k := by
      intro k
      induction k with
      | zero => simp [tri]
      | succ k ih =>
        have hdtriZ : ∀ g : G, g * d ^ tri k = d ^ tri k * g :=
          Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hd_mem) (tri k))
        have hdkZ : ∀ g : G, g * d ^ k = d ^ k * g :=
          Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hd_mem) k)
        calc
          (u * v) ^ (k + 1) = (u * v) ^ k * (u * v) := by rw [pow_succ]
          _ = (u ^ k * v ^ k * d ^ tri k) * (u * v) := by rw [ih]
          _ = u ^ k * v ^ k * (d ^ tri k * (u * v)) := by rw [mul_assoc]
          _ = u ^ k * v ^ k * ((u * v) * d ^ tri k) := by rw [← hdtriZ (u * v)]
          _ = u ^ k * (v ^ k * u) * v * d ^ tri k := by group
          _ = u ^ k * (u * v ^ k * d ^ k) * v * d ^ tri k := by rw [hvk k]
          _ = u ^ k * u * v ^ k * (d ^ k * v) * d ^ tri k := by group
          _ = u ^ k * u * v ^ k * (v * d ^ k) * d ^ tri k := by rw [← hdkZ v]
          _ = u ^ (k + 1) * v ^ (k + 1) * (d ^ k * d ^ tri k) := by rw [pow_succ, pow_succ]; group
          _ = u ^ (k + 1) * v ^ (k + 1) * d ^ (tri k + k) := by rw [← pow_add, add_comm k (tri k)]
          _ = u ^ (k + 1) * v ^ (k + 1) * d ^ tri (k + 1) := by rw [tri]
    obtain ⟨m, hm⟩ := dvd_tri_of_odd_prime hp hp2
    have hdtrip : d ^ tri p = 1 := by
      rw [hm, pow_mul, h_comm_pow_p d hd_mem, one_pow]
    rw [huvk p, hdtrip, mul_one]
  let π : G →* commutator G :=
    { toFun := fun g => ⟨g ^ p, h_pow_comm g⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun u v => Subtype.ext (h_mul_pow u v) }
  have h_ker_idx_dvd : π.ker.index ∣ p := by
    rw [Subgroup.index_ker]
    refine ⟨π.range.index, ?_⟩
    exact hcard.symm.trans (Subgroup.card_mul_index π.range).symm
  have hy_ex : ∃ y : G, y ^ p = 1 ∧ y ∉ Subgroup.center G := by
    by_contra hall
    push_neg at hall
    have hKZ : π.ker ≤ Subgroup.center G := by
      intro g hg
      apply hall g
      have h1 : π g = 1 := hg
      exact congrArg Subtype.val h1
    have hZ_dvd : Nat.card (G ⧸ Subgroup.center G) ∣ p := by
      rw [← Subgroup.index_eq_card]
      exact (Subgroup.index_dvd_of_le hKZ).trans h_ker_idx_dvd
    haveI : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_card_dvd_prime hZ_dvd
    obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ Subgroup.center G)
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    have h_decomp : ∀ u : G, ∃ (n : ℤ) (z : G), z ∈ Subgroup.center G ∧ u = g₀ ^ n * z := by
      intro u
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq (u : G ⧸ Subgroup.center G))
      have h1 : ((g₀ ^ n : G) : G ⧸ Subgroup.center G) = (u : G ⧸ Subgroup.center G) := by
        rw [← hn, ← hg₀, QuotientGroup.mk'_apply, QuotientGroup.mk_zpow]
      have hz_mem : (g₀ ^ n)⁻¹ * u ∈ Subgroup.center G := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_mul_cancel]
      exact ⟨n, (g₀ ^ n)⁻¹ * u, hz_mem, by group⟩
    obtain ⟨a, b, hab⟩ := h_nonab
    obtain ⟨m, z₁, hz₁, rfl⟩ := h_decomp a
    obtain ⟨n, z₂, hz₂, rfl⟩ := h_decomp b
    have hcomm : (g₀ ^ m * z₁) * (g₀ ^ n * z₂) = (g₀ ^ n * z₂) * (g₀ ^ m * z₁) := by
      have hz₁c : ∀ x, x * z₁ = z₁ * x := Subgroup.mem_center_iff.mp hz₁
      have hz₂c : ∀ x, x * z₂ = z₂ * x := Subgroup.mem_center_iff.mp hz₂
      calc
        g₀ ^ m * z₁ * (g₀ ^ n * z₂) = g₀ ^ m * (z₁ * g₀ ^ n) * z₂ := by group
        _ = g₀ ^ m * (g₀ ^ n * z₁) * z₂ := by rw [← hz₁c (g₀ ^ n)]
        _ = (g₀ ^ m * g₀ ^ n) * (z₁ * z₂) := by group
        _ = (g₀ ^ n * g₀ ^ m) * (z₂ * z₁) := by
          rw [← zpow_add, add_comm, zpow_add, hz₂c z₁]
        _ = g₀ ^ n * (g₀ ^ m * z₂) * z₁ := by group
        _ = g₀ ^ n * (z₂ * g₀ ^ m) * z₁ := by rw [hz₂c (g₀ ^ m)]
        _ = g₀ ^ n * z₂ * (g₀ ^ m * z₁) := by group
    exact hab hcomm
  obtain ⟨y, hy_pow, hy_nc⟩ := hy_ex
  have h_comm_y : ∀ g : G, y⁻¹ * g⁻¹ * y * g ∈ commutator G := by
    intro g
    have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top g⁻¹)
    rwa [commutatorElement_def, inv_inv, inv_inv] at h
  let lam : G → ℕ := fun g => Classical.choose (hc_gen (y⁻¹ * g⁻¹ * y * g) (h_comm_y g))
  have hlam_lt : ∀ g : G, lam g < p := fun g =>
    (Classical.choose_spec (hc_gen (y⁻¹ * g⁻¹ * y * g) (h_comm_y g))).1
  have hlam_eq : ∀ g : G, y * g = g * y * c ^ lam g := by
    intro g
    have hspec : c ^ lam g = y⁻¹ * g⁻¹ * y * g :=
      (Classical.choose_spec (hc_gen (y⁻¹ * g⁻¹ * y * g) (h_comm_y g))).2
    calc
      y * g = (g * y) * (y⁻¹ * g⁻¹ * y * g) := by group
      _ = g * y * c ^ lam g := by rw [← hspec]
  have hc_pow_inj_mod : ∀ a b : ℕ, c ^ a = c ^ b → a % p = b % p := by
    intro a b hab
    have hmod := pow_eq_pow_iff_modEq.mp hab
    rw [hc_ord] at hmod
    exact hmod
  have hlam_mul : ∀ g h : G, lam (g * h) = (lam g + lam h) % p := by
    intro g h
    have h1 : y * (g * h) = (g * h) * y * c ^ lam (g * h) := hlam_eq (g * h)
    have h2 : y * (g * h) = (g * h) * y * c ^ (lam g + lam h) := by
      have hcgZ : h * c ^ lam g = c ^ lam g * h :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hc_mem) (lam g)) h
      calc
        y * (g * h) = (y * g) * h := by rw [← mul_assoc]
        _ = (g * y * c ^ lam g) * h := by rw [hlam_eq g]
        _ = g * y * (c ^ lam g * h) := by rw [mul_assoc]
        _ = g * y * (h * c ^ lam g) := by rw [← hcgZ]
        _ = g * (y * h) * c ^ lam g := by group
        _ = g * (h * y * c ^ lam h) * c ^ lam g := by rw [hlam_eq h]
        _ = (g * h) * y * (c ^ lam h * c ^ lam g) := by group
        _ = (g * h) * y * c ^ (lam g + lam h) := by rw [← pow_add, add_comm (lam h) (lam g)]
    have hce : c ^ lam (g * h) = c ^ (lam g + lam h) := mul_left_cancel (h1.symm.trans h2)
    have hmod := hc_pow_inj_mod _ _ hce
    rwa [Nat.mod_eq_of_lt (hlam_lt (g * h))] at hmod
  have hlam_one : lam 1 = 0 := by
    have h1 : y * 1 = 1 * y * c ^ lam 1 := hlam_eq 1
    have hce : c ^ lam 1 = c ^ 0 := by
      rw [pow_zero]
      exact mul_left_cancel (a := y) (by simpa [mul_one, one_mul] using h1.symm)
    have hmod := hc_pow_inj_mod _ _ hce
    simpa [Nat.mod_eq_of_lt (hlam_lt 1)] using hmod
  have hlam_y : lam y = 0 := by
    have h1 : y * y = y * y * c ^ lam y := hlam_eq y
    have hce : c ^ lam y = c ^ 0 := by
      rw [pow_zero]
      exact mul_left_cancel (a := y * y) (by simpa [mul_one] using h1.symm)
    have hmod := hc_pow_inj_mod _ _ hce
    simpa [Nat.mod_eq_of_lt (hlam_lt y)] using hmod
  have hlam_c : lam c = 0 := by
    have h1 : y * c = c * y * c ^ lam c := hlam_eq c
    rw [hcZ y] at h1
    have hce : c ^ lam c = c ^ 0 := by
      rw [pow_zero]
      exact mul_left_cancel (a := c * y) (by simpa [mul_one] using h1.symm)
    have hmod := hc_pow_inj_mod _ _ hce
    simpa [Nat.mod_eq_of_lt (hlam_lt c)] using hmod
  have hlam_pow_zero : ∀ u : G, lam u = 0 → ∀ k : ℕ, lam (u ^ k) = 0 := by
    intro u hu k
    induction k with
    | zero => simpa using hlam_one
    | succ k ih => rw [pow_succ, hlam_mul, ih, hu]; simp
  have h_yk_mul : ∀ (k : ℕ) (h : G), y ^ k * h = h * y ^ k * c ^ (k * lam h) := by
    intro k h
    induction k with
    | zero => simp
    | succ k ih =>
      have hckZ : y * c ^ (k * lam h) = c ^ (k * lam h) * y :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hc_mem) _) y
      calc
        y ^ (k + 1) * h = y ^ k * (y * h) := by rw [pow_succ, mul_assoc]
        _ = y ^ k * (h * y * c ^ lam h) := by rw [hlam_eq h]
        _ = (y ^ k * h) * y * c ^ lam h := by group
        _ = (h * y ^ k * c ^ (k * lam h)) * y * c ^ lam h := by rw [ih]
        _ = h * y ^ k * (c ^ (k * lam h) * y) * c ^ lam h := by group
        _ = h * y ^ k * (y * c ^ (k * lam h)) * c ^ lam h := by rw [← hckZ]
        _ = h * (y ^ k * y) * (c ^ (k * lam h) * c ^ lam h) := by group
        _ = h * y ^ (k + 1) * c ^ ((k + 1) * lam h) := by
          rw [← pow_succ, ← pow_add, add_mul, one_mul]
  have hy_pow_mod : ∀ m : ℕ, y ^ (m % p) = y ^ m := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m p]
    rw [pow_add, pow_mul, hy_pow, one_pow, mul_one]
  have hc_tri_add_p : ∀ m : ℕ, c ^ tri (m + p) = c ^ tri m := by
    intro m
    obtain ⟨t, ht⟩ := dvd_tri_of_odd_prime hp hp2
    rw [tri_add, pow_add, pow_add, ht, pow_mul, hc_pow, one_pow, mul_one, mul_comm m p,
      pow_mul, hc_pow, one_pow, mul_one]
  have hc_tri_mod : ∀ m : ℕ, c ^ tri (m % p) = c ^ tri m := by
    intro m
    have hstep : ∀ q r : ℕ, c ^ tri (r + p * q) = c ^ tri r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        calc
          c ^ tri (r + p * (q + 1)) = c ^ tri ((r + p * q) + p) :=
            congrArg (fun n => c ^ tri n) (by ring)
          _ = c ^ tri (r + p * q) := hc_tri_add_p (r + p * q)
          _ = c ^ tri r := ih r
    conv_rhs => rw [← Nat.mod_add_div m p]
    exact (hstep (m / p) (m % p)).symm
  let f : G →* G :=
    { toFun := fun g => g * y ^ lam g * c ^ tri (lam g)
      map_one' := by simp [hlam_one, tri]
      map_mul' := by
        intro g h
        have hcZ_pow : ∀ (n : ℕ) (x : G), x * c ^ n = c ^ n * x := fun n =>
          Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) (h_comm_Z hc_mem) n)
        show g * h * y ^ lam (g * h) * c ^ tri (lam (g * h)) =
          (g * y ^ lam g * c ^ tri (lam g)) * (h * y ^ lam h * c ^ tri (lam h))
        rw [hlam_mul g h, hy_pow_mod, hc_tri_mod, tri_add]
        calc
          g * h * y ^ (lam g + lam h) * c ^ (tri (lam g) + tri (lam h) + lam g * lam h)
              = g * (h * y ^ lam g * c ^ (lam g * lam h)) * y ^ lam h *
                  c ^ tri (lam g) * c ^ tri (lam h) := by
                rw [pow_add, pow_add, pow_add]
                calc
                  g * h * (y ^ lam g * y ^ lam h) *
                      (c ^ tri (lam g) * c ^ tri (lam h) * c ^ (lam g * lam h))
                      = g * h * (y ^ lam g * y ^ lam h) *
                          (c ^ (lam g * lam h) * (c ^ tri (lam g) * c ^ tri (lam h))) := by
                        rw [hcZ_pow (lam g * lam h) (c ^ tri (lam g) * c ^ tri (lam h))]
                  _ = g * h * y ^ lam g * (y ^ lam h * c ^ (lam g * lam h)) *
                        c ^ tri (lam g) * c ^ tri (lam h) := by group
                  _ = g * h * y ^ lam g * (c ^ (lam g * lam h) * y ^ lam h) *
                        c ^ tri (lam g) * c ^ tri (lam h) := by
                        rw [hcZ_pow (lam g * lam h) (y ^ lam h)]
                  _ = g * (h * y ^ lam g * c ^ (lam g * lam h)) * y ^ lam h *
                        c ^ tri (lam g) * c ^ tri (lam h) := by group
          _ = g * (y ^ lam g * h) * y ^ lam h * c ^ tri (lam g) * c ^ tri (lam h) := by
                rw [← h_yk_mul (lam g) h]
          _ = g * y ^ lam g * (h * y ^ lam h * c ^ tri (lam g)) * c ^ tri (lam h) := by group
          _ = g * y ^ lam g * (c ^ tri (lam g) * (h * y ^ lam h)) * c ^ tri (lam h) := by
                rw [hcZ_pow (tri (lam g)) (h * y ^ lam h)]
          _ = (g * y ^ lam g * c ^ tri (lam g)) * (h * y ^ lam h * c ^ tri (lam h)) := by group }
  have hf_lam : ∀ g : G, lam (f g) = lam g := by
    intro g
    change lam (g * y ^ lam g * c ^ tri (lam g)) = lam g
    rw [hlam_mul, hlam_mul, hlam_pow_zero y hlam_y, hlam_pow_zero c hlam_c]
    simp [Nat.mod_eq_of_lt (hlam_lt g)]
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h12
    have hker : f (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    have hlam0 : lam (g₁⁻¹ * g₂) = 0 := by
      rw [← hf_lam, hker, hlam_one]
    have heq1 : g₁⁻¹ * g₂ = 1 := by
      simpa [f, hlam0, tri] using hker
    calc
      g₁ = g₁ * (g₁⁻¹ * g₂) := by rw [heq1, mul_one]
      _ = g₂ := by group
  let α : MulAut G := MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hx₀_ex : ∃ x₀ : G, x₀ * y ≠ y * x₀ := by
    by_contra hall
    push_neg at hall
    exact hy_nc (Subgroup.mem_center_iff.mpr hall)
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hlam_x₀_ne : lam x₀ ≠ 0 := by
    intro h0
    have h1 := hlam_eq x₀
    rw [h0, pow_zero, mul_one] at h1
    exact hx₀ h1.symm
  have hmem : x₀⁻¹ * α x₀ ∈ commutator G := h_aut x₀ α
  have hval : x₀⁻¹ * α x₀ = y ^ lam x₀ * c ^ tri (lam x₀) := by
    change x₀⁻¹ * (x₀ * y ^ lam x₀ * c ^ tri (lam x₀)) = y ^ lam x₀ * c ^ tri (lam x₀)
    group
  rw [hval] at hmem
  have hy_pow_mem : y ^ lam x₀ ∈ commutator G := by
    have hctri : c ^ tri (lam x₀) ∈ commutator G := Subgroup.pow_mem (commutator G) hc_mem _
    exact (Subgroup.mul_mem_cancel_right (commutator G) hctri).mp hmem
  have hcop : Nat.Coprime (lam x₀) p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hpos : 0 < lam x₀ := Nat.pos_of_ne_zero hlam_x₀_ne
    have hle : p ≤ lam x₀ := Nat.le_of_dvd hpos hdvd
    exact Nat.not_lt_of_ge hle (hlam_lt x₀)
  have hbez : (1 : ℤ) = (lam x₀ : ℤ) * Nat.gcdA (lam x₀) p + (p : ℤ) * Nat.gcdB (lam x₀) p := by
    have h := Nat.gcd_eq_gcd_ab (lam x₀) p
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hy_mem : y ∈ commutator G := by
    have hy_eq : y = (y ^ lam x₀) ^ Nat.gcdA (lam x₀) p := by
      calc
        y = y ^ (1 : ℤ) := (zpow_one y).symm
        _ = y ^ ((lam x₀ : ℤ) * Nat.gcdA (lam x₀) p + (p : ℤ) * Nat.gcdB (lam x₀) p) := by rw [← hbez]
        _ = y ^ ((lam x₀ : ℤ) * Nat.gcdA (lam x₀) p) * y ^ ((p : ℤ) * Nat.gcdB (lam x₀) p) := by
              rw [zpow_add]
        _ = (y ^ (lam x₀ : ℤ)) ^ Nat.gcdA (lam x₀) p * (y ^ (p : ℤ)) ^ Nat.gcdB (lam x₀) p := by
              rw [zpow_mul, zpow_mul]
        _ = (y ^ lam x₀) ^ Nat.gcdA (lam x₀) p * (y ^ p) ^ Nat.gcdB (lam x₀) p := by
              rw [zpow_natCast, zpow_natCast]
        _ = (y ^ lam x₀) ^ Nat.gcdA (lam x₀) p := by rw [hy_pow, one_zpow, mul_one]
    rw [hy_eq]
    exact Subgroup.zpow_mem (commutator G) hy_pow_mem _
  exact hy_nc (h_comm_Z hy_mem)

end MO386283Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386283.main) := by
  rintro ⟨p, hp, G, hGrp, hFin, hP, _, hclass, h_comm_abs, h_abs_frat, hcard⟩
  letI : Group G := hGrp
  letI : Finite G := hFin
  have h_comm_frat : commutator G = frattini G := h_comm_abs.trans h_abs_frat
  have h_comm_Z : commutator G ≤ Subgroup.center G :=
    MO386283Disproof.commutator_le_center_of_eq_absCenter h_comm_abs
  have h_pow_comm : ∀ x : G, x ^ p ∈ commutator G := by
    intro x
    rw [h_comm_frat]
    exact MO386283Disproof.pow_prime_mem_frattini hp hP h_comm_frat x
  have h_aut : ∀ (g : G) (α : MulAut G), g⁻¹ * α g ∈ commutator G :=
    MO386283Disproof.aut_comm_mem_commutator hclass h_comm_abs
  obtain ⟨c, hc_mem, hc_ne1, hc_ord, hc_pow, hc_gen, h_nonab⟩ :=
    MO386283Disproof.exists_commutator_gen hp hcard
  by_cases hp2 : p = 2
  · subst hp2
    exact MO386283Disproof.disproof_prime_two h_comm_Z h_pow_comm h_aut
      hc_mem hc_ne1 hc_pow hc_gen h_nonab
  · exact MO386283Disproof.disproof_odd_prime hp hp2 hcard h_comm_Z h_pow_comm h_aut
      hc_mem hc_ord hc_pow hc_gen h_nonab
