import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Legendre's Three-Square Theorem

Every natural number not of the form `4^a * (8*b + 7)` is a sum of three squares.
Proof outline:
1. Reduce by strong induction to squarefree `n >= 2` with `n % 8 != 7`.
2. Using Dirichlet's theorem on primes in arithmetic progressions, CRT, and
   quadratic reciprocity (Jacobi symbols), choose a squarefree integer `a > 1`
   coprime to `n` such that `a` is a sum of two squares, `n | a + 1`, and `n`
   is a square modulo `a`.
3. By a 3D finite pigeonhole argument and Legendre's transformation, obtain a
   nonzero integer solution to `a * X^2 + Y^2 = n * Z^2` (`Z != 0`).
4. Substituting `a = U^2 + V^2` yields a rational sum-of-three-squares
   representation of `n`, which descends to an integer representation by the
   Davenport-Cassels lemma.
-/

namespace Erdos1107Legendre3Sq

private lemma nearest_int_sq_bound (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ∃ x : ℤ, 4 * (a - (d : ℤ) * x) ^ 2 ≤ (d : ℤ) ^ 2 := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  set q : ℤ := a / (d : ℤ)
  set r : ℤ := a % (d : ℤ)
  have hqr : (d : ℤ) * q + r = a := Int.mul_ediv_add_emod a (d : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hdZ)
  have hrd : r < (d : ℤ) := Int.emod_lt_of_pos a hdZ
  by_cases h2r : 2 * r ≤ (d : ℤ)
  · refine ⟨q, ?_⟩
    have hdiff : a - (d : ℤ) * q = r := by linarith
    rw [hdiff]
    nlinarith
  · refine ⟨q + 1, ?_⟩
    have hdiff : a - (d : ℤ) * (q + 1) = r - (d : ℤ) := by linarith
    rw [hdiff]
    nlinarith

private lemma davenport_cassels (n : ℕ) :
    ∀ d : ℕ, 0 < d → (∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) * (d : ℤ) ^ 2) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd ⟨a, b, c, habc⟩
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨a.natAbs, b.natAbs, c.natAbs, ?_⟩
      zify
      simpa [Int.natAbs_sq] using habc
    · obtain ⟨x, hx⟩ := nearest_int_sq_bound a hd
      obtain ⟨y, hy⟩ := nearest_int_sq_bound b hd
      obtain ⟨z, hz⟩ := nearest_int_sq_bound c hd
      set r : ℤ := a - (d : ℤ) * x
      set s : ℤ := b - (d : ℤ) * y
      set t : ℤ := c - (d : ℤ) * z
      set u : ℤ := r ^ 2 + s ^ 2 + t ^ 2
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hu_nonneg : 0 ≤ u := by positivity
      have hu_lt : u < (d : ℤ) ^ 2 := by nlinarith
      by_cases hu0 : u = 0
      · have hr0 : r = 0 := by nlinarith
        have hs0 : s = 0 := by nlinarith
        have ht0 : t = 0 := by nlinarith
        have ha : a = (d : ℤ) * x := by linarith
        have hb : b = (d : ℤ) * y := by linarith
        have hc : c = (d : ℤ) * z := by linarith
        have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
          have hmul : (d : ℤ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) = (d : ℤ) ^ 2 * (n : ℤ) := by
            rw [ha, hb, hc] at habc
            linarith
          have hd2pos : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
          nlinarith
        refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
        zify
        simpa [Int.natAbs_sq] using hxyz
      · have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
        set k : ℤ := x ^ 2 + y ^ 2 + z ^ 2 - (n : ℤ)
        have ha : a = (d : ℤ) * x + r := by linarith
        have hb : b = (d : ℤ) * y + s := by linarith
        have hc : c = (d : ℤ) * z + t := by linarith
        have hsum : u + 2 * (d : ℤ) * (x * r + y * s + z * t) + (d : ℤ) ^ 2 * k = 0 := by
          dsimp only [u, k]
          rw [ha, hb, hc] at habc
          linarith
        have hdvd : (d : ℤ) ∣ u := by
          refine ⟨-(2 * (x * r + y * s + z * t) + (d : ℤ) * k), ?_⟩
          linarith
        obtain ⟨d'z, hd'z⟩ := hdvd
        have hd'z_pos : 0 < d'z := by nlinarith
        have hd'z_lt : d'z < (d : ℤ) := by nlinarith
        set d' : ℕ := d'z.toNat
        have hd'_cast : (d' : ℤ) = d'z := Int.toNat_of_nonneg (le_of_lt hd'z_pos)
        have hd'_pos : 0 < d' := by omega
        have hd'_lt : d' < d := by omega
        have hrel : d'z + 2 * (x * r + y * s + z * t) + (d : ℤ) * k = 0 := by
          have hmul : (d : ℤ) * (d'z + 2 * (x * r + y * s + z * t) + (d : ℤ) * k) = 0 := by
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdZ)
        apply ih d' hd'_lt hd'_pos
        refine ⟨d'z * x + k * r, d'z * y + k * s, d'z * z + k * t, ?_⟩
        rw [hd'_cast]
        have hu_eq : r ^ 2 + s ^ 2 + t ^ 2 = (d : ℤ) * d'z := hd'z
        have hk_eq : x ^ 2 + y ^ 2 + z ^ 2 - (n : ℤ) = k := rfl
        linear_combination
          d'z * k * hrel + k ^ 2 * hu_eq + d'z ^ 2 * hk_eq

private lemma sqrt_sq_lt_of_squarefree {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m) :
    Nat.sqrt m ^ 2 < m := by
  have hle : Nat.sqrt m ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hdvd : Nat.sqrt m * Nat.sqrt m ∣ m := by
    rw [← sq, heq]
  have hunit : IsUnit (Nat.sqrt m) := hm (Nat.sqrt m) hdvd
  have h1 : Nat.sqrt m = 1 := Nat.isUnit_iff.mp hunit
  rw [h1] at heq
  omega

private lemma sq_le_sq_of_bounds {x M : ℤ} (h1 : -M ≤ x) (h2 : x ≤ M) :
    x ^ 2 ≤ M ^ 2 := by
  nlinarith

private lemma pigeonhole_ternary {a n : ℕ} (ha1 : 1 < a) (hn1 : 1 < n)
    (ha_sf : Squarefree a) (hn_sf : Squarefree n) (hcop : a.Coprime n)
    (hα : (n : ℤ) ∣ (a : ℤ) + 1) (hβ : ∃ β : ℤ, (a : ℤ) ∣ β ^ 2 - (n : ℤ)) :
    ∃ X Y Z : ℤ, Z ≠ 0 ∧ (a : ℤ) * X ^ 2 + Y ^ 2 = (n : ℤ) * Z ^ 2 := by
  obtain ⟨β, hβ⟩ := hβ
  have han_sf : Squarefree (a * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha_sf, hn_sf⟩
  have han1 : 1 < a * n := by nlinarith
  set Xm : ℕ := Nat.sqrt n
  set Ym : ℕ := Nat.sqrt (a * n)
  set Zm : ℕ := Nat.sqrt a
  have hXsq : Xm ^ 2 < n := sqrt_sq_lt_of_squarefree hn_sf hn1
  have hYsq : Ym ^ 2 < a * n := sqrt_sq_lt_of_squarefree han_sf han1
  have hZsq : Zm ^ 2 < a := sqrt_sq_lt_of_squarefree ha_sf ha1
  have hXlt : n < (Xm + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hYlt : a * n < (Ym + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (a * n)
  have hZlt : a < (Zm + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt a
  have hprod_lt : a * n < (Xm + 1) * ((Ym + 1) * (Zm + 1)) := by
    have hsq : (a * n) ^ 2 < ((Xm + 1) * ((Ym + 1) * (Zm + 1))) ^ 2 := by
      have h1 : n * (a * n) < (Xm + 1) ^ 2 * (Ym + 1) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_lt hXlt hYlt
      have h2 : (n * (a * n)) * a < ((Xm + 1) ^ 2 * (Ym + 1) ^ 2) * (Zm + 1) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_lt h1 hZlt
      calc (a * n) ^ 2 = (n * (a * n)) * a := by ring
        _ < ((Xm + 1) ^ 2 * (Ym + 1) ^ 2) * (Zm + 1) ^ 2 := h2
        _ = ((Xm + 1) * ((Ym + 1) * (Zm + 1))) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have : NeZero n := ⟨by omega⟩
  have : NeZero a := ⟨by omega⟩
  let S : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (Xm + 1) ×ˢ (Finset.range (Ym + 1) ×ˢ Finset.range (Zm + 1))
  let T : Finset (ZMod n × ZMod a) := Finset.univ
  let f : ℕ × ℕ × ℕ → ZMod n × ZMod a := fun p =>
    ((((a : ℤ) * (p.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ZMod n),
     (((p.2.1 : ℤ) - β * (p.2.2 : ℤ) : ℤ) : ZMod a))
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_prod, ZMod.card]
    linarith
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
  set x : ℤ := (p₁.1 : ℤ) - (p₂.1 : ℤ)
  set y : ℤ := (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)
  set z : ℤ := (p₁.2.2 : ℤ) - (p₂.2.2 : ℤ)
  have hxyz_ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨hx0, hy0, hz0⟩ := hall
    apply hne
    ext <;> omega
  simp only [S, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
  have hx_le : x ^ 2 ≤ (Xm : ℤ) ^ 2 := sq_le_sq_of_bounds (by omega) (by omega)
  have hy_le : y ^ 2 ≤ (Ym : ℤ) ^ 2 := sq_le_sq_of_bounds (by omega) (by omega)
  have hz_le : z ^ 2 ≤ (Zm : ℤ) ^ 2 := sq_le_sq_of_bounds (by omega) (by omega)
  have hx_lt : x ^ 2 < (n : ℤ) := lt_of_le_of_lt hx_le (by exact_mod_cast hXsq)
  have hy_lt : y ^ 2 < (a : ℤ) * (n : ℤ) := lt_of_le_of_lt hy_le (by exact_mod_cast hYsq)
  have hz_lt : z ^ 2 < (a : ℤ) := lt_of_le_of_lt hz_le (by exact_mod_cast hZsq)
  have hfeq1 : (((a : ℤ) * x - y : ℤ) : ZMod n) = 0 := by
    have h1 : (((a : ℤ) * (p₁.1 : ℤ) - (p₁.2.1 : ℤ) : ℤ) : ZMod n) =
        (((a : ℤ) * (p₂.1 : ℤ) - (p₂.2.1 : ℤ) : ℤ) : ZMod n) := congrArg Prod.fst hfeq
    have hsub : (((a : ℤ) * (p₁.1 : ℤ) - (p₁.2.1 : ℤ) : ℤ) : ZMod n) -
        (((a : ℤ) * (p₂.1 : ℤ) - (p₂.2.1 : ℤ) : ℤ) : ZMod n) = 0 := sub_eq_zero.mpr h1
    have hcast : ((a : ℤ) * x - y : ℤ) =
        ((a : ℤ) * (p₁.1 : ℤ) - (p₁.2.1 : ℤ)) - ((a : ℤ) * (p₂.1 : ℤ) - (p₂.2.1 : ℤ)) := by
      show ((a : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) - ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) : ℤ) = _
      ring
    rw [hcast, Int.cast_sub]
    exact hsub
  have hfeq2 : (((y - β * z : ℤ)) : ZMod a) = 0 := by
    have h2 : (((p₁.2.1 : ℤ) - β * (p₁.2.2 : ℤ) : ℤ) : ZMod a) =
        (((p₂.2.1 : ℤ) - β * (p₂.2.2 : ℤ) : ℤ) : ZMod a) := congrArg Prod.snd hfeq
    have hsub : (((p₁.2.1 : ℤ) - β * (p₁.2.2 : ℤ) : ℤ) : ZMod a) -
        (((p₂.2.1 : ℤ) - β * (p₂.2.2 : ℤ) : ℤ) : ZMod a) = 0 := sub_eq_zero.mpr h2
    have hcast : (y - β * z : ℤ) =
        ((p₁.2.1 : ℤ) - β * (p₁.2.2 : ℤ)) - ((p₂.2.1 : ℤ) - β * (p₂.2.2 : ℤ)) := by
      show (((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) - β * ((p₁.2.2 : ℤ) - (p₂.2.2 : ℤ)) : ℤ) = _
      ring
    rw [hcast, Int.cast_sub]
    exact hsub
  have hdvd_n1 : (n : ℤ) ∣ (a : ℤ) * x - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hfeq1
  have hdvd_a1 : (a : ℤ) ∣ y - β * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mp hfeq2
  set Q : ℤ := (a : ℤ) * x ^ 2 + y ^ 2 - (n : ℤ) * z ^ 2
  have hdvd_nQ : (n : ℤ) ∣ Q := by
    have hmul : (n : ℤ) ∣ (a : ℤ) * Q := by
      have hid : (a : ℤ) * Q =
          ((a : ℤ) * x - y) * ((a : ℤ) * x + y) + ((a : ℤ) + 1) * y ^ 2 -
            (n : ℤ) * ((a : ℤ) * z ^ 2) := by
        dsimp only [Q]; ring
      rw [hid]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hdvd_n1 _) (dvd_mul_of_dvd_left hα _))
        (dvd_mul_right _ _)
    have hcopZ : IsCoprime (n : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    exact hcopZ.dvd_of_dvd_mul_left hmul
  have hdvd_aQ : (a : ℤ) ∣ Q := by
    have hid : Q =
        (a : ℤ) * x ^ 2 + (y - β * z) * (y + β * z) + (β ^ 2 - (n : ℤ)) * z ^ 2 := by
      dsimp only [Q]; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_a1 _))
      (dvd_mul_of_dvd_left hβ _)
  have hcopZ_an : IsCoprime (a : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd_anQ : (a : ℤ) * (n : ℤ) ∣ Q := hcopZ_an.mul_dvd hdvd_aQ hdvd_nQ
  obtain ⟨q, hq⟩ := hdvd_anQ
  have haZ : (0 : ℤ) < (a : ℤ) := by omega
  have hnZ : (0 : ℤ) < (n : ℤ) := by omega
  have hQ_gt : -((a : ℤ) * (n : ℤ)) < Q := by
    have h1 : (n : ℤ) * z ^ 2 < (a : ℤ) * (n : ℤ) := by nlinarith only [hnZ, hz_lt]
    have h2 : 0 ≤ (a : ℤ) * x ^ 2 + y ^ 2 := by positivity
    dsimp only [Q]; linarith
  have hQ_lt : Q < 2 * ((a : ℤ) * (n : ℤ)) := by
    have h1 : (a : ℤ) * x ^ 2 < (a : ℤ) * (n : ℤ) := by nlinarith only [haZ, hx_lt]
    have h2 : 0 ≤ (n : ℤ) * z ^ 2 := by positivity
    dsimp only [Q]; linarith
  have hq01 : q = 0 ∨ q = 1 := by
    have han_pos : (0 : ℤ) < (a : ℤ) * (n : ℤ) := mul_pos haZ hnZ
    have hq_gt : -1 < q := by nlinarith only [han_pos, hQ_gt, hq]
    have hq_lt : q < 2 := by nlinarith only [han_pos, hQ_lt, hq]
    omega
  rcases hq01 with rfl | rfl
  · have hQ0 : (a : ℤ) * x ^ 2 + y ^ 2 = (n : ℤ) * z ^ 2 := by
      dsimp only [Q] at hq; linarith
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0] at hQ0
      have hx0 : x = 0 := by nlinarith only [haZ, hQ0]
      have hy0 : y = 0 := by nlinarith only [haZ, hQ0]
      rcases hxyz_ne with h | h | h <;> exact h (by assumption)
    exact ⟨x, y, z, hz_ne, hQ0⟩
  · have hQ1 : (a : ℤ) * x ^ 2 + y ^ 2 - (n : ℤ) * z ^ 2 = (a : ℤ) * (n : ℤ) := by
      simpa [Q] using hq
    refine ⟨x * z + y, y * z - (a : ℤ) * x, z ^ 2 + (a : ℤ), by positivity, ?_⟩
    linear_combination (z ^ 2 + (a : ℤ)) * hQ1

private lemma dvd_sq_sub_of_jacobi_eq_one {p n : ℕ} (hp : p.Prime)
    (hJ : jacobiSym (n : ℤ) p = 1) : ∃ β : ℤ, (p : ℤ) ∣ β ^ 2 - (n : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : (((r.val : ℤ) ^ 2 - (n : ℤ) : ℤ) : ZMod p) = (r : ZMod p) ^ 2 - ((n : ℤ) : ZMod p) := by
    simp
  rw [h1, sq, ← hr, sub_self]

private lemma coprime_of_modEq_neg_one {c m : ℕ} (hm : 0 < m) (h : c ≡ m - 1 [MOD m]) :
    c.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd c m
  have hg1 : g ∣ c := Nat.gcd_dvd_left c m
  have hg2 : g ∣ m := Nat.gcd_dvd_right c m
  have h1 : m ∣ c + 1 := by
    have hadd : c + 1 ≡ (m - 1) + 1 [MOD m] := h.add_right 1
    rw [Nat.sub_add_cancel hm] at hadd
    exact (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hg3 : g ∣ c + 1 := dvd_trans hg2 h1
  have hg4 : g ∣ 1 := (Nat.dvd_add_right hg1).mp hg3
  exact Nat.dvd_one.mp hg4

private lemma exists_aux_and_squares {n : ℕ} (hn_sf : Squarefree n) (hn2 : 2 ≤ n)
    (hn8 : n % 8 ≠ 7) :
    ∃ (a : ℕ) (U V : ℤ), 1 < a ∧ Squarefree a ∧ a.Coprime n ∧
      U ^ 2 + V ^ 2 = (a : ℤ) ∧ (n : ℤ) ∣ (a : ℤ) + 1 ∧
      ∃ β : ℤ, (a : ℤ) ∣ β ^ 2 - (n : ℤ) := by
  have hnot4 : ¬ 4 ∣ n := by
    intro h4
    have h22 : 2 * 2 ∣ n := h4
    exact (Nat.squarefree_iff_prime_squarefree.mp hn_sf) 2 Nat.prime_two h22
  have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
    omega
  rcases hmod8 with h1 | h2 | h3 | h5 | h6
  -- Case 1 & 5: n % 4 = 1
  · have hodd : Odd n := ⟨n / 2, by omega⟩
    have hcop4n : Nat.Coprime 4 n := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hodd).pow_left 2
    obtain ⟨c, hc4, hcn⟩ := Nat.chineseRemainder hcop4n 1 (n - 1)
    have hc_cop4 : c.Coprime 4 := by
      have : c % 4 = 1 := by simpa [Nat.ModEq] using hc4
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd c 4 ∣ 4 := Nat.gcd_dvd_right c 4
      have hlc : Nat.gcd c 4 ∣ c := Nat.gcd_dvd_left c 4
      have : Nat.gcd c 4 ∣ c % 4 := (Nat.dvd_mod_iff hle).mpr hlc
      rw [‹c % 4 = 1›] at this
      exact Nat.dvd_one.mp this
    have hc_copn : c.Coprime n := coprime_of_modEq_neg_one (by omega) hcn
    have hc_cop : c.Coprime (4 * n) := hc_cop4.mul_right hc_copn
    obtain ⟨p, hpn, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) hc_cop
    have hp4 : p % 4 = 1 := by
      have h1' : p ≡ c [MOD 4] := hpc.of_dvd (dvd_mul_right 4 n)
      have h2' : p ≡ 1 [MOD 4] := h1'.trans hc4
      simpa [Nat.ModEq] using h2'
    have hpn_mod : p ≡ n - 1 [MOD n] := (hpc.of_dvd (dvd_mul_left n 4)).trans hcn
    have hdvd_n : (n : ℤ) ∣ (p : ℤ) + 1 := by
      have hadd : p + 1 ≡ (n - 1) + 1 [MOD n] := hpn_mod.add_right 1
      rw [Nat.sub_add_cancel (by omega)] at hadd
      have hnat : n ∣ p + 1 := (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      exact_mod_cast hnat
    have hcop_pn : p.Coprime n := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpn)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hJ : jacobiSym (n : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
      have hmodZ : (p : ℤ) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, sub_neg_eq_add]
        exact Int.emod_eq_zero_of_dvd hdvd_n
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four (by omega)]
    exact ⟨p, u, v, hp.one_lt, hp.squarefree, hcop_pn, by exact_mod_cast huv, hdvd_n,
      dvd_sq_sub_of_jacobi_eq_one hp hJ⟩
  -- Case 2: n % 8 = 2
  · set m : ℕ := n / 2
    have hnm : n = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hm4 : m % 4 = 1 := by omega
    have hm_odd : Odd m := ⟨m / 2, by omega⟩
    have hcop8m : Nat.Coprime 8 m := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr hm_odd).pow_left 3
    obtain ⟨c, hc8, hcm⟩ := Nat.chineseRemainder hcop8m 1 (m - 1)
    have hc_cop8 : c.Coprime 8 := by
      have h8 : c % 8 = 1 := by simpa [Nat.ModEq] using hc8
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd c 8 ∣ 8 := Nat.gcd_dvd_right c 8
      have hlc : Nat.gcd c 8 ∣ c := Nat.gcd_dvd_left c 8
      have : Nat.gcd c 8 ∣ c % 8 := (Nat.dvd_mod_iff hle).mpr hlc
      rw [h8] at this
      exact Nat.dvd_one.mp this
    have hc_copm : c.Coprime m := coprime_of_modEq_neg_one hm_pos hcm
    have hc_cop : c.Coprime (8 * m) := hc_cop8.mul_right hc_copm
    obtain ⟨p, hpn, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 8 * m ≠ 0) hc_cop
    have hp8 : p % 8 = 1 := by
      have h1' : p ≡ c [MOD 8] := hpc.of_dvd (dvd_mul_right 8 m)
      simpa [Nat.ModEq] using h1'.trans hc8
    have hp4 : p % 4 = 1 := by omega
    have hp_odd : Odd p := ⟨p / 2, by omega⟩
    have hpm_mod : p ≡ m - 1 [MOD m] := (hpc.of_dvd (dvd_mul_left m 8)).trans hcm
    have hdvd_n : (n : ℤ) ∣ (p : ℤ) + 1 := by
      have hadd : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm_mod.add_right 1
      rw [Nat.sub_add_cancel hm_pos] at hadd
      have hm_dvd : m ∣ p + 1 := (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have h2_dvd : 2 ∣ p + 1 := ⟨p / 2 + 1, by omega⟩
      have hnat : n ∣ p + 1 := by
        rw [hnm]
        exact (Nat.coprime_two_left.mpr hm_odd).mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
      exact_mod_cast hnat
    have hcop_pn : p.Coprime n := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpn)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hJ : jacobiSym (n : ℤ) p = 1 := by
      have hnZ : (n : ℤ) = (2 : ℤ) * (m : ℤ) := by exact_mod_cast hnm
      rw [hnZ, jacobiSym.mul_left, jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have h2val : (if p % 2 = 0 then (0 : ℤ) else if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) = 1 := by
        simp [hp8, show p % 2 = 1 by omega]
      rw [h2val, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
      have hm_dvdZ : (m : ℤ) ∣ (p : ℤ) + 1 := by
        have hadd : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm_mod.add_right 1
        rw [Nat.sub_add_cancel hm_pos] at hadd
        exact_mod_cast (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have hmodZ : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, sub_neg_eq_add]
        exact Int.emod_eq_zero_of_dvd hm_dvdZ
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_one_mod_four hm4]
    exact ⟨p, u, v, hp.one_lt, hp.squarefree, hcop_pn, by exact_mod_cast huv, hdvd_n,
      dvd_sq_sub_of_jacobi_eq_one hp hJ⟩
  -- Case 3: n % 8 = 3
  · have hodd : Odd n := ⟨n / 2, by omega⟩
    have hcop4n : Nat.Coprime 4 n := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hodd).pow_left 2
    set r : ℕ := (n - 1) / 2
    have hr_eq : 2 * r + 1 = n := by omega
    obtain ⟨c, hc4, hcn⟩ := Nat.chineseRemainder hcop4n 1 r
    have hc_cop4 : c.Coprime 4 := by
      have : c % 4 = 1 := by simpa [Nat.ModEq] using hc4
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd c 4 ∣ 4 := Nat.gcd_dvd_right c 4
      have hlc : Nat.gcd c 4 ∣ c := Nat.gcd_dvd_left c 4
      have : Nat.gcd c 4 ∣ c % 4 := (Nat.dvd_mod_iff hle).mpr hlc
      rw [‹c % 4 = 1›] at this
      exact Nat.dvd_one.mp this
    have hc_copn : c.Coprime n := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd c n
      have hg1 : g ∣ c := Nat.gcd_dvd_left c n
      have hg2 : g ∣ n := Nat.gcd_dvd_right c n
      have h2c : n ∣ 2 * c + 1 := by
        have hm1 : 2 * c + 1 ≡ 2 * r + 1 [MOD n] := (hcn.mul_left 2).add_right 1
        rw [hr_eq] at hm1
        exact (Nat.modEq_zero_iff_dvd).mp (hm1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have hg3 : g ∣ 2 * c + 1 := dvd_trans hg2 h2c
      have hg4 : g ∣ 2 * c := dvd_mul_of_dvd_right hg1 2
      have hg5 : g ∣ 1 := (Nat.dvd_add_right hg4).mp hg3
      exact Nat.dvd_one.mp hg5
    have hc_cop : c.Coprime (4 * n) := hc_cop4.mul_right hc_copn
    obtain ⟨p, hpn, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) hc_cop
    have hp4 : p % 4 = 1 := by
      have h1' : p ≡ c [MOD 4] := hpc.of_dvd (dvd_mul_right 4 n)
      simpa [Nat.ModEq] using h1'.trans hc4
    have hpn_mod : p ≡ r [MOD n] := (hpc.of_dvd (dvd_mul_left n 4)).trans hcn
    have hdvd_n : (n : ℤ) ∣ ((2 * p : ℕ) : ℤ) + 1 := by
      have hm1 : 2 * p + 1 ≡ 2 * r + 1 [MOD n] := (hpn_mod.mul_left 2).add_right 1
      rw [hr_eq] at hm1
      have hnat : n ∣ 2 * p + 1 := (Nat.modEq_zero_iff_dvd).mp (hm1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      exact_mod_cast hnat
    have hp_odd : Odd p := ⟨p / 2, by omega⟩
    have hcop_2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp_odd
    have hsf_2p : Squarefree (2 * p) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop_2p, Nat.prime_two.squarefree, hp.squarefree⟩
    have hcop_2pn : (2 * p).Coprime n := by
      have h1' : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
      have h2' : p.Coprime n := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpn)
      exact h1'.mul_left h2'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hJ : jacobiSym (n : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
      have hneg2 : jacobiSym (-2 : ℤ) n = 1 := by
        rw [show (-2 : ℤ) = (-1 : ℤ) * (2 : ℤ) by norm_num, jacobiSym.mul_left,
          jacobiSym.at_neg_one hodd, jacobiSym.at_two hodd,
          ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
        simp [h3, show n % 2 = 1 by omega]
      have hprod : jacobiSym ((-2 : ℤ) * (p : ℤ)) n = 1 := by
        have hmodZ : ((-2 : ℤ) * (p : ℤ)) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have : (-2 : ℤ) * (p : ℤ) - 1 = -(((2 * p : ℕ) : ℤ) + 1) := by push_cast; ring
          rw [this]
          exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdvd_n)
        rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
      rw [jacobiSym.mul_left, hneg2, one_mul] at hprod
      exact hprod
    obtain ⟨β₀, hβ₀⟩ := dvd_sq_sub_of_jacobi_eq_one hp hJ
    have hβ2p : ∃ β : ℤ, ((2 * p : ℕ) : ℤ) ∣ β ^ 2 - (n : ℤ) := by
      by_cases hpar : β₀ % 2 = 1
      · refine ⟨β₀, ?_⟩
        have h2 : (2 : ℤ) ∣ β₀ ^ 2 - (n : ℤ) := by
          obtain ⟨k, hk⟩ : ∃ k : ℤ, β₀ = 2 * k + 1 := ⟨β₀ / 2, by omega⟩
          refine ⟨2 * k ^ 2 + 2 * k - (n / 2 : ℕ), ?_⟩
          rw [hk]
          have : (n : ℤ) = 2 * (n / 2 : ℕ) + 1 := by omega
          linarith
        have hcopZ : IsCoprime (2 : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2p
        push_cast
        exact hcopZ.mul_dvd h2 hβ₀
      · refine ⟨β₀ + (p : ℤ), ?_⟩
        have h2 : (2 : ℤ) ∣ (β₀ + (p : ℤ)) ^ 2 - (n : ℤ) := by
          have hodd_sum : (β₀ + (p : ℤ)) % 2 = 1 := by omega
          obtain ⟨k, hk⟩ : ∃ k : ℤ, β₀ + (p : ℤ) = 2 * k + 1 := ⟨(β₀ + (p : ℤ)) / 2, by omega⟩
          refine ⟨2 * k ^ 2 + 2 * k - (n / 2 : ℕ), ?_⟩
          rw [hk]
          have : (n : ℤ) = 2 * (n / 2 : ℕ) + 1 := by omega
          linarith
        have hp_dvd : (p : ℤ) ∣ (β₀ + (p : ℤ)) ^ 2 - (n : ℤ) := by
          have hid : (β₀ + (p : ℤ)) ^ 2 - (n : ℤ) = (β₀ ^ 2 - (n : ℤ)) + (p : ℤ) * (2 * β₀ + (p : ℤ)) := by ring
          rw [hid]
          exact dvd_add hβ₀ (dvd_mul_right _ _)
        have hcopZ : IsCoprime (2 : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2p
        push_cast
        exact hcopZ.mul_dvd h2 hp_dvd
    have hUV : ((u : ℤ) + (v : ℤ)) ^ 2 + ((u : ℤ) - (v : ℤ)) ^ 2 = ((2 * p : ℕ) : ℤ) := by
      have huvZ : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast huv
      push_cast
      linarith
    exact ⟨2 * p, (u : ℤ) + (v : ℤ), (u : ℤ) - (v : ℤ), by omega, hsf_2p, hcop_2pn, hUV, hdvd_n, hβ2p⟩
  -- Case 5: n % 8 = 5 (identical to Case 1, n % 4 = 1)
  · have hodd : Odd n := ⟨n / 2, by omega⟩
    have hcop4n : Nat.Coprime 4 n := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hodd).pow_left 2
    obtain ⟨c, hc4, hcn⟩ := Nat.chineseRemainder hcop4n 1 (n - 1)
    have hc_cop4 : c.Coprime 4 := by
      have : c % 4 = 1 := by simpa [Nat.ModEq] using hc4
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd c 4 ∣ 4 := Nat.gcd_dvd_right c 4
      have hlc : Nat.gcd c 4 ∣ c := Nat.gcd_dvd_left c 4
      have : Nat.gcd c 4 ∣ c % 4 := (Nat.dvd_mod_iff hle).mpr hlc
      rw [‹c % 4 = 1›] at this
      exact Nat.dvd_one.mp this
    have hc_copn : c.Coprime n := coprime_of_modEq_neg_one (by omega) hcn
    have hc_cop : c.Coprime (4 * n) := hc_cop4.mul_right hc_copn
    obtain ⟨p, hpn, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) hc_cop
    have hp4 : p % 4 = 1 := by
      have h1' : p ≡ c [MOD 4] := hpc.of_dvd (dvd_mul_right 4 n)
      have h2' : p ≡ 1 [MOD 4] := h1'.trans hc4
      simpa [Nat.ModEq] using h2'
    have hpn_mod : p ≡ n - 1 [MOD n] := (hpc.of_dvd (dvd_mul_left n 4)).trans hcn
    have hdvd_n : (n : ℤ) ∣ (p : ℤ) + 1 := by
      have hadd : p + 1 ≡ (n - 1) + 1 [MOD n] := hpn_mod.add_right 1
      rw [Nat.sub_add_cancel (by omega)] at hadd
      have hnat : n ∣ p + 1 := (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      exact_mod_cast hnat
    have hcop_pn : p.Coprime n := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpn)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hJ : jacobiSym (n : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
      have hmodZ : (p : ℤ) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, sub_neg_eq_add]
        exact Int.emod_eq_zero_of_dvd hdvd_n
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four (by omega)]
    exact ⟨p, u, v, hp.one_lt, hp.squarefree, hcop_pn, by exact_mod_cast huv, hdvd_n,
      dvd_sq_sub_of_jacobi_eq_one hp hJ⟩
  -- Case 6: n % 8 = 6
  · set m : ℕ := n / 2
    have hnm : n = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hm4 : m % 4 = 3 := by omega
    have hm_odd : Odd m := ⟨m / 2, by omega⟩
    have hcop8m : Nat.Coprime 8 m := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr hm_odd).pow_left 3
    obtain ⟨c, hc8, hcm⟩ := Nat.chineseRemainder hcop8m 5 (m - 1)
    have hc_cop8 : c.Coprime 8 := by
      have h8 : c % 8 = 5 := by simpa [Nat.ModEq] using hc8
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd c 8 ∣ 8 := Nat.gcd_dvd_right c 8
      have hlc : Nat.gcd c 8 ∣ c := Nat.gcd_dvd_left c 8
      have h5' : Nat.gcd c 8 ∣ c % 8 := (Nat.dvd_mod_iff hle).mpr hlc
      rw [h8] at h5'
      have : Nat.gcd c 8 ∣ Nat.gcd 5 8 := Nat.dvd_gcd h5' hle
      simpa using this
    have hc_copm : c.Coprime m := coprime_of_modEq_neg_one hm_pos hcm
    have hc_cop : c.Coprime (8 * m) := hc_cop8.mul_right hc_copm
    obtain ⟨p, hpn, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 8 * m ≠ 0) hc_cop
    have hp8 : p % 8 = 5 := by
      have h1' : p ≡ c [MOD 8] := hpc.of_dvd (dvd_mul_right 8 m)
      simpa [Nat.ModEq] using h1'.trans hc8
    have hp4 : p % 4 = 1 := by omega
    have hp_odd : Odd p := ⟨p / 2, by omega⟩
    have hpm_mod : p ≡ m - 1 [MOD m] := (hpc.of_dvd (dvd_mul_left m 8)).trans hcm
    have hdvd_n : (n : ℤ) ∣ (p : ℤ) + 1 := by
      have hadd : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm_mod.add_right 1
      rw [Nat.sub_add_cancel hm_pos] at hadd
      have hm_dvd : m ∣ p + 1 := (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have h2_dvd : 2 ∣ p + 1 := ⟨p / 2 + 1, by omega⟩
      have hnat : n ∣ p + 1 := by
        rw [hnm]
        exact (Nat.coprime_two_left.mpr hm_odd).mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
      exact_mod_cast hnat
    have hcop_pn : p.Coprime n := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpn)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hJ : jacobiSym (n : ℤ) p = 1 := by
      have hnZ : (n : ℤ) = (2 : ℤ) * (m : ℤ) := by exact_mod_cast hnm
      rw [hnZ, jacobiSym.mul_left, jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have h2val : (if p % 2 = 0 then (0 : ℤ) else if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) = -1 := by
        simp [hp8, show p % 2 = 1 by omega]
      rw [h2val, jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
      have hm_dvdZ : (m : ℤ) ∣ (p : ℤ) + 1 := by
        have hadd : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm_mod.add_right 1
        rw [Nat.sub_add_cancel hm_pos] at hadd
        exact_mod_cast (Nat.modEq_zero_iff_dvd).mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have hmodZ : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, sub_neg_eq_add]
        exact Int.emod_eq_zero_of_dvd hm_dvdZ
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_three_mod_four hm4]
      norm_num
    exact ⟨p, u, v, hp.one_lt, hp.squarefree, hcop_pn, by exact_mod_cast huv, hdvd_n,
      dvd_sq_sub_of_jacobi_eq_one hp hJ⟩

private lemma legendre_three_squares_squarefree {n : ℕ} (hn_sf : Squarefree n) (hn2 : 2 ≤ n)
    (hn8 : n % 8 ≠ 7) : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨a, U, V, ha1, ha_sf, hcop, hUV, hα, hβ⟩ := exists_aux_and_squares hn_sf hn2 hn8
  obtain ⟨X, Y, Z, hZ, hXYZ⟩ := pigeonhole_ternary ha1 (by omega) ha_sf hn_sf hcop hα hβ
  have hZpos : 0 < Z.natAbs := Int.natAbs_pos.mpr hZ
  apply davenport_cassels n Z.natAbs hZpos
  refine ⟨U * X, V * X, Y, ?_⟩
  rw [Int.natAbs_sq]
  linear_combination X ^ 2 * hUV + hXYZ

end Erdos1107Legendre3Sq

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, 0, 0, by norm_num⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨1, 0, 0, by norm_num⟩
    have hn2 : 2 ≤ n := by omega
    by_cases hsf : Squarefree n
    · have hn8 : n % 8 ≠ 7 := by
        intro h7
        have hbad := hn 0 (n / 8)
        simp only [pow_zero, one_mul] at hbad
        omega
      exact Erdos1107Legendre3Sq.legendre_three_squares_squarefree hsf hn2 hn8
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hp2⟩ := hsf
      obtain ⟨m, rfl⟩ := hp2
      have hm_pos : 0 < m := by
        by_contra hm0
        push Not at hm0
        have : m = 0 := by omega
        subst this
        simp at hn0
      have hp2_gt1 : 1 < p * p := by
        have := hp.two_le
        nlinarith
      have hm_lt : m < p * p * m := by nlinarith
      have hm_ok : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hmbad
        by_cases hp2eq : p = 2
        · subst hp2eq
          have hbad := hn (a + 1) b
          apply hbad
          rw [hmbad, pow_succ']
          ring
        · have hp_odd : p % 2 = 1 := by
            rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
            · exact absurd rfl hp2eq
            · exact hodd
          have hp2_mod8 : (p * p) % 8 = 1 := by
            rw [Nat.mul_mod]
            have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            rcases this with h | h | h | h <;> simp [h]
          set t : ℕ := (p * p) / 8
          have hp2_eq : p * p = 8 * t + 1 := by omega
          have hbad := hn a (t * (8 * b + 7) + b)
          apply hbad
          rw [hmbad, hp2_eq]
          ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ok
      refine ⟨p * x, p * y, p * z, ?_⟩
      calc (p * x) ^ 2 + (p * y) ^ 2 + (p * z) ^ 2
          = p * p * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
        _ = p * p * m := by rw [hxyz]
