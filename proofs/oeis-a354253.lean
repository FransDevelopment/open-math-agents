import OMAStatements.S_oeis_a354253
import Mathlib

namespace OMA.Bala
open OMA.S_oeis_a354253

private theorem exponent_le {p : ℕ} (hp : p.Prime) (e : ℕ) : e ≤ p^e := by
  induction e with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    have hpos : 0 < p^i := pow_pos hp.pos _
    have htwo := Nat.mul_le_mul_left (p^i) hp.two_le
    nlinarith

/-- Euler periodicity on every prime power, including those dividing the base. -/
private theorem pow_period (M : ℕ) : 0 < M → ∀ x n t : ℕ, M ≤ n → M.totient ∣ t →
    x ^ (n + t) ≡ x ^ n [MOD M] := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p e hp =>
    intro _ x n t hn ht
    by_cases hpx : p ∣ x
    · have he := exponent_le hp e
      have hdn : p ^ e ∣ x ^ n :=
        dvd_trans (pow_dvd_pow_of_dvd hpx e) (pow_dvd_pow x (he.trans hn))
      exact (Nat.modEq_zero_iff_dvd.mpr (hdn.trans (pow_dvd_pow x (by omega : n ≤ n+t)))).trans
        (Nat.modEq_zero_iff_dvd.mpr hdn).symm
    · have hc : x.Coprime (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpx).symm.pow_right e
      obtain ⟨j, rfl⟩ := ht
      have h := (Nat.ModEq.pow_totient hc).pow j
      simpa only [pow_add, pow_mul, one_pow, mul_one] using h.mul_left (x^n)
  | coprime a b ha hb hab ia ib =>
    intro _ x n t hn ht
    have da : a ∣ a*b := dvd_mul_right a b
    have db : b ∣ a*b := dvd_mul_left b a
    exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨
      ia (by omega) x n t ((Nat.le_of_dvd (by positivity) da).trans hn)
        ((Nat.totient_dvd_of_dvd da).trans ht),
      ib (by omega) x n t ((Nat.le_of_dvd (by positivity) db).trans hn)
        ((Nat.totient_dvd_of_dvd db).trans ht)⟩

/-- Iterated forward differences on integer-valued functions. -/
private def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | j+1, f, x => diff j f (x+1) - diff j f x

private theorem product_diff (j : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    diff (j+1) (fun i => (i:ℤ)*f i) x =
      (x+j+1 : ℤ)*diff (j+1) f x + (j+1 : ℤ)*diff j f x := by
  induction j generalizing x with
  | zero => simp [diff]; ring
  | succ j ih =>
    change diff (j+1) _ (x+1) - diff (j+1) _ x = _
    rw [ih (x+1), ih x]
    simp only [diff, Nat.cast_succ]
    ring

private theorem diff_const (j x : ℕ) : diff (j+1) (fun _ => 1) x = 0 := by
  induction j generalizing x with
  | zero => simp [diff]
  | succ j ih => exact sub_eq_zero.mpr ((ih _).trans (ih _).symm)

private theorem factorial_stirling (n j : ℕ) :
    diff j (fun i => (i:ℤ)^n) 0 = (j.factorial:ℤ) * Nat.stirlingSecond n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [diff]
    | succ j => simpa using diff_const j 0
  | succ n ih =>
    cases j with
    | zero => simp [diff]
    | succ j =>
      simp_rw [pow_succ']
      rw [product_diff, ih (j+1), ih j, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring

private theorem diff_congr {M : ℤ} {f g : ℕ → ℤ} (h : ∀ i, f i ≡ g i [ZMOD M])
    (j x : ℕ) : diff j f x ≡ diff j g x [ZMOD M] := by
  induction j generalizing x with
  | zero => exact h x
  | succ j ih => exact (ih (x+1)).sub (ih x)

private def weight (j : ℕ) : ℕ := 2^j * (2*j).choose j

private theorem normalize_term (n j : ℕ) :
    2^j * (2*j).factorial * Nat.stirlingSecond n j / j.factorial =
    weight j * (j.factorial * Nat.stirlingSecond n j) := by
  have hf : (2*j).choose j * j.factorial * j.factorial = (2*j).factorial := by
    simpa only [two_mul] using Nat.add_choose_mul_factorial_mul_factorial j j
  have hnum : 2^j * (2*j).factorial * Nat.stirlingSecond n j =
      (weight j * (j.factorial * Nat.stirlingSecond n j)) * j.factorial := by
    rw [← hf]
    unfold weight
    ring
  rw [hnum, Nat.mul_div_cancel _ (Nat.factorial_pos _)]

private theorem normalize_sum (n : ℕ) : (a n : ℤ) =
    ∑ j ∈ Finset.range (n+1), (weight j : ℤ) * ((j.factorial:ℤ) * Nat.stirlingSecond n j) := by
  simp only [a, normalize_term, Nat.cast_sum, Nat.cast_mul]

private theorem period (M : ℕ) (hM : 0 < M) (n : ℕ) (hn : M ≤ n) :
    a (n + M.totient) ≡ a n [MOD M] := by
  let g : ℕ → ℤ := fun j => (weight j : ℤ)
  have hp (i : ℕ) : (i:ℤ)^(n+M.totient) ≡ (i:ℤ)^n [ZMOD (M:ℤ)] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr (pow_period M hM i n M.totient hn dvd_rfl)
  have hterm (j : ℕ) := (diff_congr hp j 0).mul_left (g j)
  simp only [factorial_stirling] at hterm
  have hsum := Int.ModEq.sum (s := Finset.range (n+M.totient+1))
    (fun j _ => hterm j)
  have hext : (∑ j ∈ Finset.range (n+M.totient+1), g j * ((j.factorial:ℤ) * Nat.stirlingSecond n j)) =
      ∑ j ∈ Finset.range (n+1), g j * ((j.factorial:ℤ) * Nat.stirlingSecond n j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [Nat.stirlingSecond_eq_zero_of_lt (show n < j by omega)]
  rw [hext] at hsum
  apply Int.natCast_modEq_iff.mp
  simpa only [normalize_sum, g] using hsum

end OMA.Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a354253.main := by
  intro M hM
  exact ⟨M.totient, Nat.totient_pos.mpr hM, dvd_rfl, M, fun n hn => OMA.Bala.period M hM n hn⟩
