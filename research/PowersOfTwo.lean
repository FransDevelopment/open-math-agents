import Mathlib

namespace OMA.S_oeis_a182749

/-- The positive multiples counted by the defining minimum, in base ten. -/
def Candidate (n m : ℕ) : Prop :=
  n ∣ m ∧ 10 ^ (n - 1) ≤ m ∧ m < 10 ^ n ∧ m.divisors.card = n

private theorem exponent_bound (j : ℕ) : j + 3 ≤ 2 ^ (j + 2) - 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
    omega

/-- Every power of two from eight onward has a multiple of the required width
and divisor count. Bertrand's postulate supplies its single odd prime factor. -/
theorem candidate_two_pow (k : ℕ) (hk : 3 ≤ k) : ∃ m, Candidate (2 ^ k) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let a : ℕ := 2 ^ (j + 2) - 1
  have hka : 3 + j ≤ a := by simpa [a, Nat.add_comm] using exponent_bound j
  have hpos : 0 < (2 : ℕ) ^ (j + 2) := by positivity
  have hn : (2 : ℕ) ^ (3 + j) = 2 * a + 2 := by
    rw [show 3 + j = (j + 2) + 1 by omega, pow_succ]
    dsimp [a]
    omega
  let q : ℕ := 50 ^ a * 10
  have h50 : 0 < (50 : ℕ) ^ a := by positivity
  have hq : 2 < q := by dsimp [q]; omega
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hc : Nat.Coprime (2 ^ a) p := by
    simpa only [pow_one] using Nat.coprime_pow_primes a 1 Nat.prime_two hp (by omega)
  have hwidth : (2 : ℕ) ^ a * q = 10 ^ (2 * a + 1) := by
    dsimp [q]
    rw [← mul_assoc, ← mul_pow, pow_succ, pow_mul]
    norm_num
  have hcard : p.divisors.card = 2 := by
    simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  refine ⟨2 ^ a * p, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hka) p
  · rw [hn, show 2 * a + 2 - 1 = 2 * a + 1 by omega, ← hwidth]
    exact Nat.mul_le_mul_left _ hl.le
  · rw [hn, show 2 * a + 2 = (2 * a + 1) + 1 by omega, pow_succ, ← hwidth]
    have h := Nat.mul_le_mul_left (2 ^ a) hu
    have hposq : 0 < 2 ^ a * q := by positivity
    nlinarith only [h, hposq]
  · rw [hc.card_divisors_mul, hcard, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, hn]
    omega

end OMA.S_oeis_a182749
