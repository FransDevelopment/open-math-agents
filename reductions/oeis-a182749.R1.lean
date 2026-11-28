import OMAStatements.S_oeis_a182749
import Mathlib.Tactic

-- Credit: @FransDevelopment
namespace OMA.R_oeis_a182749_R1

open OMA.S_oeis_a182749

/-- The remaining odd nonsquarefree indices. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree n → Odd n →
  ∃ m, Candidate n m

/-- Even indices outside both established infinite families and the exception. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree n → ¬ Odd n → n ≠ 4 →
  (¬ ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k) →
  (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = 4 * p) → ∃ m, Candidate n m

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

/-- A sufficiently small multiple with half the required divisor count can
be enlarged to the required decimal width by one new prime. -/
theorem candidate_of_half_count {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hd : n ∣ b)
    (hc : b.divisors.card * 2 = n) (hsize : b * b ≤ 10 ^ (n - 1)) :
    ∃ m, Candidate n m := by
  let L : ℕ := 10 ^ (n - 1)
  have hq : b ≤ L / b := (Nat.le_div_iff_mul_le hb).mpr hsize
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (L / b) (by omega)
  have hcop := (Nat.coprime_of_lt_prime hb.ne' (lt_of_le_of_lt hq hl) hp).symm
  have hcard : p.divisors.card = 2 := by
    simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  refine ⟨b * p, dvd_mul_of_dvd_left hd _, ?_, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp hl).le
  · rw [show n = (n - 1) + 1 from by omega, pow_succ]
    change b * p < L * 10
    have ha := Nat.mul_le_mul_right b hu
    have hdq := Nat.div_mul_le_self L b
    have hL : 0 < L := by dsimp [L]; positivity
    nlinarith only [ha, hdq, hL]
  · rw [hcop.card_divisors_mul, hcard, hc]

/-- A second infinite family, with an odd prime factor in the index. -/
theorem candidate_four_mul_prime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∃ m, Candidate (4 * p) m := by
  let b : ℕ := 2 ^ (p - 1) * p
  have hp0 := hp.pos
  have hb : 0 < b := by dsimp [b]; positivity
  apply candidate_of_half_count (by positivity) hb
  · exact Nat.mul_dvd_mul (show 4 ∣ 2 ^ (p - 1) from pow_dvd_pow 2 (by omega : 2 ≤ p - 1)) (dvd_refl p)
  · have hcop : Nat.Coprime (2 ^ (p - 1)) p := by
      simpa only [pow_one] using Nat.coprime_pow_primes (p - 1) 1 Nat.prime_two hp (by omega)
    have hcard : p.divisors.card = 2 := by
      simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
        (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
    dsimp [b]
    rw [hcop.card_divisors_mul, hcard, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
    omega
  · have hbase : b ≤ 4 ^ p := calc
      b ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.lt_two_pow_self (n := p)).le
      _ = 4 ^ p := by rw [← mul_pow]; norm_num
    calc
      b * b ≤ 4 ^ p * 4 ^ p := Nat.mul_le_mul hbase hbase
      _ = 16 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ 100 ^ p := Nat.pow_le_pow_left (by decide) _
      _ = 10 ^ (2 * p) := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ (4 * p - 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every four-digit multiple of four has at least five divisors. -/
theorem no_candidate_four : ¬ ∃ m : ℕ, Candidate 4 m := by
  rintro ⟨m, hdiv, hlo, _, hcard⟩
  rcases hdiv with ⟨k, rfl⟩
  norm_num at hlo
  have hk : 250 ≤ k := by omega
  let s : Finset ℕ := {1, 2, 4, 2*k, 4*k}
  have hsub : s ⊆ (4*k).divisors := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨2*k, by omega⟩
    · exact ⟨k, rfl⟩
    · exact ⟨2, by omega⟩
    · exact dvd_refl _
  have hsize : s.card = 5 := by
    simp [s, Finset.card_insert_of_notMem, show 1 ≠ 2*k by omega,
      show 1 ≠ 4*k by omega, show 2 ≠ 2*k by omega, show 2 ≠ 4*k by omega,
      show 4 ≠ 2*k by omega, show 4 ≠ 4*k by omega, show 2*k ≠ 4*k by omega]
  have hle := Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182749.main := by
  intro hodd heven n hn hns
  constructor
  · rintro hx rfl
    exact no_candidate_four hx
  · intro h4
    by_cases ho : Odd n
    · exact hodd n hn hns ho
    by_cases h2 : ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k
    · obtain ⟨k, hk, rfl⟩ := h2
      exact candidate_two_pow k hk
    by_cases h4p : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = 4 * p
    · obtain ⟨p, hp, h3, rfl⟩ := h4p
      exact candidate_four_mul_prime p hp h3
    exact heven n hn hns ho h4 h2 h4p

end OMA.R_oeis_a182749_R1
