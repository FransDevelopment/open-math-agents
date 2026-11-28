import Mathlib

namespace DivisorSpectrum

open Filter

def Alloc (n k : ℕ) : Prop :=
  ∃ B e : ℕ, 0 < B ∧ 0 < e ∧ n ∣ B ∧ B.divisors.card * (e + 1) = k

def AtDigits (b n k d : ℕ) : Prop :=
  ∃ W : ℕ, n ∣ W ∧ W.divisors.card = k ∧ b ^ (d - 1) ≤ W ∧ W < b ^ d

def Unbounded (n k : ℕ) : Prop :=
  ∀ M : ℕ, ∃ W : ℕ, M < W ∧ n ∣ W ∧ W.divisors.card = k

private theorem card_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

/-- With fixed prime support, each exponent is bounded by the divisor count minus one. -/
theorem supported_dvd_power {n k W : ℕ} (hn : 0 < n) (hW : 0 < W)
    (hk : W.divisors.card = k) (hsupp : ∀ q ∈ W.primeFactors, q ∣ n) :
    W ∣ n ^ (k - 1) := by
  apply (Nat.factorization_le_iff_dvd hW.ne' (pow_pos hn _).ne').mp
  intro q
  by_cases hq : q ∈ W.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hq
    have hle := Finset.card_le_card (Nat.divisors_subset_of_dvd hW.ne' (Nat.ordProj_dvd W q))
    change (q ^ (W.factorization q)).divisors.card ≤ W.divisors.card at hle
    rw [card_prime_pow hp, hk] at hle
    have hnq := hp.factorization_pos_of_dvd hn.ne' (hsupp q hq)
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    calc
      W.factorization q ≤ k - 1 := by omega
      _ ≤ (k - 1) * n.factorization q := by
        simpa using Nat.mul_le_mul_left (k - 1) hnq
  · have hz : W.factorization q = 0 := by
      by_contra hz
      exact hq (show q ∈ W.factorization.support from Finsupp.mem_support_iff.mpr hz)
    simp [hz]

/-- Remove the entire prime power at q, preserving divisibility by n. -/
theorem strip_prime {n W q : ℕ} (hW : 0 < W) (hnW : n ∣ W)
    (hmem : q ∈ W.primeFactors) (hfresh : ¬ q ∣ n) :
    ∃ B e : ℕ, 0 < B ∧ 0 < e ∧ n ∣ B ∧ B < W ∧ B.divisors.card * (e + 1) = W.divisors.card := by
  have hp := Nat.prime_of_mem_primeFactors hmem
  let B := ordCompl[q] W
  let e := W.factorization q
  have hB : 0 < B := Nat.ordCompl_pos q hW.ne'
  have he : 0 < e := hp.factorization_pos_of_dvd hW.ne' (Nat.dvd_of_mem_primeFactors hmem)
  have hcop : B.Coprime q := (Nat.coprime_ordCompl hp hW.ne').symm
  have hprod : B * q ^ e = W := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self W q
  have hpow : 1 < q ^ e := by
    have h : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right hp.pos he
    simpa using hp.one_lt.trans_le (by simpa using h : q ≤ q ^ e)
  refine ⟨B, e, hB, he, Nat.dvd_ordCompl_of_dvd_not_dvd hnW hfresh, ?_, ?_⟩
  · simpa only [mul_one, hprod] using Nat.mul_lt_mul_of_pos_left hpow hB
  · rw [← hprod, (hcop.pow_right e).card_divisors_mul, card_prime_pow hp]

/-- A single witness outside the divisors of a fixed integer yields a free prime slot. -/
theorem alloc_of_witness_not_dvd {n k W : ℕ} (hn : 0 < n) (hW : 0 < W)
    (hnW : n ∣ W) (hk : W.divisors.card = k) (hout : ¬ W ∣ n ^ (k - 1)) :
    Alloc n k := by
  have hfresh : ∃ q ∈ W.primeFactors, ¬ q ∣ n := by
    by_contra! h
    exact hout (supported_dvd_power hn hW hk h)
  obtain ⟨q, hmem, hfresh⟩ := hfresh
  obtain ⟨B, e, hB, he, hnB, _, hcard⟩ := strip_prime hW hnW hmem hfresh
  exact ⟨B, e, hB, he, hnB, hcard.trans hk⟩

theorem alloc_of_unbounded {n k : ℕ} (hn : 0 < n) (h : Unbounded n k) : Alloc n k := by
  obtain ⟨W, hlarge, hnW, hk⟩ := h (n ^ (k - 1))
  exact alloc_of_witness_not_dvd hn (by omega) hnW hk
    (fun hd => hlarge.not_ge (Nat.le_of_dvd (pow_pos hn _) hd))

/-- If arbitrarily large digit lengths all have witnesses then the witnesses are unbounded. -/
theorem unbounded_of_eventual_digits {b n k : ℕ} (hb : 2 ≤ b)
    (h : ∀ᶠ d : ℕ in atTop, AtDigits b n k d) : Unbounded n k := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp h
  intro M
  let d := max D (M + 2)
  obtain ⟨W, hnW, hk, hl, _⟩ := hD d (le_max_left _ _)
  have grow (j : ℕ) : j + 1 ≤ b ^ j :=
    (Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left hb j)
  have hd : M + 2 ≤ d := le_max_right _ _
  have := grow (d - 1)
  exact ⟨W, by omega, hnW, hk⟩

/-- For fixed scale and exponent, sufficiently large digit windows contain a fresh prime power. -/
def Placement (b : ℕ) : Prop :=
  ∀ B e : ℕ, 0 < B → 0 < e → ∀ᶠ d : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ B.Coprime q ∧ b ^ (d - 1) ≤ B * q ^ e ∧ B * q ^ e < b ^ d

theorem eventual_digits_of_alloc {b n k : ℕ} (place : Placement b) (h : Alloc n k) :
    ∀ᶠ d : ℕ in atTop, AtDigits b n k d := by
  obtain ⟨B, e, hB, he, hd, hk⟩ := h
  filter_upwards [place B e hB he] with d hw
  obtain ⟨q, hq, hcop, hl, hu⟩ := hw
  refine ⟨_, dvd_mul_of_dvd_left hd _, ?_, hl, hu⟩
  rw [(hcop.pow_right e).card_divisors_mul, card_prime_pow hq, hk]

theorem alloc_iff_eventual_digits_of_placement (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n)
    (place : Placement b) : Alloc n k ↔ ∀ᶠ d : ℕ in atTop, AtDigits b n k d :=
  ⟨eventual_digits_of_alloc place, fun h => alloc_of_unbounded hn (unbounded_of_eventual_digits hb h)⟩

theorem alloc_iff_unbounded_of_placement (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n)
    (place : Placement b) : Alloc n k ↔ Unbounded n k :=
  ⟨fun h => unbounded_of_eventual_digits hb (eventual_digits_of_alloc place h), alloc_of_unbounded hn⟩

theorem unbounded_iff_eventual_digits_of_placement (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n)
    (place : Placement b) : Unbounded n k ↔ ∀ᶠ d : ℕ in atTop, AtDigits b n k d :=
  (alloc_iff_unbounded_of_placement b n k hb hn place).symm.trans
    (alloc_iff_eventual_digits_of_placement b n k hb hn place)

end DivisorSpectrum

#print axioms DivisorSpectrum.supported_dvd_power
#print axioms DivisorSpectrum.alloc_of_witness_not_dvd
#print axioms DivisorSpectrum.alloc_iff_eventual_digits_of_placement
#print axioms DivisorSpectrum.alloc_iff_unbounded_of_placement
#print axioms DivisorSpectrum.unbounded_iff_eventual_digits_of_placement
