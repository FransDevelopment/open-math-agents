import DivisorSpectrum

namespace DivisorSpectrum

/-- A smallest admissible base has only primes from n. A prime power removed
from the base contributes its divisor count to the free exponent plus one. -/
theorem alloc_iff_bounded {n k : ℕ} (hn : 0 < n) : Alloc n k ↔
    ∃ B e : ℕ, 0 < B ∧ 0 < e ∧ e < k ∧ n ∣ B ∧ B ∣ n ^ (k - 1) ∧
      B.divisors.card * (e + 1) = k := by
  classical
  constructor
  · intro h
    let P (B : ℕ) := ∃ e : ℕ, 0 < B ∧ 0 < e ∧ n ∣ B ∧ B.divisors.card * (e + 1) = k
    have hex : ∃ B, P B := h
    let B := Nat.find hex
    obtain ⟨e, hB, he, hnB, hcount⟩ := (show P B from Nat.find_spec hex)
    have hsupport : ∀ q ∈ B.primeFactors, q ∣ n := by
      intro q hq
      by_contra hqn
      obtain ⟨C, a, hC, ha, hnC, hlt, hτ⟩ := strip_prime hB hnB hq hqn
      let s := (a + 1) * (e + 1)
      have hs : 1 < s := by
        dsimp [s]
        nlinarith
      have hnew : P C := by
        refine ⟨s - 1, hC, by omega, hnC, ?_⟩
        have hs' : s - 1 + 1 = s := by omega
        rw [hs']
        change C.divisors.card * ((a + 1) * (e + 1)) = k
        rw [← Nat.mul_assoc, hτ, hcount]
      exact hlt.not_ge (Nat.find_min' hex hnew)
    have hτpos : 0 < B.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hB.ne'⟩
    have he' : e + 1 ≤ k := by
      have h := Nat.mul_le_mul_right (e + 1) (show 1 ≤ B.divisors.card from hτpos)
      simpa only [one_mul, hcount] using h
    have hτ : B.divisors.card ≤ k := by
      have h := Nat.mul_le_mul_left B.divisors.card (show 1 ≤ e + 1 by omega)
      simpa only [mul_one, hcount] using h
    exact ⟨B, e, hB, he, by omega, hnB,
      (supported_dvd_power hn hB rfl hsupport).trans (pow_dvd_pow n (by omega)), hcount⟩
  · rintro ⟨B, e, hB, he, _, hnB, _, hcount⟩
    exact ⟨B, e, hB, he, hnB, hcount⟩

/-- Executable finite certificate: tau(B) must be a proper divisor of k. -/
def allocationBases (n k : ℕ) : Finset ℕ :=
  (n ^ (k - 1)).divisors.filter fun B =>
    n ∣ B ∧ B.divisors.card ∣ k ∧ B.divisors.card < k

theorem alloc_iff_bases_nonempty {n k : ℕ} (hn : 0 < n) :
    Alloc n k ↔ (allocationBases n k).Nonempty := by
  constructor
  · intro h
    obtain ⟨B, e, hB, he, _, hnB, hd, hk⟩ := (alloc_iff_bounded hn).mp h
    refine ⟨B, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, (pow_pos hn _).ne'⟩,
      hnB, ⟨e + 1, hk.symm⟩, ?_⟩⟩
    have ht : 0 < B.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hB.ne'⟩
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < e + 1 by omega) ht
    simpa only [mul_one, hk] using h
  · rintro ⟨B, hB⟩
    obtain ⟨hmem, hnB, ⟨c, hc⟩, hlt⟩ := Finset.mem_filter.mp hB
    have hpos : 0 < B := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmem).1 (pow_pos hn _)
    have hc' : 1 < c := by
      by_contra! hsmall
      have hle := Nat.mul_le_mul_left B.divisors.card hsmall
      rw [mul_one] at hle
      omega
    refine ⟨B, c-1, hpos, by omega, hnB, ?_⟩
    rw [show c - 1 + 1 = c by omega, ← hc]

theorem no_allocation_four : ¬ Alloc 4 4 := by
  rw [alloc_iff_bases_nonempty (by decide : 0 < 4)]
  decide

theorem allocation_twelve : Alloc 12 12 :=
  ⟨12, 1, by decide, by decide, dvd_rfl, by decide⟩

end DivisorSpectrum

#print axioms DivisorSpectrum.alloc_iff_bounded
#print axioms DivisorSpectrum.alloc_iff_bases_nonempty
#print axioms DivisorSpectrum.no_allocation_four
#print axioms DivisorSpectrum.allocation_twelve
