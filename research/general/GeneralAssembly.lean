import PrimeNumberTheoremAnd.MediumPNT
import FiniteSpectrum
import PrimePlacement

namespace DivisorSpectrum

/-- For any fixed modulus, divisor count, and radix, a single available
prime-power slot is equivalent to realizing every sufficiently large length. -/
theorem radix_spectrum (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n) :
    Alloc n k ↔ ∀ᶠ d : ℕ in Filter.atTop, AtDigits b n k d :=
  alloc_iff_eventual_digits_of_placement b n k hb hn
    (PrimePlacement.of_theta (DusartEventual.theta_eventually MediumPNT) b · · hb)

/-- Unboundedness already forces eventual coverage of every digit length. -/
theorem unbounded_iff_radix_spectrum (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n) :
    Unbounded n k ↔ ∀ᶠ d : ℕ in Filter.atTop, AtDigits b n k d :=
  unbounded_iff_eventual_digits_of_placement b n k hb hn
    (PrimePlacement.of_theta (DusartEventual.theta_eventually MediumPNT) b · · hb)

/-- A finite predicate decides digit-length coverage without knowing the analytic cutoff. -/
theorem finite_radix_criterion (b n k : ℕ) (hb : 2 ≤ b) (hn : 0 < n) :
    (allocationBases n k).Nonempty ↔ ∀ᶠ d : ℕ in Filter.atTop, AtDigits b n k d :=
  (alloc_iff_bases_nonempty hn).symm.trans (radix_spectrum b n k hb hn)

end DivisorSpectrum
#print axioms DivisorSpectrum.radix_spectrum
#print axioms DivisorSpectrum.unbounded_iff_radix_spectrum
#print axioms DivisorSpectrum.finite_radix_criterion
