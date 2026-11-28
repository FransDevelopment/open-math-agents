import Mathlib

namespace CapBessel

/-- Coefficients before the alternating sign in the normalized Bessel series.
The argument s is the square of the Bessel argument. -/
noncomputable def coeff (j : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff j s k * (s/4 / (((k:ℝ)+1)*((k:ℝ)+1+j)))

noncomputable def profile (j : ℕ) (s : ℝ) : ℝ := ∑' k : ℕ, (-1:ℝ)^k * coeff j s k

end CapBessel
