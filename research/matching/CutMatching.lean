import Mathlib

namespace CutMatching
open Filter
open scoped Topology BigOperators

/-- Green's boundary identity for the first incoming mode has denominator
λ²−ω². Every output frequency on the smaller disk exceeds this ω. -/
theorem overlap_lower (h λ ω : ℝ) (hh : 0 ≤ h) (hω : 0 ≤ ω) (hlt : ω < λ) :
    h/λ ≤ h*λ/(λ^2-ω^2) := by
  have hl : 0 < λ := lt_of_le_of_lt hω hlt
  have hp : 0 < λ^2-ω^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < λ+ω)]
  apply (div_le_div_iff₀ hl hp).2
  nlinarith [mul_nonneg hh (sq_nonneg ω)]

/-- With a constant position lift the leading boundary pole cancels. The
conjugate bulk momentum in this particular comparison remains unlifted. -/
theorem lifted_overlap (h λ ω : ℝ) (hl : λ ≠ 0) (hd : λ^2-ω^2 ≠ 0) :
    h*λ/(λ^2-ω^2) - h/λ = h*ω^2/(λ*(λ^2-ω^2)) := by
  field_simp
  <;> ring

/-- The conditional Gaussian variance minimizes residual input variance
plus whitened observation noise. This bound holds for *every* estimator:
r and b are its residual and measured responses along a unit input. -/
theorem conditioning_floor (r b I noise residual : ℝ)
    (hi : 0 ≤ I) (hn : 0 ≤ noise) (hb : b^2 ≤ I*noise)
    (hr : r^2 ≤ residual) :
    (r+b)^2 ≤ (1+I)*(residual+noise) := by
  have hh : 0 ≤ (1+I)*(residual-r^2) := mul_nonneg (by linarith) (sub_nonneg.mpr hr)
  rcases hi.eq_or_lt with h | h
  · subst I
    have : b=0 := by nlinarith [sq_nonneg b]
    subst b
    nlinarith
  · have hid : I*((1+I)*(r^2+noise)-(r+b)^2) =
        (I*r-b)^2 + (1+I)*(I*noise-b^2) := by ring
    have hn' : 0 ≤ I*((1+I)*(r^2+noise)-(r+b)^2) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr hb))
    have hh' := (mul_nonneg_iff_of_pos_left h).1 hn'
    nlinarith

/-- The squared response of a tail quadrature divided by its independent
Dirichlet variance grows at least linearly in its harmonic sum S. -/
theorem variance_ratio (S k a I V : ℝ) (hs : 0 < S) (hk : 0 ≤ k)
    (hi : 0 ≤ I) (ha : k*S ≤ a) (hv : a^2 ≤ (1+I)*V) :
    2*k^2*S/(1+I) ≤ V/(S/2) := by
  have hn : (k*S)^2 ≤ a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ a+k*S by linarith [mul_nonneg hk hs.le])]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

/-- For a Gaussian quadrature variance multiple x² of the target vacuum,
the squared classical fidelity is at most 2/x, uniformly in the mean. -/
theorem fidelity_upper (x : ℝ) (hx : 0 < x) : 2*x/(1+x^2) ≤ 2/x := by
  apply (div_le_div_iff₀ (by positivity) hx).2
  nlinarith

/-- Applied to inverse standard-deviation ratios. The analytic inputs are
the Gaussian measurement bound and the divergent collective variance. -/
theorem retention_vanishes (p invRatio : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hbound : ∀ n, p n ≤ 2*invRatio n)
    (hzero : Tendsto invRatio atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  apply squeeze_zero hp hbound
  simpa using hzero.const_mul 2

/-- Removing a fixed prefix and multiplying a harmonic lower bound by a
strictly positive constant leaves an unbounded variance ratio. -/
theorem harmonic_growth (v : ℕ → ℝ) (c B : ℝ) (hc : 0 < c)
    (h : ∀ n, c * (∑ j ∈ Finset.range n, 1/((j:ℝ)+1)) - B ≤ v n) :
    Tendsto v atTop atTop := by
  apply tendsto_atTop.2
  intro y
  have ht := tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop ((y+B)/c)
  filter_upwards [ht] with n hn
  have hx := (div_le_iff₀ hc).1 hn
  linarith [h n]

end CutMatching

#print axioms CutMatching.overlap_lower
#print axioms CutMatching.lifted_overlap
#print axioms CutMatching.conditioning_floor
#print axioms CutMatching.variance_ratio
#print axioms CutMatching.fidelity_upper
#print axioms CutMatching.retention_vanishes
#print axioms CutMatching.harmonic_growth
