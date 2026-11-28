import Mathlib

namespace CutMatching
open Filter
open scoped Topology BigOperators

/-- Green's boundary identity for the first incoming mode has denominator
freq²−ω². Every output frequency on the smaller disk exceeds this ω. -/
theorem overlap_lower (h freq ω : ℝ) (hh : 0 ≤ h) (hω : 0 ≤ ω) (hlt : ω < freq) :
    h/freq ≤ h*freq/(freq^2-ω^2) := by
  have hl : 0 < freq := lt_of_le_of_lt hω hlt
  have hp : 0 < freq^2-ω^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < freq+ω)]
  apply (div_le_div_iff₀ hl hp).2
  nlinarith [mul_nonneg hh (sq_nonneg ω)]

/-- With a constant position lift the leading boundary pole cancels. The
conjugate bulk momentum in this particular comparison remains unlifted. -/
theorem lifted_overlap (h freq ω : ℝ) (hl : freq ≠ 0) (hd : freq^2-ω^2 ≠ 0) :
    h*freq/(freq^2-ω^2) - h/freq = h*ω^2/(freq*(freq^2-ω^2)) := by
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

/-- If u⁴ is the harmonic sum, rescaling the disk observable by u⁻³
shrinks the reference variance and leaves at least k*u of input response. -/
theorem separating_scale (u k response : ℝ) (hu : 0 < u) (hr : k*u^4 ≤ response) :
    (u^4/2)/(u^3)^2 = 1/(2*u^2) ∧ k*u ≤ response/u^3 := by
  constructor
  · field_simp
    <;> ring
  · apply (le_div_iff₀ (pow_pos hu 3)).2
    nlinarith

/-- A sequence of contractive tests which vanishes on an approximating
set vanishes on all vectors. In the application d is the coherent span,
and A_n is the spectral projection for the interval [-1,1]. -/
theorem extend_on_dense {E : Type*} [NormedAddCommGroup E]
    (A : ℕ → E → E) (d : Set E)
    (happrox : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ y ∈ d, ‖x-y‖ < ε)
    (hcontract : ∀ n x y, ‖A n x - A n y‖ ≤ ‖x-y‖)
    (htest : ∀ y ∈ d, Tendsto (fun n => A n y) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => A n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨y,hyd,hxy⟩ := happrox x (ε/2) (by linarith)
  have hy := Metric.tendsto_nhds.1 (htest y hyd) (ε/2) (by linarith)
  filter_upwards [hy] with n hn
  simpa only [dist_zero_right] using
    (calc
      dist (A n x) 0 ≤ dist (A n x) (A n y) + dist (A n y) 0 := dist_triangle _ _ _
      _ < ε := by
        rw [dist_eq_norm (A n x) (A n y)]
        linarith [hcontract n x y])

/-- Split a vector at one spectral projection to bound the norm of a
second projection. The projections need not commute. -/
theorem retained_norm {E : Type*} [NormedAddCommGroup E]
    (P : E →+ E) (Epart : E → E) (δ : ℝ)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hout : ∀ v, ‖P (v - Epart v)‖ ≤ δ * ‖v‖) (v : E) :
    ‖P v‖ ≤ ‖Epart v‖ + δ * ‖v‖ := by
  calc
    ‖P v‖ = ‖P (Epart v) + P (v-Epart v)‖ := by
      rw [← map_add]; congr 2; abel
    _ ≤ ‖P (Epart v)‖ + ‖P (v-Epart v)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hP _) (hout _)

/-- Subtracting a multiple of the sharp trace cannot give a regular
fixed disk-mode field when its one-particle norm diverges. -/
theorem sharp_lift_diverges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ → E) (f : E) (g : ℝ) (hg : g ≠ 0)
    (hr : Tendsto (fun n => ‖r n‖) atTop atTop) :
    Tendsto (fun n => ‖f - g • r n‖) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have ht := tendsto_atTop.1 hr ((a+‖f‖)/‖g‖)
  filter_upwards [ht] with n hn
  have hm := (div_le_iff₀ hp).1 hn
  have H : ‖g • r n‖ ≤ ‖f - g • r n‖ + ‖f‖ := by
    have H' := norm_add_le (g • r n - f) f
    rw [sub_add_cancel, norm_sub_rev] at H'
    exact H'
  rw [norm_smul] at H
  linarith only [H, hm, mul_comm ‖g‖ ‖r n‖]

/-- A discontinuous trace on the dense test space survives some direction
invisible to every chosen regular linear edge variable. Use the joint
range of the finitely many variables as F, so L is onto. -/
theorem finite_corner_witness {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : D →L[ℝ] F) (hs : Function.Surjective L) (T : D →ₗ[ℝ] ℝ)
    (hunbounded : ¬ Continuous T) : ∃ e, L e = 0 ∧ T e ≠ 0 := by
  classical
  by_contra! h
  have descend : ∀ x y : D, L x = L y → T x = T y := by
    intro x y hxy
    have hz := h (x-y) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  let rep (v : F) : D := Classical.choose (hs v)
  have right (v : F) : L (rep v) = v := Classical.choose_spec (hs v)
  let B : F →ₗ[ℝ] ℝ :=
    { toFun := fun v => T (rep v)
      map_add' := by
        intro v w
        rw [← map_add]
        apply descend
        rw [right, map_add, right, right]
      map_smul' := by
        intro c v
        change T (rep (c • v)) = c • T (rep v)
        rw [← map_smul]
        apply descend
        rw [right, map_smul, right] }
  apply hunbounded
  have heq : (fun x => B (L x)) = (fun x => T x) := by
    funext x
    exact descend _ _ (right _)
  rw [← heq]
  exact B.continuous_of_finiteDimensional.comp L.continuous

end CutMatching

#print axioms CutMatching.overlap_lower
#print axioms CutMatching.lifted_overlap
#print axioms CutMatching.conditioning_floor
#print axioms CutMatching.variance_ratio
#print axioms CutMatching.fidelity_upper
#print axioms CutMatching.retention_vanishes
#print axioms CutMatching.harmonic_growth
#print axioms CutMatching.separating_scale
#print axioms CutMatching.extend_on_dense
#print axioms CutMatching.retained_norm
#print axioms CutMatching.sharp_lift_diverges
#print axioms CutMatching.finite_corner_witness
