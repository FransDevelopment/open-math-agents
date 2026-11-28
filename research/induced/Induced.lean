import Mathlib

namespace Induced
open Filter
open scoped Topology BigOperators

/-- Boundary integration by parts: f/√b is exactly the derivative of
2√b v. Here db/dt = -1 and h=√b. -/
theorem regular_side_moment (b h v dv : ℝ) (hp : h ≠ 0) (hb : h^2=b) :
    (2*b*dv-v)/h = 2*(h*dv-v/(2*h)) := by
  subst b
  field_simp
  <;> ring

/-- The positive gap between two distinct frequencies in the Gaussian
one-oscillator purity determinant. -/
theorem frequency_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x/y+y/x-2 := by
  have eq : x/y+y/x-2 = (x-y)^2/(x*y) := by field_simp; ring
  rw [eq]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos hx hy)

/-- In the endpoint expansion the resonant two-quantum term cannot
cancel the nonresonant endpoint at a positive cut. -/
theorem pair_floor (R T : ℝ) (ht : 0 ≤ T) (hr : T ≤ R) (u : ℂ) (hu : ‖u‖=1) :
    2*T ≤ ‖((R-T : ℝ) : ℂ)*u-((R+T : ℝ) : ℂ)‖ := by
  have h := norm_sub_norm_le (((R+T : ℝ) : ℂ)) (((R-T : ℝ) : ℂ)*u)
  rw [norm_sub_rev, norm_mul, hu, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R+T),
    abs_of_nonneg (by linarith : 0 ≤ R-T)] at h
  linarith

/-- The non-product Weyl limit excludes even states unrelated to the
vacuum, once the corresponding limits have been proved by normality. -/
theorem no_product (a b joint : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hj : Tendsto joint atTop (𝓝 1)) :
    ¬ ∀ n, joint n = a n*b n := by
  intro he
  have hz : Tendsto joint atTop (𝓝 0) := by
    rw [show joint = (fun n => a n*b n) from funext he]
    simpa using ha.mul hb
  exact one_ne_zero (tendsto_nhds_unique hj hz)

/-- Cauchy--Schwarz interpolation for finitely many real spectral
coefficients. Choosing y_m=x_m/Ω_m gives the collar estimate. -/
theorem spectral_interpolation {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i)^2 ≤ (∑ i ∈ s, (x i)^2)*(∑ i ∈ s, (y i)^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s x y

/-- Centered Gaussian oscillator with inverse purity p>1 has maximum
ray probability 2/(1+p), strictly between zero and one. -/
theorem side_ray_weight (p : ℝ) (h : 1 < p) : 0 < 2/(1+p) ∧ 2/(1+p) < 1 := by
  constructor
  · positivity
  · apply (div_lt_one (by linarith)).2
    linarith

/-- Pulling a proper side-ray projection back through an onto joint
propagator cannot be norm preserving on the entire incoming space. -/
theorem postselection_proper {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : X → Y) (K : Y → Z) (hs : Function.Surjective U)
    (hn : ∀ x, ‖U x‖ = ‖x‖) (w : Y) (hw : w ≠ 0) (hk : K w = 0) :
    ∃ x, x ≠ 0 ∧ K (U x) = 0 := by
  obtain ⟨x,hx⟩ := hs w
  refine ⟨x,?_,hx ▸ hk⟩
  intro h
  have H := hn x
  rw [hx,h,norm_zero,norm_eq_zero] at H
  exact hw H

/-- The local propagation of projection error only needs contractions. -/
theorem one_cut {E : Type*} [NormedAddCommGroup E] (U P : E → E)
    (hU : ∀ x y, ‖U x-U y‖ ≤ ‖x-y‖) (hP : ∀ x y, ‖P x-P y‖ ≤ ‖x-y‖)
    (x y : E) : ‖U x-U (P y)‖ ≤ ‖x-P x‖ + ‖x-y‖ := by
  calc
    ‖U x-U (P y)‖ ≤ ‖x-P y‖ := hU _ _
    _ ≤ ‖x-P x‖ + ‖P x-P y‖ := norm_sub_le _ _ _
    _ ≤ _ := add_le_add_left (hP _ _) _

theorem cuts_total (err omitted : ℕ → ℝ) (h0 : err 0 = 0)
    (h : ∀ n, err (n+1) ≤ err n+omitted n) (m : ℕ) :
    err m ≤ ∑ n ∈ Finset.range m, omitted n := by
  induction m with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ]; exact (h n).trans (add_le_add_right ih _)

end Induced
#print axioms Induced.regular_side_moment
#print axioms Induced.frequency_gap
#print axioms Induced.pair_floor
#print axioms Induced.no_product
#print axioms Induced.spectral_interpolation
#print axioms Induced.side_ray_weight
#print axioms Induced.postselection_proper
#print axioms Induced.one_cut
#print axioms Induced.cuts_total
