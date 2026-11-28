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
    _ ≤ ‖x-P x‖ + ‖P x-P y‖ := by simpa only [dist_eq_norm] using dist_triangle x (P x) (P y)
    _ ≤ _ := add_le_add le_rfl (hP _ _)

theorem cuts_total (err omitted : ℕ → ℝ) (h0 : err 0 = 0)
    (h : ∀ n, err (n+1) ≤ err n+omitted n) (m : ℕ) :
    err m ≤ ∑ n ∈ Finset.range m, omitted n := by
  induction m with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ]; exact (h n).trans (add_le_add ih le_rfl)

/-- After removing the first frequency, imaginary-time evolution damps
each remaining term. Summability allows the limit through the series. -/
theorem laplace_tail (a q : ℕ → ℂ) (ha : Summable (fun k => ‖a k‖))
    (hq : ∀ k, ‖q k‖ < 1) :
    Tendsto (fun t : ℕ => ∑' k, a k * q k ^ t) atTop (𝓝 0) := by
  have lim : Tendsto (fun t : ℕ => ∑' k, a k * q k ^ t) atTop
      (𝓝 (∑' _k : ℕ, (0:ℂ))) := by
    apply tendsto_tsum_of_dominated_convergence
      (f := fun (t k : ℕ) => a k * q k ^ t) (g := fun _ : ℕ => (0 : ℂ)) ha
    · intro k
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hq k)).const_mul (a k)
    · apply Filter.Eventually.of_forall
      intro t k
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hq k).le)
  simpa using lim

/-- For full and regulated unitary images, the exact missing datum is
one real mixed matrix element per vector of a dense spanning set. -/
theorem overlap_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (hn : ‖x‖=‖y‖) :
    ‖x-y‖^2 = 2*(‖y‖^2-RCLike.re (inner ℂ x y)) := by
  rw [@norm_sub_sq ℂ,hn]
  ring

/-- The log width of any fixed positive metric interval is invariant
under deterministic multiplicative normalization at the cutoff. -/
theorem metric_log_window (a d c : ℝ) (ha : 0<a) (hd : 0<d) (hc : 0<c) :
    Real.log (d/c)/2-Real.log (a/c)/2 = Real.log (d/a)/2 := by
  rw [Real.log_div hd.ne' hc.ne', Real.log_div ha.ne' hc.ne', Real.log_div hd.ne' ha.ne']
  ring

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
#print axioms Induced.laplace_tail
#print axioms Induced.overlap_defect
#print axioms Induced.metric_log_window
