import Mathlib

/-! Einstein–Rosen on-shell action with a final spacelike cut on an ingoing
affine null surface. The accompanying note specifies the classical reduction,
quantization prescription, mode covariance and large-mode Bessel input. -/
namespace CutAction
noncomputable section
open MeasureTheory

/-- Future-cap GHY plus joint evaluated on the same classical solution.
The fixed earlier part cancels in the difference. -/
def endpoint (b η cap cap₀ : ℝ) := -2*(cap-cap₀)+2*b*η

theorem stationary_ghy (w wp c s : ℝ) :
    (-w*s)*(wp*c) + (w*c)*(wp*s) = 0 := by ring

theorem round_quadrature (w v c s : ℝ) (h : c^2+s^2=1) :
    (-w*s + v*c)^2+(w*c + v*s)^2=w^2+v^2 := by
  linear_combination (w^2+v^2)*h

theorem endpoint_shift (b η k cap cap₀ : ℝ) :
    endpoint b (η+k) cap cap₀ - endpoint b η cap cap₀ = 2*b*k := by
  unfold endpoint
  ring

theorem paired_charge_shift (η k : ℝ) :
    (1-2*(η+k))-(1-2*η) = -2*k := by ring

/-- With x=ωr, u=J₀(x), v=J₁(x), use the two first-order recurrences.
This checks the radial derivative and its sign without Bessel asymptotics. -/
theorem bessel_density_derivative (ω r : ℝ) (hr : 0 < r) (u v : ℝ → ℝ)
    (hu : HasDerivAt u (-ω*v r) r) (hv : HasDerivAt v (ω*u r-v r/r) r) :
    HasDerivAt (fun t => u t ^ 2 + v t ^ 2) (-2 * v r^2/r) r := by
  convert (hu.pow 2).add (hv.pow 2) using 1 <;> try rfl
  all_goals field_simp
  all_goals ring

/-- Primitive for integrating the squared characteristic derivative. -/
def primitive (ω : ℝ) (u v : ℝ → ℝ) (r : ℝ) :=
  r^2*(u r^2+v r^2)-(r/ω)*u r*v r

theorem primitive_derivative (ω r : ℝ) (hω : 0 < ω) (hr : 0 < r) (u v : ℝ → ℝ)
    (hu : HasDerivAt u (-ω*v r) r) (hv : HasDerivAt v (ω*u r-v r/r) r) :
    HasDerivAt (primitive ω u v) (r*(u r^2+v r^2)) r := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 r := hasDerivAt_id r
  have hd := ((hx.pow 2).mul (bessel_density_derivative ω r hr u v hu hv)).sub
    ((((hx.div_const ω).mul hu).mul hv))
  convert hd using 1 <;> try rfl
  all_goals try simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  all_goals field_simp
  all_goals ring

theorem definite_flux (b R : ℝ) (F density : ℝ → ℝ)
    (hd : ∀ x ∈ Set.uIcc b R, HasDerivAt F (density x) x)
    (hi : IntervalIntegrable density volume b R) :
    (∫ x in b..R, density x) = F R - F b :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

theorem mode_endpoint (b R ω j fluxAtB : ℝ) (hR : R ≠ 0) (hj : j ≠ 0) :
    2*b*(ω/(4*R^2*j^2))*(R^2*j^2-fluxAtB) =
    b*ω/2*(1-fluxAtB/(R^2*j^2)) := by
  field_simp
  ring

/-- L = ∂T ψ−∂r ψ, M = ∫ r ψ_T dr, b' = −1 and M' = −bL by
the radial wave equation. This is the full action's linear derivative. -/
theorem linear_endpoint_rate (b L ψ : ℝ) : 2*(-b*L - ψ + b*L) = -2*ψ := by ring

theorem endpoint_mean_lower (b R T flux sumω : ℝ) (hb : 0 ≤ b)
    (h : (T*(2*R-T)/2)*(sumω/(4*R^2)) ≤ flux) :
    b*T*(2*R-T)*sumω/(4*R^2) ≤ 2*b*flux := by
  calc
    _ = (2*b)*((T*(2*R-T)/2)*(sumω/(4*R^2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem radial_volume (R T : ℝ) : (R^2-(R-T)^2)/2=T*(2*R-T)/2 := by ring

theorem cap_action_rate (b η L interiorK capRate : ℝ)
    (h : capRate = -2*interiorK + b^2*L^2+b*L) :
    -2*capRate -2*η + 2*b*(b*L^2+L) = 4*interiorK -2*η := by
  rw [h]
  ring

/-- Subtracting a multiple of vacuum changes only its component. The
one-particle and higher-sector squared norms enter with positive signs. -/
theorem scalar_subtraction (vacuum offset one higher : ℝ) (hh : 0 ≤ higher) :
    one ≤ (vacuum-offset)^2+one+higher := by nlinarith [sq_nonneg (vacuum-offset)]

/-- For ωⱼ no larger than a linear function of j, a lower bound on
ωⱼ|cⱼ|² supplies the harmonic lower tail term by term. -/
theorem harmonic_lower (e ω C k n : ℝ) (hω : 0 < ω) (hC : 0 < C) (hn : 0 < n)
    (hk : 0 ≤ k) (hlin : ω ≤ C*n) (hmode : k ≤ ω*e) :
    k/(C*n) ≤ e := by
  have he : 0 ≤ e := by by_contra! h; nlinarith [mul_neg_of_pos_of_neg hω h]
  apply (div_le_iff₀ (mul_pos hC hn)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hlin) he]

theorem finite_projection_lower (n : ℕ) (energies bound : ℕ → ℝ)
    (h : ∀ j < n, bound j ≤ energies j) :
    (∑ j ∈ Finset.range n, bound j) ≤ ∑ j ∈ Finset.range n, energies j :=
  Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))

/-- The positive-radius envelope decreases. The positivity restriction keeps
the singular coefficient of the Bessel recurrence away from the axis. -/
theorem envelope_antitone (ω : ℝ) (u v : ℝ → ℝ)
    (hu : ∀ r > 0, HasDerivAt u (-ω*v r) r)
    (hv : ∀ r > 0, HasDerivAt v (ω*u r-v r/r) r) :
    AntitoneOn (fun r => u r^2+v r^2) (Set.Ioi (0 : ℝ)) := by
  have hd (r : ℝ) (hr : 0 < r) := bessel_density_derivative ω r hr u v (hu r hr) (hv r hr)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
  · exact fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hpos : 0 < r := interior_subset hr
    rw [(hd r hpos).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (v r)]) hpos.le

/-- The modal variance lower bound integrates over the retained radial
interval. This compares the continuum integrals before evaluating their
primitive or taking any mode cutoff limit. -/
theorem integrated_floor (b R : ℝ) (hb : 0 < b) (hR : b ≤ R) (F : ℝ → ℝ)
    (hF : AntitoneOn F (Set.Ioi (0 : ℝ)))
    (hi : IntervalIntegrable (fun r => r*F r) volume b R) :
    (∫ r in b..R, r*F R) ≤ ∫ r in b..R, r*F r := by
  apply intervalIntegral.integral_mono_on hR
    ((continuous_id.mul continuous_const).intervalIntegrable ..) hi
  intro r hr
  have hp : 0 < r := lt_of_lt_of_le hb hr.1
  exact mul_le_mul_of_nonneg_left (hF hp (lt_of_lt_of_le hb hR) hr.2) hp.le

/-- A positive harmonic lower tail forces even the scalar-subtracted
squared norms to escape to infinity. B absorbs finitely many low modes. -/
theorem divergent_after_subtraction (s : ℕ → ℝ) (k B : ℝ) (hk : 0 < k)
    (hs : ∀ n, k*(∑ j ∈ Finset.range n, (1/((j : ℝ)+1) : ℝ))-B ≤ s n) :
    Filter.Tendsto s Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro y
  have h := Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop ((y+B)/k)
  filter_upwards [h] with n hn
  have hbound := (div_le_iff₀ hk).mp hn
  have hsn := hs n
  linarith


end
end CutAction
