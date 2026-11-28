import Mathlib

namespace Transverse
open MeasureTheory

/-- Both derivatives needed when restricting the composed field to either
a time coordinate line or a radial coordinate line. -/
theorem sinh_curve_jet (f v : ℝ → ℝ) (x a : ℝ)
    (hf : HasDerivAt f (v x) x) (hv : HasDerivAt v a x) :
    HasDerivAt (fun y => Real.sinh (2*f y)) (2*Real.cosh (2*f x)*v x) x ∧
    HasDerivAt (fun y => 2*Real.cosh (2*f y)*v y)
      (4*Real.sinh (2*f x)*(v x)^2 + 2*Real.cosh (2*f x)*a) x := by
  have h := hf.const_mul 2
  constructor
  · rw [show 2*Real.cosh (2*f x)*v x = Real.cosh (2*f x)*(2*v x) by ring]
    exact h.sinh
  · rw [show 4*Real.sinh (2*f x)*(v x)^2 + 2*Real.cosh (2*f x)*a =
          (2*(Real.sinh (2*f x)*(2*v x)))*v x + (2*Real.cosh (2*f x))*a by ring]
    exact (h.cosh.const_mul 2).mul hv

/-- Insert the two jets into the radial wave operator. At the axis the
regular radial extension is taken separately; the physical use is r>0. -/
theorem jacobi_solution (p pt pr ptt prr r : ℝ)
    (hbg : ptt-prr-pr/r=0) :
    (4*Real.sinh (2*p)*pt^2 + 2*Real.cosh (2*p)*ptt) -
    (4*Real.sinh (2*p)*pr^2 + 2*Real.cosh (2*p)*prr) -
    (2*Real.cosh (2*p)*pr)/r = 4*(pt^2-pr^2)*Real.sinh (2*p) := by
  linear_combination 2*Real.cosh (2*p)*hbg

theorem sinh_strict_scaling (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc1 : c < 1) :
    Real.sinh (c*x) < c*Real.sinh x := by
  have hconv : StrictConvexOn ℝ (Set.Ici (0:ℝ)) Real.sinh := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici _) Real.continuous_sinh.continuousOn
    intro y hy
    rw [interior_Ici] at hy
    change 0 < deriv (deriv Real.sinh) y
    rw [Real.deriv_sinh, Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr hy
  have h : Real.sinh (c • x + (1-c) • (0:ℝ)) <
      c • Real.sinh x + (1-c) • Real.sinh 0 :=
    hconv.2 hx.le (show (0:ℝ) ∈ Set.Ici 0 by simp) hx.ne' hc (by linarith) (by ring)
  simpa [smul_eq_mul] using h

/-- When w is the positive first Dirichlet radial eigenfunction and c the
cosine at the chosen cut, the full-cavity first-mode projection differs
strictly from free transport of the same initial Jacobi datum. -/
theorem projected_gap (R c : ℝ) (w : ℝ → ℝ) (hR : 0 < R)
    (hc : 0 < c) (hc1 : c < 1) (hw : ∀ r ∈ Set.Ioo 0 R, 0 < w r)
    (hi : IntervalIntegrable
      (fun r => r*w r*(c*Real.sinh (2*w r)-Real.sinh (c*(2*w r)))) volume 0 R) :
    0 < ∫ r in (0:ℝ)..R, r*w r*(c*Real.sinh (2*w r)-Real.sinh (c*(2*w r))) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ hR
  intro r hr
  have h := hw r hr
  exact mul_pos (mul_pos hr.1 h) (sub_pos.mpr (sinh_strict_scaling _ _ (by linarith) hc hc1))

/-- Conjugate the metric cross-polarization equation by a=r exp(-2ψ) w.
Here k=1/r; the four bracketed expressions are the normalized derivatives
a_tt, a_rr, a_r and a_t on an interior radial coordinate line. -/
theorem metric_conjugation (k pt pr ptt prr w wt wr wtt wrr : ℝ)
    (hbg : ptt-prr-k*pr=0) :
    (wtt-4*pt*wt+(4*pt^2-2*ptt)*w)
      - (wrr+2*(k-2*pr)*wr+((k-2*pr)^2-k^2-2*prr)*w)
      + (k-4*pr)*(wr+(k-2*pr)*w) + 4*pt*(wt-2*pt*w) =
      wtt-wrr-k*wr+k^2*w-(4*(pt^2-pr^2)+4*k*pr)*w := by
  linear_combination (-2*w)*hbg

/-- The stream potential a_t=2rψ_r, a_r=2rψ_t solves the linearized
metric cross-polarization equation, including its gradient coupling. -/
theorem stream_metric_mode (r pt pr ptr : ℝ) (hr : r ≠ 0) :
    2*r*ptr-(2*pt+2*r*ptr)+(2*r*pt)/r =
      4*(pr*(2*r*pt)-pt*(2*r*pr)) := by
  field_simp [hr]
  <;> ring

/-- The centered slope of -2 E(r) J₁(ωr) sin(ωt), with the regular
Bessel data J₁(0)=0 and J₁'(0)=1/2. The derivative of E is immaterial. -/
theorem axis_metric_slope (E J : ℝ → ℝ) (d ω sn : ℝ)
    (hE : HasDerivAt E d 0) (hJ : HasDerivAt J (ω/2) 0) (hz : J 0 = 0) :
    HasDerivAt (fun r => (-2)*E r*J r*sn) (-ω*E 0*sn) 0 := by
  have hd : (((-2)*d)*J 0 + ((-2)*E 0)*(ω/2))*sn = -ω*E 0*sn := by
    rw [hz]
    ring
  rw [← hd]
  exact (((hE.const_mul (-2)).mul hJ).mul_const sn)

/-- Squared Hilbert–Schmidt pairing bound for the mode cutoff.
Set p i = 1/ωᵢ. The row and column estimates represent the operator
bound for multiplication by the regular Jacobi potential. -/
theorem finite_pairing {ι : Type*} (s : Finset ι) (V : ι → ι → ℝ) (p : ι → ℝ) (M : ℝ)
    (hr : ∀ i ∈ s, (∑ j ∈ s, (V i j)^2) ≤ M^2)
    (hc : ∀ j ∈ s, (∑ i ∈ s, (V i j)^2) ≤ M^2) :
    (∑ i ∈ s, ∑ j ∈ s, (V i j)^2 * p i * p j) ≤ M^2 * (∑ i ∈ s, (p i)^2) := by
  have rows (B : ι → ι → ℝ) (hb : ∀ i ∈ s, (∑ j ∈ s, (B i j)^2) ≤ M^2) :
      (∑ i ∈ s, ∑ j ∈ s, (p i)^2 * (B i j)^2) ≤ M^2 * (∑ i ∈ s, (p i)^2) := by
    calc
      _ = ∑ i ∈ s, (p i)^2 * (∑ j ∈ s, (B i j)^2) := by simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, (p i)^2 * M^2 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _))
      _ = _ := by rw [← Finset.sum_mul]; ring
  have swap : (∑ i ∈ s, ∑ j ∈ s, (p j)^2*(V i j)^2) =
      ∑ j ∈ s, ∑ i ∈ s, (p j)^2*(V i j)^2 := Finset.sum_comm
  have htwo : 2*(∑ i ∈ s, ∑ j ∈ s, (V i j)^2 * p i * p j) ≤
      (∑ i ∈ s, ∑ j ∈ s, (p i)^2*(V i j)^2) + (∑ i ∈ s, ∑ j ∈ s, (p j)^2*(V i j)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [mul_nonneg (sq_nonneg (V i j)) (sq_nonneg (p i-p j))]
  rw [swap] at htwo
  linarith only [htwo, rows V hr, rows (fun i j => V j i) hc]

/-- The metric quadratic action after a=r exp(-2ψ)w differs from the
regular Jacobi action by this time and radial divergence. These terms
must also be integrated at a moving endpoint. -/
theorem action_divergence (r pt pr ptt prr w wt wr : ℝ) (hr : 0 < r)
    (hbg : ptt-prr=pr/r) :
    r/2*((wt-2*pt*w)^2-(wr+(1/r-2*pr)*w)^2) =
      r/2*(wt^2-wr^2+(4*(pt^2-pr^2)+4*pr/r-1/r^2)*w^2) +
      (-r*ptt*w^2-2*r*pt*w*wt+(pr+r*prr)*w^2+2*(r*pr-1/2)*w*wr) := by
  rw [show ptt=prr+pr/r by linarith]
  field_simp [hr.ne']
  <;> ring

end Transverse
#print axioms Transverse.sinh_curve_jet
#print axioms Transverse.jacobi_solution
#print axioms Transverse.sinh_strict_scaling
#print axioms Transverse.projected_gap
#print axioms Transverse.metric_conjugation
#print axioms Transverse.stream_metric_mode
#print axioms Transverse.axis_metric_slope
#print axioms Transverse.finite_pairing
#print axioms Transverse.action_divergence
