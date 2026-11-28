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
  have h := hconv.2 (x := x) hx.le (y := 0) (by simp) hx.ne'
    (a := c) (b := 1-c) hc (by linarith) (by ring)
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

end Transverse
#print axioms Transverse.sinh_curve_jet
#print axioms Transverse.jacobi_solution
#print axioms Transverse.sinh_strict_scaling
#print axioms Transverse.projected_gap
