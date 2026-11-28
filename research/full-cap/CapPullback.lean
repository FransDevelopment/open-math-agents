import Mathlib

namespace CapPullback
open MeasureTheory

/-- Ricci scalar density of the two-dimensional conformal base with
one-dimensional fibers U=ψ and V=log r−ψ, after substitution of their
derivatives into the warped curvature formula. -/
theorem ricci_split (r stt srr pt pr : ℝ) (hr : r ≠ 0) :
    2*r*(stt-srr) + 2*r/r^2 -
      2*r*((-pt^2+pr^2) + (-(-pt)^2+(1/r-pr)^2) + (-pt*(-pt)+pr*(1/r-pr))) =
    2*r*(pt^2-pr^2)+2*r*(stt-srr)+2*pr := by
  field_simp [hr]
  <;> ring

/-- Moving bulk divergence and joint derivative after the GHY cancellation.
Here ds is the derivative of σ along the ingoing null rim. -/
theorem rim_joint (b ds gamma eta : ℝ) :
    2*(b*ds+gamma) + 2*((-1)*eta+b*(-ds)) = 2*(gamma-eta) := by ring

theorem constraint_rate (K V eta : ℝ) :
    2*(K-V) + 2*((K+V)-eta) = 4*K-2*eta := by ring

/-- Fixed-label differentiation of the full on-shell rate at zero amplitude.
The coefficient u is the variation of η; both kinetic integrals start at
quadratic order. -/
theorem linear_rate (K E u : ℝ) :
    HasDerivAt (fun a : ℝ => 4*a^2*K-2*(a^2*E+a*u)) (-2*u) 0 := by
  have hpow : HasDerivAt (fun a : ℝ => a^2) 0 0 := by simpa using (hasDerivAt_pow 2 (0:ℝ))
  have hlin := (hasDerivAt_id (0:ℝ)).mul_const u
  have hd : 4*(0:ℝ)*K-2*(0*E+1*u) = -2*u := by ring
  rw [← hd]
  exact (((hpow.const_mul 4).mul_const K).sub (((hpow.mul_const E).add hlin).const_mul 2))

/-- A real incoming mode has positive history trace under the first-root
condition. Its two endpoint rim values can both be zero. -/
theorem history_positive (w : ℝ → ℝ) (T ω : ℝ) (hT : 0 < T) (hω : 0 < ω)
    (hπ : ω*T ≤ Real.pi) (hw : ∀ s ∈ Set.Ioo 0 T, 0 < w s)
    (hi : IntervalIntegrable (fun s => w s * Real.sin (ω*(T-s))) volume 0 T) :
    0 < ∫ s in (0:ℝ)..T, w s * Real.sin (ω*(T-s)) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ hT
  intro s hs
  apply mul_pos (hw s hs) (Real.sin_pos_of_pos_of_lt_pi _ _)
  · exact mul_pos hω (sub_pos.mpr hs.2)
  · exact (mul_lt_mul_of_pos_left (by linarith [hs.1] : T-s < T) hω).trans_le hπ

theorem no_endpoint_rim_primitive (u : ℝ → ℝ) (T : ℝ)
    (h0 : u 0 = 0) (hT : u T = 0) (hwork : 0 < ∫ s in (0:ℝ)..T, u s) :
    ¬ ∃ F : ℝ → ℝ → ℝ, F 0 0 = 0 ∧ F (u 0) (u T) = -2*(∫ s in (0:ℝ)..T, u s) := by
  rintro ⟨F, hF, hw⟩
  rw [h0, hT, hF] at hw
  linarith

/-- The completed Hamilton–Jacobi chart. An endpoint gauge shift g changes
the primitive and moving-embedding action by equal amounts. -/
theorem solution_chart (H velocity dS dχ gauge : ℝ) (hPC : velocity-H = dS)
    (hχ : dχ = dS+gauge) : H-velocity+dχ = gauge := by linarith

end CapPullback
#print axioms CapPullback.ricci_split
#print axioms CapPullback.rim_joint
#print axioms CapPullback.constraint_rate
#print axioms CapPullback.linear_rate
#print axioms CapPullback.history_positive
#print axioms CapPullback.no_endpoint_rim_primitive
#print axioms CapPullback.solution_chart
