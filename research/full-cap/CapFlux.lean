import Mathlib

namespace CapFlux
open Filter
open scoped Topology

/-- The regular time-dependent oscillator rotation preserves its two-form.
The shrinking disk multiplies the result by its radial mode weight. -/
theorem disk_wronskian (c s ω G : ℝ) (hω : ω ≠ 0) (htrig : c^2+s^2=1) :
    G*(c*c-(s/ω)*(-ω*s)) = G := by
  have h : c*c-(s/ω)*(-ω*s) = 1 := by
    field_simp [hω]
    nlinarith [congrArg (fun t : ℝ => ω*t) htrig]
  rw [h,mul_one]

/-- On fixed incoming labels, an exact corner variation contributes a symmetric
Hessian and cannot repair the deficit in the pulled-back two-form. -/
theorem flux_required (full disk Fpq Fqp nullFlux : ℝ) (hfull : 0 < full)
    (hloss : disk < full) (hexact : Fpq = Fqp)
    (hcanonical : disk/full + Fpq-Fqp + nullFlux = 1) :
    nullFlux = (full-disk)/full ∧ 0 < nullFlux := by
  have he : nullFlux = (full-disk)/full := by
    rw [sub_div, div_self hfull.ne']
    linarith
  refine ⟨he, ?_⟩
  rw [he]
  exact div_pos (sub_pos.mpr hloss) hfull

/-- An endpoint change that converges strongly to a surjective isometry cannot
turn a non-Cauchy state sequence into a convergent one. -/
theorem obstruction_under_chart {X : Type*} [PseudoMetricSpace X]
    (u : ℕ → X) (F : ℕ → X → X) (limit : X → X) (y : X)
    (hu : ¬ CauchySeq u) (hi : ∀ n, Isometry (F n))
    (hstrong : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (limit v)))
    (hsurj : Function.Surjective limit) :
    ¬ Tendsto (fun n => F n (u n)) atTop (𝓝 y) := by
  intro h
  obtain ⟨v,rfl⟩ := hsurj y
  have hd := h.dist (hstrong v)
  simp only [dist_self] at hd
  have he : (fun n => dist (u n) v) = (fun n => dist (F n (u n)) (F n v)) :=
    funext fun n => ((hi n).dist_eq _ _).symm
  exact hu (tendsto_iff_dist_tendsto_zero.mpr (he.symm ▸ hd)).cauchySeq

end CapFlux
#print axioms CapFlux.disk_wronskian
#print axioms CapFlux.flux_required
#print axioms CapFlux.obstruction_under_chart
