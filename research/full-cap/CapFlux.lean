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

/-- Partial derivatives are evaluated at the actual edge data of a flat
solution. The radiative canonical components are constant on that solution. -/
theorem flat_radiative_gradient (dq dp gradQ gradP : ℝ) (hq : dq=gradP)
    (hp : dp = -gradQ) (hq0 : dq=0) (hp0 : dp=0) : gradQ=0 ∧ gradP=0 := by
  constructor <;> linarith

/-- For the identity on canonical data a constant mismatch of Gaussian widths
retains probability (2c/(1+c²))^k on k discarded modes. -/
theorem unmatched_gaussian (c : ℝ) (hc : 0 < c) (hne : c ≠ 1) :
    Tendsto (fun k : ℕ => 1-(2*c/(1+c^2))^k) atTop (𝓝 1) := by
  have hdiff : 0 < (c-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hlt : 2*c/(1+c^2) < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2*c/(1+c^2)) hlt
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero] using h1.sub hz

theorem transported_gaussian (k : ℕ) : 1-((2:ℝ)*1/(1+1^2))^k = 0 := by norm_num

/-- In the energy normalization without 1/2, the outward flux is b L².
The first term is the radial wave-equation boundary term and the second
comes from the moving integration endpoint. -/
theorem characteristic_energy_rate (b ut ur : ℝ) :
    2*b*ut*ur - b*(ut^2+ur^2) = -b*(ut-ur)^2 := by ring

/-- Matching both pieces recovers the initial datum whenever the energy
norm of its difference splits into the disk and characteristic energies. -/
theorem complete_data_injective {X Y Z : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (disk : X → Y) (side : X → Z)
    (balance : ∀ v w, dist v w ^ 2 = dist (disk v) (disk w)^2 + dist (side v) (side w)^2) :
    Function.Injective (fun v => (disk v, side v)) := by
  intro v w h
  have hd := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change disk v = disk w at hd
  change side v = side w at hs
  have he := balance v w
  rw [hd,hs,dist_self,dist_self] at he
  exact dist_eq_zero.mp (by nlinarith)

/-- A sharp Gaussian trace of divergent variance has a singular limiting
characteristic function. This concerns a proposed regular cut observable. -/
theorem sharp_gaussian_limit (variance : ℕ → ℝ) (hv : Tendsto variance atTop atTop)
    (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun N => Real.exp (-(t^2/2)*variance N)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.2
  intro b
  have hpos : 0 < t^2/2 := by positivity
  filter_upwards [tendsto_atTop.1 hv ((-b)/(t^2/2))] with n hn
  have h := (div_le_iff₀ hpos).mp hn
  linarith

theorem singular_near_zero (f : ℝ → ℝ) (h0 : f 0 = 1)
    (hf : ∀ t, t ≠ 0 → f t = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t, |t| < δ ∧ |f t - f 0| = 1 := by
  have hp : 0 < δ/2 := by linarith
  refine ⟨δ/2, ?_, ?_⟩
  · rw [abs_of_pos hp]
    linarith
  · rw [hf _ hp.ne', h0]
    norm_num

/-- Any bilinear cut form (including one with local edge variables) vanishes
on a perturbation whose entire restriction is zero. A nonzero incoming
pairing on such a pair is incompatible with symplectic pullback. -/
theorem annulus_obstructs_pullback {X Y : Type*} [Zero Y]
    (res : X → Y) (win : X → X → ℝ) (wcut : Y → Y → ℝ)
    (hw0 : ∀ y, wcut 0 y = 0) (u v : X) (hu : res u = 0)
    (hnz : win u v ≠ 0) :
    ¬ ∀ a b, win a b = wcut (res a) (res b) := by
  intro h
  exact hnz (by rw [h u v, hu, hw0])

end CapFlux
#print axioms CapFlux.disk_wronskian
#print axioms CapFlux.flux_required
#print axioms CapFlux.obstruction_under_chart
#print axioms CapFlux.flat_radiative_gradient
#print axioms CapFlux.unmatched_gaussian
#print axioms CapFlux.transported_gaussian
#print axioms CapFlux.characteristic_energy_rate
#print axioms CapFlux.complete_data_injective
#print axioms CapFlux.sharp_gaussian_limit
#print axioms CapFlux.singular_near_zero
#print axioms CapFlux.annulus_obstructs_pullback
