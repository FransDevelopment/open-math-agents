import Mathlib

/-! A finite reflecting Einstein–Rosen cylinder, in units 8G=ħ=1 and per unit
Killing length. The canonical spectral prescription and midpoint Weyl ordering
are separate tests. The cylindrical constraint equations and Bessel spectrum
are inputs from the classical reduction; they are not axioms added to Lean.
See Gonçalves, gr-qc/0212125 (12–14,51–52); Barbero et al., 0808.2561 (2.5,4.2);
Chandrasekaran, 2611.34924v1 (3.53,4.4,C.7,C.9). -/
namespace RadiatingCylinder
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal

def dispersion (e : ℝ) : ℝ := 2*(1-Real.exp (-e/2))

theorem energy_bounds {e : ℝ} (he : 0 ≤ e) : 0 ≤ dispersion e ∧ dispersion e < 2 := by
  have h := Real.exp_le_one_iff.mpr (by linarith : -e/2 ≤ 0)
  have hp := Real.exp_pos (-e/2)
  unfold dispersion
  constructor <;> linarith

theorem dispersion_strictMono : StrictMono dispersion := by
  intro a b h
  have h' := Real.exp_lt_exp.mpr (show -b/2 < -a/2 by linarith)
  unfold dispersion
  linarith

abbrev Occupation := Multiset ℕ
abbrev Fock := lp (fun _ : Occupation => ℂ) 2

def level (ω : ℕ → ℝ≥0) (n : Occupation) : ℝ := dispersion ((n.map ω).sum : ℝ≥0)
def phase (t E : ℝ) : ℂ := Complex.exp ((-t*E : ℝ) * Complex.I)

@[simp] theorem phase_norm (t E : ℝ) : ‖phase t E‖ = 1 := by simp [phase, Complex.norm_exp]

theorem phase_add (t s E : ℝ) : phase (t+s) E = phase t E * phase s E := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- All square-summable occupation amplitudes, with no radial-mode cutoff. -/
def evolve (ω : ℕ → ℝ≥0) (t : ℝ) (c : Fock) : Fock :=
  ⟨fun n => phase t (level ω n) * c n, by
    apply memℓp_norm_iff.mp
    simpa only [norm_mul, phase_norm, one_mul] using memℓp_norm_iff.mpr (lp.memℓp c)⟩

theorem evolve_norm (ω : ℕ → ℝ≥0) (t : ℝ) (c : Fock) : ‖evolve ω t c‖ = ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp [evolve]

theorem evolve_group (ω : ℕ → ℝ≥0) (s t : ℝ) (c : Fock) :
    evolve ω (s+t) c = evolve ω s (evolve ω t c) := by
  apply lp.ext
  funext n
  change phase (s+t) _ * _ = phase s _ * (phase t _ * _)
  rw [phase_add, mul_assoc]

theorem evolve_zero (ω : ℕ → ℝ≥0) (c : Fock) : evolve ω 0 c = c := by
  apply lp.ext
  funext n
  change phase 0 _ * c n = c n
  simp [phase]

/-- A unitary group element on the completed Fock space. -/
def unitaryEvolution (ω : ℕ → ℝ≥0) (t : ℝ) : Fock ≃ₗᵢ[ℂ] Fock where
  toFun := evolve ω t
  invFun := evolve ω (-t)
  left_inv c := by rw [← evolve_group, neg_add_cancel, evolve_zero]
  right_inv c := by rw [← evolve_group, add_neg_cancel, evolve_zero]
  map_add' a b := by
    apply lp.ext
    funext n
    change phase t _ * (a n + b n) = _ + _
    exact mul_add _ _ _
  map_smul' z a := by
    apply lp.ext
    funext n
    change phase t _ * (z * a n) = z * (phase t _ * a n)
    ring
  norm_map' := evolve_norm ω t

/-- Uniform in every occupation and mode, hence strong continuity at zero.
The group law transports this estimate to any time. -/
theorem time_error (ω : ℕ → ℝ≥0) (t : ℝ) (ht : |t| ≤ 1/2) (c : Fock) :
    ‖evolve ω t c - c‖ ≤ 4 * |t| * ‖c‖ := by
  have hp : 0 ≤ 4 * |t| := by positivity
  have bound : ‖evolve ω t c - c‖ ≤ ‖(4 * |t|) • c‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    have he : 0 ≤ level ω n ∧ level ω n < 2 :=
      energy_bounds (NNReal.coe_nonneg _)
    have hz : ‖(((-t*level ω n : ℝ) : ℂ)*Complex.I)‖ = |t| * level ω n := by
      simp [abs_of_nonneg he.1]
    have small : |t| * level ω n ≤ 1 := by
      calc
        _ ≤ |t| * 2 := mul_le_mul_of_nonneg_left he.2.le (abs_nonneg _)
        _ ≤ _ := by linarith
    have h := Complex.norm_exp_sub_one_le (hz.trans_le small)
    rw [hz] at h
    change ‖phase t (level ω n) * c n - c n‖ ≤ ‖(4 * |t|) • c n‖
    rw [← sub_one_mul, norm_mul, norm_smul, Real.norm_of_nonneg hp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact h.trans (by nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr he.2.le)])
  simpa [norm_smul, Real.norm_of_nonneg hp] using bound

/-- The time-ordered series with the *same* constant spectral generator.
This does not identify the wall generator with the finite null-cap element. -/
theorem same_generator_dyson (t E : ℝ) :
    HasSum (fun j : ℕ => (((-t*E : ℝ) : ℂ)*Complex.I)^j / j.factorial) (phase t E) := by
  unfold phase
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- The oscillator with ω=4 has midpoint Weyl symbol exp(−(p²+16q²)/4).
In the Weyl kernel q=(u+v)/2 and the Fourier phase is +i(u−v)p.
This is the unnormalized Fourier integral, prior to division by 2π. -/
theorem weyl_kernel (u v : ℝ) :
    (∫ p : ℝ, Complex.exp ((-(1/4 : ℂ))*p^2 +
        (Complex.I*(u-v))*p - ((u+v : ℝ) : ℂ)^2)) =
    ((Real.pi : ℂ)/(1/4 : ℂ))^(1/2 : ℂ) *
      (Complex.exp (-2*(u:ℂ)^2) * Complex.exp (-2*(v:ℂ)^2)) := by
  have h := integral_cexp_quadratic (b := -(1/4 : ℂ)) (by norm_num)
      (Complex.I*(u-v)) (-((u+v : ℝ) : ℂ)^2)
  simp only [neg_neg] at h
  rw [sub_eq_add_neg]
  convert h using 1 <;> try rfl
  rw [← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-(u-v : ℂ)^2) * Complex.I_sq

/-- The even rank-one kernel kills every odd oscillator wavefunction. -/
theorem odd_killed (u : ℝ) (c : ℂ) (f : ℝ → ℂ) (hf : ∀ y, f (-y) = -f y) :
    (∫ v : ℝ, c * (Complex.exp (-2*(u:ℂ)^2) * Complex.exp (-2*(v:ℂ)^2)) * f v) = 0 := by
  let g := fun v : ℝ => c * (Complex.exp (-2*(u:ℂ)^2) * Complex.exp (-2*(v:ℂ)^2)) * f v
  change (∫ v, g v) = 0
  have hg (v : ℝ) : g (-v) = -g v := by simp [g, hf]
  have hi := integral_neg_eq_self g volume
  simp only [hg, integral_neg] at hi
  linear_combination (-1/2 : ℂ) * hi

/-- At frequency four, the odd levels n=1 and n=3 have distinct spectral
energies. The midpoint generator is 2I on both, even after a common shift. -/
theorem odd_gap : dispersion 4 < dispersion 12 := dispersion_strictMono (by norm_num)

/-- A superposition of the first and third odd occupations cancels its return
amplitude at this proper time in the spectral model. Equal energies in the Weyl
model would instead keep its relative phase fixed. -/
theorem odd_interference :
    let t := Real.pi / (dispersion 12 - dispersion 4)
    phase t (dispersion 4) + phase t (dispersion 12) = 0 := by
  dsimp only
  let t := Real.pi / (dispersion 12 - dispersion 4)
  have hd : dispersion 12 - dispersion 4 ≠ 0 := ne_of_gt (sub_pos.mpr odd_gap)
  have hangle : -t * dispersion 12 = -t * dispersion 4 - Real.pi := by
    dsimp [t]
    field_simp
    ring
  change phase t _ + phase t _ = 0
  unfold phase
  rw [hangle, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- The Gaussian Weyl kernel for every higher cavity frequency is bounded
pointwise by the rank-one Gaussian for frequency four, after removing the
common normalization 1/√π. -/
theorem gaussian_domination (u v ω : ℝ) (hω : 4 ≤ ω) :
    Real.exp (-(u-v)^2 - (ω^2/16)*(u+v)^2) ≤
    Real.exp (-2*u^2) * Real.exp (-2*v^2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : 0 ≤ ω^2/16 - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hω) (by linarith : 0 ≤ ω+4)]
  nlinarith [mul_nonneg h (sq_nonneg (u+v))]

theorem gaussian_rank_one_norm :
    (∫ v : ℝ, Real.exp (-4*v^2)) / Real.sqrt Real.pi = 1/2 := by
  rw [show (∫ v : ℝ, Real.exp (-4*v^2)) = Real.sqrt (Real.pi / 4) from integral_gaussian 4,
      Real.sqrt_div Real.pi_pos.le]
  have hp := Real.sqrt_pos.2 Real.pi_pos
  rw [show Real.sqrt 4 = 2 by norm_num]
  field_simp

/-- In a common operator space the product Gaussian remainder vanishes in
norm whenever its N-mode bound is 2⁻ᴺ. Continuity of the operator exponential
then takes the literal unrenormalized Weyl evolution to a scalar evolution. -/
theorem weyl_cutoff_limit {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (W : ℕ → B) (hW : ∀ n, ‖W n‖ ≤ (1/2 : ℝ)^n) (t : ℝ) :
    Tendsto (fun n => NormedSpace.exp (((-t : ℝ) * Complex.I) •
      ((2 : B) * (1 - W n)))) atTop
      (𝓝 (NormedSpace.exp (((-t : ℝ) * Complex.I) • (2 : B)))) := by
  have hw : Tendsto W atTop (𝓝 0) :=
    squeeze_zero_norm hW (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := ((tendsto_const_nhds (x := (1 : B))).sub hw).const_mul (2 : B)
  have h' := h.const_smul (((-t : ℝ) : ℂ) * Complex.I)
  simpa using h'.exp

/-- Moving the rim in auxiliary Einstein–Rosen time T gives
dγ/dT = γ_T + R'γ_r, with γ_T and γ_r from the vacuum constraints. -/
def rimFlux (r ψT ψr speed : ℝ) : ℝ :=
  2*r*ψT*ψr + speed*r*(ψT^2+ψr^2)

theorem null_flux (r ψT ψr : ℝ) : rimFlux r ψT ψr (-1) = -r*(ψT-ψr)^2 := by
  unfold rimFlux
  ring

/-- The exact classical time advance on the chosen frequency-four mode.
Evaluate pointwise on r ≤ R−t and take the trace at r=R−t. The time here
is the auxiliary coordinate T, not the wall's proper time. -/
def fieldAt (q v t : ℝ) := q*Real.cos (4*t) + (v/4)*Real.sin (4*t)
def velocityAt (q v t : ℝ) := -4*q*Real.sin (4*t) + v*Real.cos (4*t)

theorem classical_advance (q v s t : ℝ) :
    fieldAt (fieldAt q v t) (velocityAt q v t) s = fieldAt q v (t+s) ∧
    velocityAt (fieldAt q v t) (velocityAt q v t) s = velocityAt q v (t+s) := by
  simp only [fieldAt, velocityAt, mul_add, Real.cos_add, Real.sin_add]
  constructor <;> ring

/-- Accounting for the characteristic trace integrates the decrease of γ.
The derivative hypothesis is the two Einstein constraints along the moving
rim; this is an auxiliary energy balance and makes no assertion about a
quantum state norm. -/
theorem null_history_balance (R t : ℝ) (γ p q : ℝ → ℝ)
    (hγ : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt γ (rimFlux (R-s) (p s) (q s) (-1)) s)
    (hint : IntervalIntegrable (fun s => (R-s)*(p s-q s)^2) volume 0 t) :
    γ t + (∫ s in (0 : ℝ)..t, (R-s)*(p s-q s)^2) = γ 0 := by
  have h : ∀ s ∈ Set.uIcc 0 t, HasDerivAt γ (-((R-s)*(p s-q s)^2)) s := by
    intro s hs
    simpa only [null_flux, neg_mul] using hγ s hs
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt h hint.neg
  rw [intervalIntegral.integral_neg] at eqn
  linarith

theorem wall_vs_null {r slope : ℝ} (hr : 0 < r) (hs : slope ≠ 0) :
    rimFlux r 0 slope 0 = 0 ∧ rimFlux r 0 slope (-1) < 0 := by
  constructor
  · simp [rimFlux]
  · rw [null_flux]
    simp only [zero_sub, neg_sq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (sq_pos_of_ne_zero hs)

end
end RadiatingCylinder
