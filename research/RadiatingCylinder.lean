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
open scoped Topology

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
    simpa only [norm_mul, phase_norm, one_mul] using memℓp_norm_iff.mpr c.memℓp⟩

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
  have hg (v : ℝ) : g (-v) = -g v := by simp [g, hf, neg_sq]
  have hi := integral_neg_eq_self g volume
  simp only [hg, integral_neg] at hi
  exact eq_zero_of_neg_eq hi

/-- At frequency four, the odd levels n=1 and n=3 have distinct spectral
energies. The midpoint generator is 2I on both, even after a common shift. -/
theorem odd_gap : dispersion 4 < dispersion 12 := dispersion_strictMono (by norm_num)

/-- Moving the rim in auxiliary Einstein–Rosen time T gives
dγ/dT = γ_T + R'γ_r, with γ_T and γ_r from the vacuum constraints. -/
def rimFlux (r ψT ψr speed : ℝ) : ℝ :=
  2*r*ψT*ψr + speed*r*(ψT^2+ψr^2)

theorem null_flux (r ψT ψr : ℝ) : rimFlux r ψT ψr (-1) = -r*(ψT-ψr)^2 := by
  unfold rimFlux
  ring

theorem wall_vs_null {r slope : ℝ} (hr : 0 < r) (hs : slope ≠ 0) :
    rimFlux r 0 slope 0 = 0 ∧ rimFlux r 0 slope (-1) < 0 := by
  constructor
  · simp [rimFlux]
  · rw [null_flux]
    simp only [zero_sub, neg_sq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (sq_pos_of_ne_zero hs)

end
end RadiatingCylinder
