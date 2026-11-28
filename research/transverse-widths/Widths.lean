import Mathlib

namespace CapWidths
open Filter
open scoped Topology

/-- For b=cosh(s)a−sinh(s)ā, the indicated off-diagonal entry of
D R D⁻¹ has the negative sine sign. The rotation is exp(−iθ) on a. -/
theorem rotated_pair (s θ : ℝ) :
    let c : ℂ := Real.cosh s
    let h : ℂ := Real.sinh s
    let p : ℂ := Real.cos θ
    let u : ℂ := Real.sin θ
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![c,-h; -h,c]
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![p-Complex.I*u,0;0,p+Complex.I*u]
    let invD : Matrix (Fin 2) (Fin 2) ℂ := !![c,h; h,c]
    (D * R * invD) 0 1 = -Complex.I * (Real.sinh (2*s):ℂ) * u := by
  dsimp
  simp [Matrix.mul_apply, Fin.sum_univ_two, Real.sinh_two_mul]
  <;> push_cast
  <;> ring

/-- McMahon's order-one zero phase, with an arbitrary remainder tending
to zero, keeps the half-cut sine away from zero uniformly in parity. -/
theorem half_cut_floor (z : ℕ → ℝ)
    (hz : Tendsto (fun n : ℕ => z n - Real.pi*((n:ℝ)+1/4)) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (Real.sin (z n/2))^2 := by
  let b := Real.sin (Real.pi/4)
  have hb : 0 < b := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let e := fun n : ℕ => z n-Real.pi*((n:ℝ)+1/4)
  have hl : Tendsto (fun n => Real.pi/4+e n) atTop (𝓝 (Real.pi/4)) := by
    simpa [e] using hz.const_add (Real.pi/4)
  have hsin : Tendsto (fun n => Real.sin (Real.pi/4+e n)) atTop (𝓝 b) :=
    Real.continuous_sin.continuousAt.tendsto.comp hl
  refine ⟨(b/4)^2, by positivity, ?_⟩
  filter_upwards [hsin.eventually_const_lt (show b/2 < b by linarith)] with n hn
  have heq : |Real.sin (z n)| = |Real.sin (Real.pi/4+e n)| := by
    conv_lhs => rw [show z n = (Real.pi/4+e n)+(n:ℝ)*Real.pi by dsimp [e]; ring]
    rw [Real.sin_add_nat_mul_pi,abs_mul,abs_pow]
    simp
  have hd : Real.sin (z n) = 2*Real.sin (z n/2)*Real.cos (z n/2) := by
    conv_lhs => rw [show z n = 2*(z n/2) by ring, Real.sin_two_mul]
  have hup : |Real.sin (z n)| ≤ 2*|Real.sin (z n/2)| := by
    rw [hd,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have lower : b/4 ≤ |Real.sin (z n/2)| := by
    linarith [le_abs_self (Real.sin (Real.pi/4+e n))]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ b/4) lower 2
  simpa only [sq_abs] using h

/-- The half-cut free pairing is square-summable exactly when the squeeze
coefficients are. Only an eventual lower bound is needed. -/
theorem diagonal_iff (a θ : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hl : ∀ᶠ n in atTop, δ ≤ (Real.sin (θ n))^2) :
    Summable (fun n => (a n*Real.sin (θ n))^2) ↔ Summable (fun n => (a n)^2) := by
  constructor
  · intro hs
    apply Summable.of_norm_bounded_eventually_nat (hs.mul_left δ⁻¹)
    filter_upwards [hl] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (a n*Real.sin (θ n))^2/δ := (le_div_iff₀ hδ).2 (by
        nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (a n))])
      _ = _ := by ring
  · intro hs
    apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hs
    intro n
    have hh := Real.sin_sq_add_cos_sq (θ n)
    have hc : (Real.sin (θ n))^2 ≤ 1 := by linarith [sq_nonneg (Real.cos (θ n))]
    simpa only [mul_pow] using mul_le_of_le_one_right (sq_nonneg (a n)) hc

/-- Hilbert–Schmidt membership is unchanged by an arbitrary matrix
perturbation with summable squared coefficients. The index can be a pair. -/
theorem hs_perturbation {ι : Type*} (A R : ι → ℂ) (hr : Summable (fun i => ‖R i‖^2)) :
    Summable (fun i => ‖A i+R i‖^2) ↔ Summable (fun i => ‖A i‖^2) := by
  have add_bound (X Y : ι → ℂ) (hx : Summable (fun i => ‖X i‖^2))
      (hy : Summable (fun i => ‖Y i‖^2)) : Summable (fun i => ‖X i+Y i‖^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((hx.add hy).mul_left 2)
    intro i
    have ht := mul_self_le_mul_self (norm_nonneg (X i+Y i)) (norm_add_le (X i) (Y i))
    change ‖X i+Y i‖^2 ≤ 2*(‖X i‖^2+‖Y i‖^2)
    nlinarith [sq_nonneg (‖X i‖-‖Y i‖)]
  constructor
  · intro h
    have hn : Summable (fun i => ‖-R i‖^2) := by simpa using hr
    simpa using add_bound (fun i => A i+R i) (fun i => -R i) h hn
  · exact fun h => add_bound A R h hr

/-- Apply the arithmetic and the diagonal equivalence to the actual
squeeze widths at radial wave time R/2. -/
theorem half_cut_iff (z s : ℕ → ℝ)
    (hz : Tendsto (fun n : ℕ => z n-Real.pi*((n:ℝ)+1/4)) atTop (𝓝 0)) :
    Summable (fun n => (Real.sinh (2*s n)*Real.sin (z n/2))^2) ↔
      Summable (fun n => (Real.sinh (2*s n))^2) := by
  obtain ⟨δ, hp, hl⟩ := half_cut_floor z hz
  exact diagonal_iff (fun n => Real.sinh (2*s n)) (fun n => z n/2) δ hp hl

end CapWidths
#print axioms CapWidths.rotated_pair
#print axioms CapWidths.half_cut_floor
#print axioms CapWidths.diagonal_iff
#print axioms CapWidths.hs_perturbation
#print axioms CapWidths.half_cut_iff
