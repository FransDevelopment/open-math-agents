import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open Filter Real Asymptotics Topology

namespace DusartEventual

/-- Medium PNT's exponential remainder eventually fits every fixed log-squared budget. -/
private theorem decay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (log x)^2 * exp (-c * (log x)^((1:ℝ)/10))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 20 c hc).comp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/10)).comp tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  change ((log x)^((1:ℝ)/10))^(20:ℝ) * _ = (log x)^2 * _
  rw [← Real.rpow_mul (Real.log_pos hx).le]
  norm_num

/-- Unconditional when applied to the kernel-verified MediumPNT theorem.
The existential cutoff is inherited from its big-O estimate. -/
theorem theta_eventually (medium : ∃ c > (0:ℝ),
    (Chebyshev.psi - id) =O[atTop]
      (fun x : ℝ => x * exp (-c * (log x)^((1:ℝ)/10)))) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| < (1/100:ℝ)*x/(log x)^2 := by
  obtain ⟨c,hc,hpnt⟩ := medium
  obtain ⟨K,hK⟩ := isBigO_iff.mp hpnt
  have hdec : Tendsto (fun x : ℝ => K * ((log x)^2 * exp (-c * (log x)^((1:ℝ)/10))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul (decay c hc)
  have hlog := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/1000)
  filter_upwards [eventually_gt_atTop (1:ℝ), hlog, hK,
    hdec.eventually_lt_const (by norm_num : (0:ℝ)<1/200)] with x hx hsmall herr hd
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hg : 0 ≤ (log x)^2 := sq_nonneg _
  have hsq := Real.sq_sqrt hx0.le
  change ‖(log x)^(3:ℝ)‖ ≤ 1/1000 * ‖x^((1:ℝ)/2)‖ at hsmall
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show (log x)^(3:ℝ) = (log x)^(3:ℕ) by norm_num,
    Real.norm_of_nonneg (by positivity)] at hsmall
  change ‖Chebyshev.psi x - x‖ ≤ K * ‖x * exp (-c*(log x)^((1:ℝ)/10))‖ at herr
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at herr
  have hp : |Chebyshev.psi x-x| * (log x)^2 < x/200 := by
    have h1 := mul_le_mul_of_nonneg_right herr hg
    have h2 := mul_lt_mul_of_pos_left hd hx0
    linarith only [h1,h2]
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx.le
  have hpow : |Chebyshev.psi x-Chebyshev.theta x| * (log x)^2 ≤ 2*x/1000 := by
    have h1 := mul_le_mul_of_nonneg_right hθ hg
    have h2 := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg x)
    linarith only [h1,h2,hsq]
  have htri := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
  rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x)] at htri
  apply (lt_div_iff₀ (by positivity : 0 < (log x)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_right htri hg, hp, hpow, hx0]

end DusartEventual

#print axioms DusartEventual.theta_eventually
