import ElementaryChebyshev
import DusartAnalytic

namespace PrimeRatio
open Real

/-- A tangent estimate at sqrt(x)/10000 controls the prime-power contribution. -/
private theorem log_small {x : ℝ} (hx : 7713133853 ≤ x) :
    Real.log x ≤ Real.sqrt x / 1000 ∧ 80000 ≤ Real.sqrt x := by
  have hpos : 0 < x := by linarith
  have hs := Real.sqrt_pos.2 hpos
  have hs2 := Real.sq_sqrt hpos.le
  have h80 : 80000 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have hten : Real.log 10000 < 10 := by
    rw [show (10000:ℝ) = 10^4 by norm_num, Real.log_pow, Real.log_ten_eq]
    change 4 * (Real.log 2 + Real.log 5) < 10
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have ht := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0:ℝ) < 10000))
  rw [Real.log_div hs.ne' (by norm_num),Real.log_sqrt hpos.le] at ht
  exact ⟨by linarith, h80⟩

private theorem psi_upper {x : ℝ} (hx : 7713133853 ≤ x) : Chebyshev.psi x ≤ 1.11*x := by
  have ⟨hl,hs⟩ := log_small hx
  have hs2 := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hlog : 5 * Real.log x ≤ x/100000 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt x by positivity) (show 0 ≤ Real.sqrt x-80000 by linarith)]
  have step (v : ℝ) (hv : 30 ≤ v) (hvx : v ≤ x) :
      Chebyshev.psi v - Chebyshev.psi (v/6) ≤ 0.92130*v + x/100000 := by
    have h := Chebyshev.psi_diff_upper v hv
    have ha := mul_le_mul_of_nonneg_right Chebyshev.a_bound.2 (show 0 ≤ v by linarith)
    have hmono := Real.log_le_log (by linarith : 0 < v) hvx
    linarith
  let z := x/6/6/6/6
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hc := Chebyshev.psi_le_const_mul_self hz
  have hlog4 : Real.log 4 + 4 ≤ 6 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have har := mul_le_mul_of_nonneg_right hlog4 hz
  have hend : Chebyshev.psi (x/6/6/6/6) ≤ 6*(x/6/6/6/6) := hc.trans har
  linarith [step x (by linarith) le_rfl, step (x/6) (by linarith) (by linarith),
    step (x/6/6) (by linarith) (by linarith), step (x/6/6/6) (by linarith) (by linarith)]

theorem tail (x : ℝ) (hx : 7713133853 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ (121/100:ℝ)*x := by
  let y : ℝ := (121/100:ℝ)*x
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hy := hx.trans hxy
  have ⟨hlog,hs⟩ := log_small hy
  have hlo := Chebyshev.psi_lower y (by linarith)
  have ha := mul_le_mul_of_nonneg_right Chebyshev.a_bound.1 (show 0 ≤ y by linarith)
  have hpw := Chebyshev.psi_sub_theta_le (show 1 ≤ y by linarith)
  have hs2 := Real.sq_sqrt (show 0 ≤ y by linarith)
  have hpow : 2 * Real.sqrt y * Real.log y ≤ y/500 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg y)]
  have hsmall : 5 * Real.log y ≤ y/10000 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (show 0 ≤ Real.sqrt y-80000 by linarith)]
  have lower : 0.919 * y ≤ Chebyshev.theta y := by linarith
  apply DusartAnalytic.prime_of_theta_rise (by linarith) hxy
  have hu := (Chebyshev.theta_le_psi x).trans (psi_upper hx)
  dsimp [y] at lower ⊢
  linarith

end PrimeRatio
#print axioms PrimeRatio.tail
