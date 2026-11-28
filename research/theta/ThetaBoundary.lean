import PrimeCert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace ThetaBoundary

theorem cutoff_prime : Nat.Prime 7713133853 := prime_cert%
  [small {3; 7; 11; 17},
   pock3 (30689, 3, 1, 0, 2 ^ 5 * 7),
   pock3 (61379, 2, 1, 0, 2 * 30689),
   pock3 (2577919, 6, 1, 0, 2 * 3 * 7 * 61379),
   pock3 (56714219, 2, 1, 0, 2 * 11 * 2577919),
   pock3 (113428439, 11, 1, 0, 2 * 56714219),
   pock3 (7713133853, 2, 1, 0, 2 ^ 2 * 17 * 113428439)]

private theorem prime_jump (n : ℕ) (hp : (n+1).Prime) :
    Chebyshev.theta ((n+1 : ℕ) : ℝ) = Real.log (n+1 : ℕ) + Chebyshev.theta (n : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_succ, if_pos hp, Finset.sum_insert (Nat.notMem_primesLE n)]

theorem cutoff_jump :
    Chebyshev.theta 7713133853 = Real.log 7713133853 + Chebyshev.theta 7713133852 := by
  exact_mod_cast prime_jump 7713133852 cutoff_prime

/-- The rational interval is tight enough to distinguish the two sides of the cutoff. -/
theorem budget_at_boundary (x : ℝ) (hl : 7713133852 ≤ x) (hu : x ≤ 7713133900) :
    148816 < (1/100:ℝ)*x/(Real.log x)^2 ∧
    (1/100:ℝ)*x/(Real.log x)^2 < 148817 := by
  have xpos : 0 < x := by linarith
  have anchor : Real.log 7688671875 = 9*Real.log 3 + 8*Real.log 5 := by
    rw [show (7688671875:ℝ) = 3^9 * 5^8 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  have h1 := Real.log_le_sub_one_of_pos (div_pos xpos (by norm_num : (0:ℝ)<7688671875))
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<7688671875) xpos)
  rw [Real.log_div xpos.ne' (by norm_num), anchor] at h1
  rw [Real.log_div (by norm_num) xpos.ne', anchor] at h2
  have hr : (7688671875:ℝ)/x ≤ 7688671875/7713133852 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have low : (22.76618:ℝ) < Real.log x := by linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
  have high : Real.log x < (22.76620:ℝ) := by linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hlog : 0 < Real.log x := by linarith
  have hsqlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22.76618) low.le 2
  have hsqhi := pow_le_pow_left₀ hlog.le high.le 2
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < (Real.log x)^2)).mpr
    linarith only [hl,hsqhi]
  · apply (div_lt_iff₀ (by positivity : 0 < (Real.log x)^2)).mpr
    linarith only [hu,hsqlo]

/-- Two scalar enclosures suffice for this entire real interval by monotonicity. -/
theorem first_interval (hlo : 7712985055.51 ≤ Chebyshev.theta 7713133853)
    (hhi : Chebyshev.theta 7713133871 ≤ 7713133853)
    (x : ℝ) (ha : 7713133853 ≤ x) (hb : x ≤ 7713133871) :
    |Chebyshev.theta x-x| < (1/100:ℝ)*x/(Real.log x)^2 := by
  have hleft := hlo.trans (Chebyshev.theta_mono ha)
  have hright := (Chebyshev.theta_mono hb).trans (hhi.trans ha)
  rw [abs_of_nonpos (sub_nonpos.mpr hright)]
  have h := (budget_at_boundary x (by linarith) (by linarith)).1
  linarith

/-- Immediately before the cutoff, the independently evaluated theta enclosure
is on the other side of the required strict inequality. -/
theorem preceding_failure (h : Chebyshev.theta 7713133852 ≤ 7712985032.77) :
    (1/100:ℝ)*7713133852/(Real.log 7713133852)^2 <
      |Chebyshev.theta 7713133852-7713133852| := by
  rw [abs_of_nonpos (by linarith : Chebyshev.theta 7713133852 - 7713133852 ≤ 0)]
  have hu := (budget_at_boundary 7713133852 (by norm_num) (by norm_num)).2
  linarith

end ThetaBoundary

#print axioms ThetaBoundary.budget_at_boundary
#print axioms ThetaBoundary.first_interval
#print axioms ThetaBoundary.preceding_failure

#print axioms ThetaBoundary.cutoff_prime
#print axioms ThetaBoundary.cutoff_jump
