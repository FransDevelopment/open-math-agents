import Mathlib

namespace LocalShear
open scoped BigOperators

/-- Summation by parts for signed summands. A uniform *upper* bound on
the unweighted prefixes survives decreasing nonnegative weights. -/
theorem decreasing_weights (x w : ℕ → ℝ) (K : ℝ) (hw : ∀ n, 0 ≤ w n)
    (hdec : ∀ n, w (n+1) ≤ w n) (hK : ∀ N, (∑ k ∈ Finset.range N, x k) ≤ K) (N : ℕ) :
    (∑ k ∈ Finset.range N, w k*x k) ≤ K*w 0 := by
  have h (n : ℕ) : (∑ k ∈ Finset.range n, w k*x k) ≤
      w n*(∑ k ∈ Finset.range n, x k)+K*(w 0-w n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hgap := mul_nonneg (sub_nonneg.mpr (hdec n)) (sub_nonneg.mpr (hK (n+1)))
      rw [Finset.sum_range_succ] at hgap
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith only [ih, hgap]
  have hrest := mul_nonneg (hw N) (sub_nonneg.mpr (hK N))
  nlinarith only [h N, hrest]

/-- A weighted lower bound on the quadratic contribution absorbs the
possibly negative linear interference at a square-summable cost. -/
theorem weighted_young (c e d a w M : ℝ) (hc : 0 < c)
    (he : c ≤ w*e) (hd : |d| ≤ M) :
    c^2*a^2 ≤ 2*c*(w*(e*a^2+d*a))+M^2*w^2 := by
  have hd2 := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at hd2
  have h1 := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hc.le (sq_nonneg a))
  have h2 := mul_nonneg (sub_nonneg.mpr hd2) (sq_nonneg w)
  nlinarith only [sq_nonneg (c*a+w*d),h1,h2]

/-- The signed sharp-cutoff shear excess forces square summability. This
uses wₙ=1/(n+1), so the error is controlled by the convergent p=2 series. -/
theorem square_summable (E d a : ℕ → ℝ) (c M K : ℝ) (hc : 0 < c)
    (hE : ∀ n : ℕ, c*((n:ℝ)+1) ≤ E n) (hd : ∀ n, |d n| ≤ M)
    (hK : ∀ N, (∑ n ∈ Finset.range N, (E n*(a n)^2+d n*a n)) ≤ K) :
    Summable (fun n => (a n)^2) := by
  let w := fun n : ℕ => 1/((n:ℝ)+1)
  let x := fun n : ℕ => E n*(a n)^2+d n*a n
  have hw (n) : 0 ≤ w n := by dsimp [w]; positivity
  have hdec (n) : w (n+1) ≤ w n := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    push_cast
    linarith
  have hy (n) : c^2*(a n)^2 ≤ 2*c*(w n*x n)+M^2*(w n)^2 := by
    apply weighted_young c (E n) (d n) (a n) (w n) M hc _ (hd n)
    dsimp [w]
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).2 (hE n)
  have hseries : Summable (fun n => (w n)^2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [w,div_pow] using h
  apply summable_of_sum_range_le (fun n => sq_nonneg (a n))
    (c := (2*c*K+M^2*(∑' n, (w n)^2))/c^2)
  intro N
  have up := decreasing_weights x w K hw hdec hK N
  have hw0 : w 0=1 := by norm_num [w]
  rw [hw0,mul_one] at up
  have hlin := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 2*c)
  have hquad := mul_le_mul_of_nonneg_left
    (hseries.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg (w n))) (sq_nonneg M)
  have hs := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hy n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hc)).2
  linarith only [hlin,hquad,hs]

/-- Apply the prefix criterion to the hyperbolic squeeze coefficients;
the additional bounded factor cosh(sₙ) gives the exact Shale weight. -/
theorem squeeze_weight (E B s : ℕ → ℝ) (c C H K : ℝ) (hc : 0 < c)
    (hE : ∀ n : ℕ, c*((n:ℝ)+1) ≤ E n)
    (hB : ∀ n, |B n| ≤ C) (hH : ∀ n, Real.cosh (s n) ≤ H)
    (hK : ∀ N, (∑ n ∈ Finset.range N, (E n*(Real.sinh (s n))^2+
      (B n*Real.cosh (s n))*Real.sinh (s n))) ≤ K) :
    Summable (fun n => (Real.sinh (2*s n))^2) := by
  let a := fun n => Real.sinh (s n)
  have ha : Summable (fun n => (a n)^2) := by
    apply square_summable E (fun n => B n*Real.cosh (s n)) a c (C*H) K hc hE _ hK
    intro n
    rw [abs_mul,abs_of_pos (Real.cosh_pos _)]
    exact mul_le_mul (hB n) (hH n) (Real.cosh_pos _).le ((abs_nonneg (B n)).trans (hB n))
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ha.mul_left (4*H^2))
  intro n
  have hh := pow_le_pow_left₀ (Real.cosh_pos _).le (hH n) 2
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg (a n))
  rw [Real.sinh_two_mul]
  dsimp [a] at *
  nlinarith only [h]

/-- Passage to the unregulated nonnegative series once a uniform upper
bound for its *regularized finite sums* has been obtained. This hypothesis
is distinct from the bound on the original signed sharp-cutoff excess. -/
theorem remove_regulator (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (K : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hg : ∀ k, Filter.Tendsto (fun m => g m k) Filter.atTop (nhds (a k)))
    (hb : ∀ m N, (∑ k ∈ Finset.range N, g m k) ≤ K) : Summable a := by
  apply summable_of_sum_range_le ha
  intro N
  have h : Filter.Tendsto (fun m => ∑ k ∈ Finset.range N, g m k)
      Filter.atTop (nhds (∑ k ∈ Finset.range N, a k)) :=
    tendsto_finsetSum _ (fun k _ => hg k)
  exact le_of_tendsto h (Filter.Eventually.of_forall (fun m => hb m N))

end LocalShear
#print axioms LocalShear.decreasing_weights
#print axioms LocalShear.weighted_young
#print axioms LocalShear.square_summable
#print axioms LocalShear.squeeze_weight
#print axioms LocalShear.remove_regulator
