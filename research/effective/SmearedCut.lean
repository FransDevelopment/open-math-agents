import PositiveCut

namespace SmearedCut

/-- An O(1/j) bound on the scaled amplitude gives an O(1/j²) error
for the squared, unscaled one-particle coefficient. -/
theorem square_error (x a L D w : ℝ) (hx : 1 ≤ x) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (herr : |a-L| * x ≤ D) (hw : w*x = a^2) :
    |w-L^2/x| ≤ D*(2*L+D)/x^2 := by
  have hx0 : 0 < x := by linarith
  have hsmall : |a-L| ≤ D := by
    nlinarith [mul_nonneg (abs_nonneg (a-L)) (sub_nonneg.mpr hx)]
  have hsum : a+L ≤ 2*L+D := by linarith [le_abs_self (a-L)]
  have hm := mul_le_mul herr hsum (by linarith : 0 ≤ a+L) hD
  have heq : (w-L^2/x)*x = (a-L)*(a+L) := by
    rw [sub_mul, div_mul_cancel₀ _ hx0.ne',hw]
    ring
  have habs := congrArg abs heq
  rw [abs_mul,abs_of_pos hx0,abs_mul,abs_of_nonneg (by linarith : 0 ≤ a+L)] at habs
  apply (le_div_iff₀ (sq_pos_of_pos hx0)).2
  nlinarith only [hm, congrArg (fun z : ℝ => z*x) habs]

/-- A nonvanishing chiral coefficient and the analytic per-mode remainder imply
divergence of the integrated charge's squared one-particle projection. -/
theorem integrated_divergence (a w : ℕ → ℝ) (L D : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (ha : ∀ k, 0 ≤ a k)
    (herr : ∀ k : ℕ, |a k - L| * ((k:ℝ)+1) ≤ D)
    (hw : ∀ k : ℕ, w k*((k:ℝ)+1) = (a k)^2) :
    Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, w k) Filter.atTop Filter.atTop := by
  let C := D*(2*L+D)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply PositiveCut.divergent _ (L^2) (2*(2*C+L^2)) (sq_pos_of_pos hL)
  apply PositiveCut.bounded_difference _ _ _ (by positivity)
  intro k
  let x : ℝ := (k:ℝ)+1
  have hx : 1 ≤ x := by
    dsimp [x]
    linarith [show (0:ℝ) ≤ k by positivity]
  have h := square_error x (a k) L D (w k) hx (ha k) hL.le hD (herr k) (hw k)
  have hz : |(0:ℝ)-2*L^2*0/(2*x-1)| ≤ C/x^2 := by
    simpa only [mul_zero, zero_div, sub_zero, abs_zero] using div_nonneg hC (sq_nonneg x)
  have hb : |w k-2*L^2*(1-0)/(2*x)| ≤ C/x^2 := by
    have hid : 2*L^2*(1-0)/(2*x) = L^2/x := by
      field_simp [show x ≠ 0 by linarith]
      <;> ring
    rw [hid]
    exact h
  have hh := PositiveCut.pair_error x (L^2) 0 C 0 (w k) hx (sq_nonneg L)
    (by norm_num) (by norm_num) hC hz hb
  simpa only [zero_add, x, show ((k:ℝ)+1)+1 = (k:ℝ)+2 by ring] using hh

end SmearedCut
#print axioms SmearedCut.square_error
#print axioms SmearedCut.integrated_divergence
