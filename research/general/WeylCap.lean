import SmearedCut

namespace WeylCap
open Filter
open scoped BigOperators

/-- With the uniform chiral-amplitude estimate as input, the independent
mode displacements belong to the one-particle space exactly at zero moment.
Here w is the squared displacement and L is the nonnegative leading modulus. -/
theorem summable_iff_zero (a w : ℕ → ℝ) (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (ha : ∀ k, 0 ≤ a k) (hw0 : ∀ k, 0 ≤ w k)
    (herr : ∀ k : ℕ, |a k - L| * ((k:ℝ)+1) ≤ D)
    (hw : ∀ k : ℕ, w k*((k:ℝ)+1) = (a k)^2) : Summable w ↔ L = 0 := by
  constructor
  · intro hs
    by_contra hne
    have hd := SmearedCut.integrated_divergence a w L D (lt_of_le_of_ne hL (Ne.symm hne))
      hD ha herr hw
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 hd ((∑' k, w k)+1)).exists
    have hb := hs.sum_le_tsum (Finset.range n) (fun k _ => hw0 k)
    linarith
  · rintro rfl
    have hseries : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
      have h := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      simpa using h
    apply Summable.of_nonneg_of_le hw0 _ (hseries.mul_left (D*D))
    intro k
    have hx : 1 ≤ (k:ℝ)+1 := by linarith [show 0 ≤ (k:ℝ) by positivity]
    have he := SmearedCut.square_error ((k:ℝ)+1) (a k) 0 D (w k) hx
      (ha k) le_rfl hD (herr k) (hw k)
    simpa [abs_of_nonneg (hw0 k), div_eq_mul_inv] using he

/-- Unit vectors with the coherent-state overlap law cannot be Cauchy
whenever the accumulated displacement energy diverges. Arbitrary phases
are covered by the lower bound on squared distance by overlap modulus. -/
theorem no_cauchy_of_overlap {X : Type*} [PseudoMetricSpace X]
    (v : ℕ → X) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hover : ∀ n m, n ≤ m → 2*(1-Real.exp (-(s m-s n)/2)) ≤ dist (v n) (v m)^2) :
    ¬ CauchySeq v := by
  intro hC
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hC 1 one_pos
  have hev := (tendsto_atTop.1 hs (s n+2)).and (eventually_ge_atTop n)
  obtain ⟨m, hm, hnm⟩ := hev.exists
  have he : Real.exp (-(s m-s n)/2) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = 1/Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
        linarith [Real.add_one_le_exp (1:ℝ)])
  have hd := hn n le_rfl m hnm
  have hd0 := dist_nonneg (x := v n) (y := v m)
  have hsep := hover n m hnm
  nlinarith [mul_pos (sub_pos.mpr hd) (show 0 < 1+dist (v n) (v m) by linarith)]

/-- Matching same-chart stationary amplitudes cancel by their complex
coefficients; any two summable squared remainders stay summable together. -/
theorem residual_square (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have ht := norm_add_le x y
  have hs := mul_self_le_mul_self (norm_nonneg (x+y)) ht
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

end WeylCap
#print axioms WeylCap.summable_iff_zero
#print axioms WeylCap.no_cauchy_of_overlap
#print axioms WeylCap.residual_square
