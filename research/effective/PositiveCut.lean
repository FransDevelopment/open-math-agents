import Mathlib

/-! Half-radius cut, centered Dirichlet vacuum. The Bessel asymptotic and
Fock projection are external analytic inputs, as specified in PositiveCut.md. -/
namespace PositiveCut
open Filter
open scoped BigOperators

/-- The odd and even leading terms differ from one harmonic term by a
positive, summable correction. Here x=k+1 and w is the odd-mode weight. -/
theorem paired_model (x c w : ℝ) (hx : 1 ≤ x) :
    2*c*w/(2*x-1) + 2*c*(1-w)/(2*x) - c/x = c*w/(x*(2*x-1)) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : 2*x-1 ≠ 0 := by linarith
  field_simp
  <;> ring

/-- The two separate squared-mode remainder bounds yield an explicit
telescoping majorant for the error of each pair. -/
theorem pair_error (x c w C a b : ℝ) (hx : 1 ≤ x) (hc : 0 ≤ c)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hC : 0 ≤ C)
    (ha : |a - 2*c*w/(2*x-1)| ≤ C/x^2)
    (hb : |b - 2*c*(1-w)/(2*x)| ≤ C/x^2) :
    |a+b - c/x| ≤ (2*(2*C+c))*(1/x - 1/(x+1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < 2*x-1 := by linarith
  have hxx : x^2 ≤ x*(2*x-1) := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hfrac : c*w/(x*(2*x-1)) ≤ c/x^2 := by
    apply le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hc hw') (by positivity))
    exact div_le_div_of_nonneg_left hc (by positivity) hxx
  have hbase := paired_model x c w hx
  have hmodel : |2*c*w/(2*x-1) + 2*c*(1-w)/(2*x) - c/x| ≤ c/x^2 := by
    rw [hbase, abs_of_nonneg (by positivity : 0 ≤ c*w/(x*(2*x-1)))]
    exact hfrac
  have hsum : |a+b-c/x| ≤ C/x^2 + C/x^2 + c/x^2 := by
    calc
      _ = |(a-2*c*w/(2*x-1) + (b-2*c*(1-w)/(2*x))) +
          (2*c*w/(2*x-1)+2*c*(1-w)/(2*x)-c/x)| := by congr 1 <;> ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ha hb)) hmodel)
  apply hsum.trans
  have hstep : 1/x - 1/(x+1) = 1/(x*(x+1)) := by field_simp <;> ring
  rw [hstep]
  have hn : 0 ≤ 2*C+c := by positivity
  have hden : x*(x+1) ≤ 2*x^2 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hh := mul_le_mul_of_nonneg_left hden hn
  have hpos : 0 < x*(x+1) := by positivity
  have hs : 0 < x^2 := by positivity
  calc
    _ = (2*C+c)/x^2 := by ring
    _ ≤ (2*(2*C+c))/(x*(x+1)) := (div_le_div_iff₀ hs hpos).2 (by nlinarith only [hh])
    _ = _ := by ring

noncomputable def harmonic (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, 1/((k:ℝ)+1)

theorem bounded_difference (p : ℕ → ℝ) (c B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ k : ℕ, |p k-c/((k:ℝ)+1)| ≤ B*(1/((k:ℝ)+1)-1/((k:ℝ)+2))) :
    ∀ N : ℕ, |(∑ k ∈ Finset.range N, p k) - c*harmonic N| ≤ B := by
  have h : ∀ N : ℕ, |(∑ k ∈ Finset.range N, p k) - c*harmonic N| ≤
      B*(1-1/((N:ℝ)+1)) := by
    intro N
    induction N with
    | zero => simp [harmonic]
    | succ n ih =>
      have hid : (↑(n+1):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
      rw [Finset.sum_range_succ, harmonic, Finset.sum_range_succ]
      change |(∑ k ∈ Finset.range n, p k) + p n -
          c*(harmonic n+1/((n:ℝ)+1))| ≤ _
      rw [show (∑ k ∈ Finset.range n, p k) + p n - c*(harmonic n+1/((n:ℝ)+1)) =
        ((∑ k ∈ Finset.range n, p k)-c*harmonic n)+(p n-c/((n:ℝ)+1)) by ring, hid]
      exact (abs_add_le ..).trans ((add_le_add ih (hp n)).trans (le_of_eq (by ring)))
  intro N
  have hpos : 0 ≤ B*(1/((N:ℝ)+1)) := by positivity
  linarith [h N]

/-- A bounded error relative to the harmonic sum forces the sequence of
squared projected norms to diverge, even along the even cutoffs alone. -/
theorem divergent (s : ℕ → ℝ) (c B : ℝ) (hc : 0 < c)
    (hs : ∀ N, |s N - c*harmonic N| ≤ B) : Tendsto s atTop atTop := by
  apply tendsto_atTop.2
  intro y
  have h := tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop ((y+B)/c)
  filter_upwards [h] with n hn
  have hh : (y+B) ≤ harmonic n * c := (div_le_iff₀ hc).1 hn
  have hl := (abs_le.mp (hs n)).1
  linarith

#print axioms PositiveCut.paired_model
#print axioms PositiveCut.pair_error
#print axioms PositiveCut.bounded_difference
#print axioms PositiveCut.divergent
end PositiveCut
