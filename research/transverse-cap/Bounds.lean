import Mathlib

namespace CapBounds
open MeasureTheory
open scoped BigOperators

theorem interior (x : ℝ) (hl : 6/5 ≤ x) (hu : x ≤ 121/100) :
    -9 < -4 * Real.exp (2*Real.cos x) * Real.sin x := by
  have hp : 0 ≤ x/2 := by linarith
  have hs := Real.sin_ge_sub_cube hp
  have cube := pow_le_pow_left₀ hp (show x/2 ≤ (121/200:ℝ) by linarith) 3
  have hsin : (56/100:ℝ) ≤ Real.sin (x/2) := by linarith
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 56/100) hsin 2
  have c := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2)=x by ring] at c
  have he := Real.exp_le_exp.mpr (show 2*Real.cos x ≤ 3/4 by linarith)
  have hb := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have h := mul_le_mul_of_nonneg_left (Real.sin_le_one x) (Real.exp_pos (2*Real.cos x)).le
  nlinarith

private def H {K : Type*} [Field K] (s : K) : K := 2-3*s/2+s^2/5
private def E {K : Type*} [Field K] (z : K) : K := 1+z+z^2/2+z^3/6+z^4/24+z^5/120
private def S (i : ℕ) : ℚ := (121/100)^2*(1-((i:ℚ)/64)^2)
private def weight (i : ℕ) : ℚ := H (S i)*E (2-S i/2)
private noncomputable def grid (i : ℕ) : ℝ := (i:ℝ)/64

private theorem certificate : (19/2:ℚ) <
    (12/5) * ((∑ i ∈ Finset.range 64, weight i)/64) := by decide +kernel

private theorem H_anti {u v : ℝ} (hle : u ≤ v) (hu : v ≤ 3/2) : H v ≤ H u := by
  dsimp [H]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3-(u+v) by linarith)]

private theorem E_exp {z : ℝ} (hz : 0 ≤ z) : E z ≤ Real.exp z := by
  have h := Real.sum_le_exp_of_nonneg hz 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  dsimp [E]
  linarith

/-- A is J₀(√s), and U is the normalized function 2 J₁(√s)/√s with value 1 at zero. -/
private theorem point {s v A U : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (hmax : v ≤ 3/2)
    (hA : 1-s/4 ≤ A) (hU0 : 0 ≤ U) (hU : U ≤ 1-s/8+s^2/192) :
    Real.exp (2*A)*(-2*A+s*U^2) ≤ -(H v*E (2-v/2)) := by
  have ss : s^2 ≤ (3/2)*s := by nlinarith [mul_nonneg hs (show 0 ≤ 3/2-s by linarith)]
  have hU' : U ≤ 1-(7/60)*s := by linarith
  have hu2 := pow_le_pow_left₀ hU0 hU' 2
  have hu3 : U^2 ≤ 1-s/5 := by nlinarith
  have hH : H v ≤ 2*A-s*U^2 := (H_anti hv hmax).trans (by
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_left hu3 hs])
  have hHpos : 0 ≤ H v := by
    have m := H_anti hmax (le_refl (3/2:ℝ))
    norm_num [H] at m ⊢
    linarith
  have hz : 0 ≤ 2-v/2 := by linarith
  have hE : E (2-v/2) ≤ Real.exp (2*A) :=
    (E_exp hz).trans (Real.exp_le_exp.mpr (by linarith))
  have he0 : 0 ≤ E (2-v/2) := by dsimp [E]; positivity
  have h := mul_le_mul hH hE he0 (hHpos.trans hH)
  nlinarith only [h]

def radial (x t : ℝ) := x^2*(1-t^2)
noncomputable def exteriorIntegrand (A U : ℝ → ℝ) (x t : ℝ) :=
  Real.exp (2*A (radial x t))*(-2*A (radial x t)+radial x t*(U (radial x t))^2)

/-- The numerical integral estimate, given the first alternating Bessel bounds. -/
theorem exterior_of_taylor (A U : ℝ → ℝ) (x : ℝ) (hl : 6/5 ≤ x) (hu : x ≤ 121/100)
    (hint : ∀ i < 64, IntervalIntegrable (exteriorIntegrand A U x) volume (grid i) (grid (i+1)))
    (ht : ∀ s : ℝ, 0 ≤ s → s ≤ 3/2 → 1-s/4 ≤ A s ∧ 0 ≤ U s ∧ U s ≤ 1-s/8+s^2/192) :
    2*x*(∫ t in (0:ℝ)..1, exteriorIntegrand A U x t) < -(19/2:ℝ) := by
  let f := exteriorIntegrand A U x
  have step (i : ℕ) (hi : i < 64) : (∫ t in grid i..grid (i+1), f t) ≤ -(weight i:ℝ)/64 := by
    have h' : (i:ℝ) + 1 ≤ 64 := by exact_mod_cast (show i+1 ≤ 64 by omega)
    have hab : grid i ≤ grid (i+1) := by simp only [grid,Nat.cast_add,Nat.cast_one]; linarith
    have h := intervalIntegral.integral_mono_on hab (hint i hi)
      (intervalIntegrable_const (c := -(weight i:ℝ))) (fun t ht' => by
        have ht0 : 0 ≤ t := (show 0 ≤ grid i by dsimp [grid]; positivity).trans ht'.1
        have ht1 : t ≤ 1 := ht'.2.trans (by dsimp [grid]; push_cast; linarith)
        have hs0 : 0 ≤ radial x t := mul_nonneg (sq_nonneg x) (by nlinarith [mul_self_le_mul_self ht0 ht1])
        have hi0 : 0 ≤ grid i := by dsimp [grid]; positivity
        have hsG := pow_le_pow_left₀ hi0 ht'.1 2
        have hxG := pow_le_pow_left₀ (show 0 ≤ x by linarith) hu 2
        have hS : (S i:ℝ) = (121/100:ℝ)^2*(1-(grid i)^2) := by simp [S,grid]
        have hs : radial x t ≤ (S i:ℝ) := by
          rw [hS]
          exact mul_le_mul hxG (by linarith) (by nlinarith [mul_self_le_mul_self ht0 ht1]) (by positivity)
        have hv : (S i:ℝ) ≤ 3/2 := by rw [hS]; nlinarith [sq_nonneg (grid i)]
        obtain ⟨ha,hu0,hu'⟩ := ht _ hs0 (hs.trans hv)
        have hb := point hs0 hs hv ha hu0 hu'
        simpa [f,exteriorIntegrand,weight,H,E] using hb)
    have delta : grid (i+1)-grid i = 1/64 := by simp only [grid,Nat.cast_add,Nat.cast_one]; ring
    rw [intervalIntegral.integral_const,delta,smul_eq_mul] at h
    convert h using 1 <;> ring
  have hsum := Finset.sum_le_sum (s := Finset.range 64) (fun i hi => step i (Finset.mem_range.mp hi))
  rw [intervalIntegral.sum_integral_adjacent_intervals hint] at hsum
  have hi : (∫ t in (0:ℝ)..1, f t) ≤ -((∑ i ∈ Finset.range 64, weight i : ℚ):ℝ)/64 := by
    rw [← Finset.sum_div,Finset.sum_neg_distrib] at hsum
    simpa [grid] using hsum
  have hcert : (19/2:ℝ) < (12/5)*(((∑ i ∈ Finset.range 64, weight i : ℚ):ℝ)/64) := by
    have hq : ((19/2:ℚ):ℝ) < (((12/5:ℚ)*((∑ i ∈ Finset.range 64, weight i)/64):ℚ):ℝ) :=
      Rat.cast_lt.mpr certificate
    push_cast at hq ⊢
    exact hq
  have hneg : (∫ t in (0:ℝ)..1, f t) ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_right (show (12/5:ℝ) ≤ 2*x by linarith) hneg
  change 2*x*(∫ t in (0:ℝ)..1, f t) < -(19/2:ℝ)
  linarith

end CapBounds

#print axioms CapBounds.interior
#print axioms CapBounds.exterior_of_taylor
