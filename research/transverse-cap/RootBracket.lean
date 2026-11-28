import BesselProfiles

namespace CapRoot
open scoped BigOperators
open CapBessel

private noncomputable def poly (s : ℝ) : ℝ :=
  1-s/4+s^2/64-s^3/2304+s^4/147456-s^5/14745600

/-- Six terms of the defining normalized J₀ series, with a uniform
absolute remainder on 0≤x²≤6. The larger argument is needed at the wall. -/
theorem wall_taylor (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 6) :
    |profile 0 s - poly s| ≤ 1/5000 := by
  let f := fun k : ℕ => (-1:ℝ)^k * coeff 0 s k
  have pos (k : ℕ) : 0 ≤ coeff 0 s k := by
    induction k with
    | zero => simp [coeff]
    | succ k ih => rw [coeff]; positivity
  have hbase : coeff 0 s 6 ≤ 1/10000 := by
    have hpow := pow_le_pow_left₀ hs hu 6
    norm_num [coeff] at *
    nlinarith only [hpow]
  have ht (k : ℕ) : coeff 0 s (k+6) ≤ 1/10000*(1/2:ℝ)^k := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [show k.succ+6=(k+6)+1 by omega, coeff, pow_succ, ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      apply (div_le_iff₀ (by positivity)).2
      push_cast
      nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k]
  have hnorm (k : ℕ) : ‖f (k+6)‖ ≤ 1/10000*(1/2:ℝ)^k := by
    simpa [f,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (pos _)] using ht k
  have hg : HasSum (fun k : ℕ => (1/10000:ℝ)*(1/2:ℝ)^k) (1/5000:ℝ) := by
    rw [show (1/5000:ℝ) = (1/10000:ℝ)*2 by norm_num]
    exact hasSum_geometric_two.mul_left (1/10000:ℝ)
  have hsum : Summable f := (summable_nat_add_iff 6).1 (Summable.of_norm_bounded hg.summable hnorm)
  have split := hsum.sum_add_tsum_nat_add 6
  have hfinite : (∑ i ∈ Finset.range 6, f i) = poly s := by
    norm_num [f,poly,Finset.sum_range_succ,coeff]
    <;> ring
  have he : profile 0 s - poly s = ∑' k : ℕ, f (k+6) := by
    change (∑' k, f k) - poly s = _
    linarith [hfinite,split]
  rw [he]
  exact tsum_of_norm_bounded hg hnorm

private theorem positive_before (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ (12/5:ℝ)^2) :
    0 < profile 0 s := by
  let d := (12/5:ℝ)^2-s
  have hd : 0 ≤ d := sub_nonneg.mpr hu
  have he : poly s = 608149/244140625+846791/7812500*d+46727/5000000*d^2+
      1081/3600000*d^3+89/18432000*d^4+d^5/14745600 := by dsimp [poly,d]; ring
  have hf : 1/5000 < poly s := by
    rw [he]
    have hp : 0 ≤ 846791/7812500*d+46727/5000000*d^2+
      1081/3600000*d^3+89/18432000*d^4+d^5/14745600 := by positivity
    linarith
  have h := (abs_le.mp (wall_taylor s hs (by nlinarith))).1
  linarith

/-- Any first positive zero of the normalized J₀ profile lies in the
band used by the independent free/coupled slope certificates. -/
theorem half_first_zero (z : ℝ) (hz : 0 < z) (hzero : profile 0 (z^2)=0)
    (hbefore : ∀ x, 0 < x → x < z → 0 < profile 0 (x^2)) :
    6/5 < z/2 ∧ z/2 < 121/100 := by
  have hi : profile 0 ((121/50:ℝ)^2) < 0 := by
    have h := (abs_le.mp (wall_taylor ((121/50:ℝ)^2) (by norm_num) (by norm_num))).2
    norm_num [poly] at h
    linarith
  constructor
  · by_contra! h
    have hh := positive_before (z^2) (sq_nonneg _) (pow_le_pow_left₀ hz.le (by linarith : z ≤ 12/5) 2)
    linarith
  · by_contra! h
    rcases eq_or_lt_of_le (show (121/50:ℝ) ≤ z by linarith) with he|hlt
    · rw [he,hzero] at hi
      linarith
    · have hp := hbefore (121/50) (by norm_num) hlt
      linarith

/-- For the first positive zero, the normalized free spectator slope lies
at least one half below the coupled slope at the axis of the half-cap. -/
theorem half_cap_separation (z : ℝ) (hz : 0 < z) (hzero : profile 0 (z^2)=0)
    (hbefore : ∀ x, 0 < x → x < z → 0 < profile 0 (x^2)) :
    2*(z/2)*(∫ t in (0:ℝ)..1,
      CapBounds.exteriorIntegrand (profile 0) (profile 1) (z/2) t) + 1/2 <
      -4*Real.exp (2*Real.cos (z/2))*Real.sin (z/2) := by
  have ⟨hl, hu⟩ := half_first_zero z hz hzero hbefore
  linarith only [CapBounds.interior (z/2) hl.le hu.le, CapBessel.exterior (z/2) hl.le hu.le]

end CapRoot
#print axioms CapRoot.wall_taylor
#print axioms CapRoot.half_first_zero
#print axioms CapRoot.half_cap_separation
