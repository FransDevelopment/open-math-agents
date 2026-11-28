import Bounds

namespace CapBessel
open MeasureTheory Filter
open scoped Topology BigOperators

/-- Coefficients before the alternating sign in the normalized Bessel series.
The argument s is the square of the Bessel argument. -/
def coeff (j : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff j s k * (s/4 / (((k:ℝ)+1)*((k:ℝ)+1+j)))

def profile (j : ℕ) (s : ℝ) : ℝ := ∑' k : ℕ, (-1:ℝ)^k * coeff j s k

private theorem ratio {s : ℝ} (hs : s ≤ 3/2) (j k : ℕ) :
    s/4 / (((k:ℝ)+1)*((k:ℝ)+1+j)) ≤ 3/8 := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hj := Nat.cast_nonneg (α:=ℝ) j
  nlinarith [mul_nonneg hk hj, sq_nonneg (k:ℝ)]

private theorem coeff_pos {s : ℝ} (hs : 0 ≤ s) (j k : ℕ) : 0 ≤ coeff j s k := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih => rw [coeff]; positivity

private theorem coeff_bound {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) (j k : ℕ) :
    coeff j s k ≤ (3/8:ℝ)^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff,pow_succ]
    exact mul_le_mul ih (ratio hm j k) (by positivity) (by positivity)

private theorem terms_bound {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) (j k : ℕ) :
    ‖(-1:ℝ)^k*coeff j s k‖ ≤ (3/8:ℝ)^k := by
  simpa [norm_mul, norm_pow, Real.norm_eq_abs,abs_of_nonneg (coeff_pos hs j k)] using coeff_bound hs hm j k

private theorem anti {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) (j : ℕ) : Antitone (coeff j s) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [coeff]
  exact (mul_le_mul_of_nonneg_left ((ratio hm j k).trans (by norm_num : (3/8:ℝ) ≤ 1))
    (coeff_pos hs j k)).trans_eq (mul_one _)

private theorem geom : Summable (fun k : ℕ => (3/8:ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem converges (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1:ℝ)^i*coeff j s i) atTop (𝓝 (profile j s)) :=
  (Summable.of_norm_bounded geom (terms_bound hs hm j)).hasSum.tendsto_sum_nat

theorem taylor {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) :
    1-s/4 ≤ profile 0 s ∧ 0 ≤ profile 1 s ∧ profile 1 s ≤ 1-s/8+s^2/192 := by
  have h0 := Antitone.alternating_series_le_tendsto (converges 0 hs hm) (anti hs hm 0) 1
  have h1 := Antitone.alternating_series_le_tendsto (converges 1 hs hm) (anti hs hm 1) 1
  have h2 := Antitone.tendsto_le_alternating_series (converges 1 hs hm) (anti hs hm 1) 1
  norm_num [Finset.sum_range_succ, coeff] at h0 h1 h2
  exact ⟨by linarith,by linarith,by nlinarith⟩

private def clip (s : ℝ) := max 0 (min s (3/2))

private theorem clip_mem (s : ℝ) : 0 ≤ clip s ∧ clip s ≤ 3/2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

private theorem clip_id {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 3/2) : clip s = s := by
  simp [clip,min_eq_left hm,max_eq_right hs]

private theorem coeff_continuous (j k : ℕ) : Continuous (fun s => coeff j (clip s) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [coeff]
    have hc : Continuous clip := by unfold clip; fun_prop
    fun_prop

private theorem profile_continuous (j : ℕ) : Continuous (fun s => profile j (clip s)) := by
  apply continuous_tsum (fun k => continuous_const.mul (coeff_continuous j k)) geom
  intro k s
  exact terms_bound (clip_mem s).1 (clip_mem s).2 j k

/-- The exterior slope bound for the Bessel series itself on the whole frequency band. -/
theorem exterior (x : ℝ) (hl : 6/5 ≤ x) (hu : x ≤ 121/100) :
    2*x*(∫ t in (0:ℝ)..1, CapBounds.exteriorIntegrand (profile 0) (profile 1) x t) < -(19/2:ℝ) := by
  let A := fun s => profile 0 (clip s)
  let U := fun s => profile 1 (clip s)
  have hc : Continuous (CapBounds.exteriorIntegrand A U x) := by
    have hA : Continuous A := profile_continuous 0
    have hU : Continuous U := profile_continuous 1
    unfold CapBounds.exteriorIntegrand CapBounds.radial
    fun_prop
  have h := CapBounds.exterior_of_taylor A U x hl hu (fun _ _ => hc.intervalIntegrable _ _)
    (fun s h0 h1 => by simpa [A,U,clip_id h0 h1] using taylor h0 h1)
  have heq : (∫ t in (0:ℝ)..1, CapBounds.exteriorIntegrand (profile 0) (profile 1) x t) =
      ∫ t in (0:ℝ)..1, CapBounds.exteriorIntegrand A U x t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have ht2 := pow_le_pow_left₀ ht.1 ht.2 2
    have hx2 := pow_le_pow_left₀ (show 0 ≤ x by linarith) hu 2
    have hr0 : 0 ≤ CapBounds.radial x t := mul_nonneg (sq_nonneg _) (by nlinarith)
    have hr1 : CapBounds.radial x t ≤ 3/2 := by
      unfold CapBounds.radial
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg t)]
    simp [CapBounds.exteriorIntegrand,A,U,clip_id hr0 hr1]
  rwa [heq]

end CapBessel

#print axioms CapBessel.taylor
#print axioms CapBessel.exterior
