import Mathlib

namespace DusartFinite

def Window (x : ℝ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x)^2))

def Range (a b : ℕ) : Prop := ∀ x : ℝ, a ≤ x → x < b → Window x

theorem join {a b c : ℕ} (hl : Range a b) (hr : Range b c) : Range a c := by
  intro x ha hc
  by_cases h : x < (b : ℝ)
  · exact hl x ha h
  · exact hr x (le_of_not_gt h) hc

def valid (stop gap a : ℕ) : List ℕ → Bool
  | [] => decide (stop ≤ a)
  | q :: qs => decide (q.Prime ∧ q ≤ a + gap) && valid stop gap q qs

private theorem witness (stop gap : ℕ) (qs : List ℕ) (a : ℕ)
    (hc : valid stop gap a qs = true) (x : ℝ) (ha : a ≤ x) (hs : x < stop) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + gap := by
  induction qs generalizing a with
  | nil =>
    have h : stop ≤ a := of_decide_eq_true hc
    have h' : (stop : ℝ) ≤ a := by exact_mod_cast h
    linarith
  | cons q qs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : x < (q : ℝ)
    · have hq : (q : ℝ) ≤ a + (gap : ℝ) := by exact_mod_cast hc.1.2
      exact ⟨q, hc.1.1, h, by linarith⟩
    · exact ih q hc.2 (le_of_not_gt h)

private theorem log_anchor : Real.log 400000 ≤ 129/10 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (400000 : ℝ)^10 < (Real.exp 1)^129 :=
    lt_of_lt_of_le (by norm_num : (400000 : ℝ)^10 < (2718/1000 : ℝ)^129)
      (pow_le_pow_left₀ (by norm_num) he 129)
  have h := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h
  norm_num at h ⊢
  linarith

/-- The integer budget is checked at the worst endpoints of each band.
Concavity bounds log x by the tangent based at 400000. -/
theorem certified_band (a stop gap : ℕ) (qs : List ℕ) (hc : valid stop gap a qs = true)
    (hbudget : 25 * gap * (4760000+stop)^2 ≤ a * 400000^2)
    (ha : 396738 ≤ a) : Range a stop := by
  intro x hax hxs
  have hstart : (396738 : ℝ) ≤ a := by exact_mod_cast ha
  have xpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have tangent := Real.log_le_sub_one_of_pos (div_pos xpos (by norm_num : (0:ℝ)<400000))
  rw [Real.log_div xpos.ne' (by norm_num)] at tangent
  have hL : Real.log x ≤ (4760000+(stop:ℝ))/400000 := by linarith [log_anchor]
  have hs : (Real.log x)^2 ≤ ((4760000+(stop:ℝ))/400000)^2 :=
    pow_le_pow_left₀ hlog.le hL 2
  have cast_budget : 25*(gap:ℝ)*(4760000+(stop:ℝ))^2 ≤ (a:ℝ)*400000^2 := by
    exact_mod_cast hbudget
  have hb : (gap:ℝ) * (25*((4760000+(stop:ℝ))/400000)^2) ≤ a := by
    linarith only [cast_budget]
  have hsmall : (gap:ℝ) * (25*(Real.log x)^2) ≤ x := calc
    _ ≤ (gap:ℝ) * (25*((4760000+(stop:ℝ))/400000)^2) := by gcongr
    _ ≤ x := hb.trans hax
  have hwidth := (le_div_iff₀ (by positivity : 0 < 25*(Real.log x)^2)).mpr hsmall
  obtain ⟨q,hp,hl,hu⟩ := witness stop gap qs a hc x hax hxs
  refine ⟨q,hp,hl,hu.trans ?_⟩
  calc x + (gap:ℝ) ≤ x + x/(25*(Real.log x)^2) := add_le_add_left hwidth _
       _ = _ := by ring

theorem finite_interval : Range 396738 396833 :=
  certified_band _ _ 95 [396833] (by decide) (by decide) (by decide)

end DusartFinite

#print axioms DusartFinite.finite_interval
