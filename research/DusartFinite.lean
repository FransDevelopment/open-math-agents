import Mathlib

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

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
  have he : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (400000 : ℝ)^10 < (Real.exp 1)^129 :=
    lt_of_lt_of_le (by norm_num : (400000 : ℝ)^10 < (271828/100000 : ℝ)^129)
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
  calc x + (gap:ℝ) ≤ x + x/(25*(Real.log x)^2) := by linarith only [hwidth]
       _ = _ := by ring

private theorem cert_band_0 : Range 396738 398119 :=
  certified_band 396738 398119 95 [396833, 396919, 397013, 397099, 397183, 397259, 397351, 397433, 397519, 397597, 397687, 397763, 397849, 397939, 398033, 398119]
    (by decide) (by decide) (by decide)
private theorem cert_band_1 : Range 398119 399439 :=
  certified_band 398119 399439 94 [398213, 398303, 398393, 398477, 398569, 398627, 398711, 398771, 398863, 398941, 399031, 399107, 399197, 399283, 399353, 399439]
    (by decide) (by decide) (by decide)
private theorem cert_band_2 : Range 399439 400000 :=
  certified_band 399439 400000 96 [399527, 399617, 399691, 399787, 399871, 399953, 400033]
    (by decide) (by decide) (by decide)
private theorem cert_join_0_0 : Range 396738 399439 := join cert_band_0 cert_band_1
private theorem cert_join_1_0 : Range 396738 400000 := join cert_join_0_0 cert_band_2
theorem finite_interval : Range 396738 400000 := cert_join_1_0
end DusartFinite
#print axioms DusartFinite.finite_interval
