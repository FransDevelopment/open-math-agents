import Diagonal
import DusartAnalytic

namespace WeakTail
open OMA.S_oeis_a182749 OMA.R_oeis_a182749_R1

/-- This log-scale error at large x suffices for the diagonal. -/
def ThetaTail : Prop := ∀ z : ℝ, (3:ℝ)^174 < z →
  |Chebyshev.theta z-z| ≤ z / (2*Real.log z)

theorem prime_window (H : ThetaTail) (x : ℝ) (hx : (3:ℝ)^174 < x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x) := by
  have h9 : (9:ℝ) < x := (by norm_num : (9:ℝ) ≤ 3^174).trans_lt hx
  have hpos : 0 < x := by linarith
  have h2 : 2 < Real.log x := by
    apply (Real.lt_log_iff_exp_lt hpos).2
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith [mul_pos (sub_pos.mpr Real.exp_one_lt_three) (show 0 < 3+Real.exp 1 by positivity)]
  let d := 2/Real.log x
  let y := x*(1+d)
  have hlpos : 0 < Real.log x := by linarith
  have hd : 0 < d := div_pos (by norm_num) hlpos
  have hd1 : d ≤ 1 := (div_le_iff₀ hlpos).2 (by linarith)
  have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_pos hpos hd]
  have hyx : y ≤ 2*x := by dsimp [y]; nlinarith [mul_le_mul_of_nonneg_left hd1 hpos.le]
  have hlog := Real.log_le_log hpos hxy
  have cv (z : ℝ) : z/(2*Real.log x) = z*d/4 := by dsimp [d]; field_simp [hlpos.ne'] <;> ring
  have upper := (abs_le.mp (H x hx)).2
  rw [cv] at upper
  have lower := (abs_le.mp (H y (hx.trans_le hxy))).1
  have e : y/(2*Real.log y) ≤ y*d/4 := by
    rw [← cv]
    apply div_le_div_of_nonneg_left (hpos.le.trans hxy) (by positivity)
    linarith
  apply DusartAnalytic.prime_of_theta_rise hpos.le hxy
  have hy : y=x+x*d := by dsimp [y]; ring
  nlinarith [mul_le_mul_of_nonneg_right hyx hd.le,mul_pos hpos hd]

private theorem decimal_prime_on_tail (K p m B : ℕ) (hKm : K ≤ m) (hp : 2 ≤ p)
    (hpm : p ≤ m) (hB : 0 < B) (hb : B*3^((p-1)*m) < 10^(p*m-1))
    (gap : ∀ y : ℝ, (3:ℝ)^K < y → ∃ q : ℕ, q.Prime ∧ y < q ∧
      (q:ℝ) ≤ y*(1+2/Real.log y)) :
    ∃ q : ℕ, q.Prime ∧ 3^m < q ∧ 10^(p*m-1) ≤ B*q^(p-1) ∧ B*q^(p-1) < 10^(p*m) := by
  let k := p-1
  let L : ℝ := 10^(p*m-1)
  let x : ℝ := (L/(B:ℝ)) ^ (1/(k:ℝ))
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hbr : (0:ℝ) < B := by exact_mod_cast hB
  have hL : 0 < L := by dsimp [L]; positivity
  have ha : 0 < L/(B:ℝ) := div_pos hL hbr
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hroot : x^k = L/(B:ℝ) := by
    rw [← Real.rpow_natCast]
    dsimp only [x]
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hkr.ne', Real.rpow_one]
  have hBx : (B:ℝ)*x^k = L := by rw [hroot]; field_simp
  have hsmall : (3:ℝ)^m < x := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h k) hbr.le
    rw [hBx, ← pow_mul, Nat.mul_comm m k] at H
    have H' : (B:ℝ)*3^(k*m) < L := by dsimp only [k,L]; exact_mod_cast hb
    linarith
  have hstart : (3:ℝ)^K ≤ 3^m := pow_le_pow_right₀ (by norm_num) hKm
  obtain ⟨q,hq,hlo,hhi⟩ := gap x (hstart.trans_lt hsmall)
  have hqm : 3^m < q := by exact_mod_cast hsmall.trans hlo
  have hm : 0 < m := by omega
  have hlog := log_large_of_three_power m p x hpm hm hsmall
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hlpos : 0 < Real.log x := by linarith
  let u := 2/Real.log x
  have hratio : (q:ℝ)/x ≤ 1+u := (div_le_iff₀ hx).mpr (by simpa only [mul_comm x] using hhi)
  have hfrac : ((p-1:ℕ):ℝ)*u < 2 := by
    have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    dsimp [u]
    rw [hcast, ← mul_div_assoc, div_lt_iff₀ hlpos]
    linarith
  have hhi' : ((q:ℝ)/x)^(p-1) < 10 := calc
    ((q:ℝ)/x)^(p-1) ≤ (Real.exp u)^(p-1) :=
      pow_le_pow_left₀ (by positivity) (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp u)) _
    _ = Real.exp (((p-1:ℕ):ℝ)*u) := (Real.exp_nat_mul u _).symm
    _ < Real.exp 2 := Real.exp_lt_exp.mpr hfrac
    _ < 10 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
        mul_pos (sub_pos.mpr Real.exp_one_lt_three) (show 0 < 3+Real.exp 1 by positivity)]
  refine ⟨q,hq,hqm,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le k) hbr.le
    rw [hBx] at H
    dsimp only [k,L] at H
    exact_mod_cast H
  · change ((q:ℝ)/x)^k < 10 at hhi'
    rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hhi'
    have H : (B:ℝ)*(q:ℝ)^k < 10^(p*m) := calc
      _ < (B:ℝ)*(10*x^k) := mul_lt_mul_of_pos_left hhi' hbr
      _ = 10*((B:ℝ)*x^k) := by ring
      _ = 10*L := by rw [hBx]
      _ = _ := by
        have hn : 0 < p*m := Nat.mul_pos (by omega) hm
        dsimp only [L]
        conv_rhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
        ring
    exact_mod_cast H


/-- The original conjecture, including its exception at four, follows
from the one-logarithm theta bound above the new explicit cutoff. -/
theorem diagonal_of_theta (H : ThetaTail) : type_of% @OMA.S_oeis_a182749.main := by
  intro n hn hs
  constructor
  · rintro hw rfl
    exact no_candidate_four hw
  · intro h4
    by_cases hu : n ≤ 30000
    · exact Diagonal.through_30000 n hn hu hs h4
    obtain ⟨p,m,B,hp,hnpm,hm3,hpm,hB,hdiv,hcard,hsize,_,hfresh⟩ :=
      baseline_checked n hn hs h4
    have hm : 174 ≤ m := by
      by_contra! hh
      have hsq := Nat.mul_le_mul (show m ≤ 173 by omega) (show m ≤ 173 by omega)
      have hnm := Nat.mul_le_mul_right m hpm
      omega
    have hbudget := decimal_budget p m B hp.two_le hm3
      (hsize.trans (Nat.pow_le_pow_left (by omega : 2*p ≤ 4*p) m))
    obtain ⟨q,hq,hqm,hl,hu'⟩ := decimal_prime_on_tail 174 p m B hm hp.two_le hpm hB hbudget
      (prime_window H)
    have hmq : m < q := by have := unchanged 3 m (by decide); omega
    exact ⟨_,candidate_of_prime_power_window hp.pos hnpm hdiv hcard hq
      (hfresh q hq hmq) (hnpm.symm ▸ hl) (hnpm.symm ▸ hu')⟩

/-- Rosser and Schoenfeld (1962), Theorem 4, equations (3.14) and (3.15),
are stated here as inputs so their exact thresholds can be audited. -/
theorem tail_of_rosser_schoenfeld
    (lo : ∀ z : ℝ, 563 ≤ z → z*(1-1/(2*Real.log z)) < Chebyshev.theta z)
    (hi : ∀ z : ℝ, 1 < z → Chebyshev.theta z < z*(1+1/(2*Real.log z))) : ThetaTail := by
  intro z hz
  have h563 : (563:ℝ) ≤ z := (by norm_num : (563:ℝ) ≤ 3^174).trans hz.le
  have hl := lo z h563
  have hh := hi z (by linarith)
  apply abs_le.mpr
  constructor <;> linarith [show z*(1-1/(2*Real.log z)) = z-z/(2*Real.log z) by ring,
    show z*(1+1/(2*Real.log z)) = z+z/(2*Real.log z) by ring]

theorem diagonal_of_rosser_schoenfeld
    (lo : ∀ z : ℝ, 563 ≤ z → z*(1-1/(2*Real.log z)) < Chebyshev.theta z)
    (hi : ∀ z : ℝ, 1 < z → Chebyshev.theta z < z*(1+1/(2*Real.log z))) :
    type_of% @OMA.S_oeis_a182749.main :=
  diagonal_of_theta (tail_of_rosser_schoenfeld lo hi)

end WeakTail
#print axioms WeakTail.prime_window
#print axioms WeakTail.diagonal_of_theta
#print axioms WeakTail.tail_of_rosser_schoenfeld
#print axioms WeakTail.diagonal_of_rosser_schoenfeld
