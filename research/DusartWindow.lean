import Mathlib

namespace OMA.A182749Window
/-- Dusart (2010), Proposition 6.8, supplies exactly the prime in the
hypothesis. The ensuing narrow-window and freshness estimates are elementary. -/
theorem prime_window_from_dusart (p m : ℕ) (x : ℝ) (hp : 5 ≤ p)
    (hx : 396738 < x) (hfresh : (3:ℝ)^m < x) (hlog : (p:ℝ) < Real.log x)
    (dusart : ∀ y : ℝ, 396738 < y → ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q:ℝ) ≤ y*(1+1/(25*(Real.log y)^2))) :
    ∃ q : ℕ, q.Prime ∧ 3^m < q ∧ x ≤ q ∧ ((q:ℝ)/x)^(p-1) < 10 := by
  obtain ⟨q,hq,hlo,hhi⟩ := dusart x hx
  have hx0 : 0 < x := by linarith
  have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hlog1 : 1 < Real.log x := by linarith
  let u : ℝ := 1/(25*(Real.log x)^2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hratio : (q:ℝ)/x ≤ 1+u := (div_le_iff₀ hx0).mpr (by simpa only [mul_comm x] using hhi)
  have hfrac : ((p-1:ℕ):ℝ)*u < 1 := by
    have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    dsimp [u]
    rw [hcast, mul_one_div, div_lt_iff₀ (by positivity : 0 < 25*(Real.log x)^2)]
    nlinarith [mul_self_nonneg (Real.log x-1)]
  refine ⟨q,hq,?_,hlo,?_⟩
  · exact_mod_cast hfresh.trans_le hlo
  calc
    ((q:ℝ)/x)^(p-1) ≤ (Real.exp u)^(p-1) :=
      pow_le_pow_left₀ (by positivity) (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp u)) _
    _ = Real.exp (((p-1:ℕ):ℝ)*u) := (Real.exp_nat_mul u _).symm
    _ < Real.exp 1 := Real.exp_lt_exp.mpr hfrac
    _ < 10 := lt_trans Real.exp_one_lt_three (by norm_num)

/-- The power budget gives the logarithmic input of the prime-window lemma. -/
theorem log_large_of_three_power (m p : ℕ) (x : ℝ) (hp : p ≤ m) (hm : 0 < m)
    (hx : (3:ℝ)^m < x) : (p:ℝ) < Real.log x := by
  have h3 : (1:ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hl := Real.log_lt_log (by positivity : 0 < (3:ℝ)^m) hx
  rw [Real.log_pow] at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hp
  nlinarith [mul_pos hm' (sub_pos.mpr h3)]

/-- Convert Dusart's real interval to the integer digit bounds needed by
the original conjecture. The only analytic input is his explicit estimate. -/
theorem decimal_prime_from_dusart (p m B : ℕ) (hp : 5 ≤ p) (hpm : p ≤ m) (hB : 0 < B)
    (hb : B*3^((p-1)*m) < 10^(p*m-1))
    (ht : B*396739^(p-1) ≤ 10^(p*m-1))
    (dusart : ∀ y : ℝ, 396738 < y → ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q:ℝ) ≤ y*(1+1/(25*(Real.log y)^2))) :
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
  have hlarge : 396738 < x := by
    by_contra! h
    have hh : x < 396739 := by linarith
    have H : x^k < (396739:ℝ)^k := by gcongr
    have H' := mul_lt_mul_of_pos_left H hbr
    rw [hBx] at H'
    have H'' : (B:ℝ)*396739^k ≤ L := by dsimp only [k,L]; exact_mod_cast ht
    linarith
  have hm : 0 < m := by omega
  obtain ⟨q,hq,hqm,hlo,hhi⟩ := prime_window_from_dusart p m x hp hlarge hsmall
    (log_large_of_three_power m p x hpm hm hsmall) dusart
  refine ⟨q,hq,hqm,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo k) hbr.le
    rw [hBx] at H
    dsimp only [k,L] at H
    exact_mod_cast H
  · change ((q:ℝ)/x)^k < 10 at hhi
    rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hhi
    have H : (B:ℝ)*(q:ℝ)^k < 10^(p*m) := calc
      _ < (B:ℝ)*(10*x^k) := mul_lt_mul_of_pos_left hhi hbr
      _ = 10*((B:ℝ)*x^k) := by ring
      _ = 10*L := by rw [hBx]
      _ = _ := by
        have hn : 0 < p*m := Nat.mul_pos (by omega) hm
        dsimp only [L]
        conv_rhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
        ring
    exact_mod_cast H

end OMA.A182749Window
