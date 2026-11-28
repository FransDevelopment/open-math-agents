import OMAReductions.R_oeis_a182749_R1
import DusartAnalytic

open OMA.S_oeis_a182749 OMA.R_oeis_a182749_R1

namespace SchoenfieldEventual

/-- Only the interval at the actual decimal root is used here. -/
private theorem decimal_prime_on_tail (K p m B : ℕ) (hKm : K ≤ m) (hp : 5 ≤ p)
    (hpm : p ≤ m) (hB : 0 < B) (hb : B*3^((p-1)*m) < 10^(p*m-1))
    (gap : ∀ y : ℝ, (3:ℝ)^K < y → ∃ q : ℕ, q.Prime ∧ y < q ∧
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
  have hstart : (3:ℝ)^K ≤ 3^m := pow_le_pow_right₀ (by norm_num) hKm
  obtain ⟨q,hq,hlo,hhi⟩ := gap x (hstart.trans_lt hsmall)
  have hqm : 3^m < q := by exact_mod_cast hsmall.trans hlo
  have hm : 0 < m := by omega
  have hlog := log_large_of_three_power m p x hpm hm hsmall
  have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hlog1 : 1 < Real.log x := by linarith
  let u : ℝ := 1/(25*(Real.log x)^2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hratio : (q:ℝ)/x ≤ 1+u := (div_le_iff₀ hx).mpr (by simpa only [mul_comm x] using hhi)
  have hfrac : ((p-1:ℕ):ℝ)*u < 1 := by
    have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    dsimp [u]
    rw [hcast, mul_one_div, div_lt_iff₀ (by positivity : 0 < 25*(Real.log x)^2)]
    nlinarith [mul_self_nonneg (Real.log x-1)]
  have hhi' : ((q:ℝ)/x)^(p-1) < 10 := calc
    ((q:ℝ)/x)^(p-1) ≤ (Real.exp u)^(p-1) :=
      pow_le_pow_left₀ (by positivity) (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp u)) _
    _ = Real.exp (((p-1:ℕ):ℝ)*u) := (Real.exp_nat_mul u _).symm
    _ < Real.exp 1 := Real.exp_lt_exp.mpr hfrac
    _ < 10 := lt_trans Real.exp_one_lt_three (by norm_num)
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

/-- An interval estimate beyond 3^K suffices for every eligible n ≥ K²:
n=p*m and p≤m force K≤m. -/
theorem of_prime_cutoff (K : ℕ) (gap : ∀ y : ℝ, (3:ℝ)^K < y →
    ∃ q : ℕ, q.Prime ∧ y < q ∧ (q:ℝ) ≤ y*(1+1/(25*(Real.log y)^2)))
    (n : ℕ) (hKn : K^2 ≤ n) (hn : 0 < n) (hs : ¬ Squarefree n) (h4 : n ≠ 4) :
    ∃ W, Candidate n W := by
  obtain ⟨p,m,B,hp,hnpm,hm3,hpm,hB,hdiv,hcard,hsize,_,hfresh⟩ :=
    baseline_checked n hn hs h4
  have hKm : K ≤ m := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (Nat.zero_le m) h
    have hnm := Nat.mul_le_mul_right m hpm
    simp only [pow_two] at hKn
    omega
  have hp2 := hp.two_le
  have hbudget := decimal_budget p m B hp2 hm3
    (hsize.trans (Nat.pow_le_pow_left (by omega : 2*p ≤ 4*p) m))
  have hw : ∃ q : ℕ, q.Prime ∧ 3^m < q ∧
        10^(p*m-1) ≤ B*q^(p-1) ∧ B*q^(p-1)<10^(p*m) := by
    by_cases hPS : p=2 ∨ p=3
    · apply bertrand_prime_window (by omega) hB (by positivity) hPS
      rw [← pow_mul, Nat.mul_comm m]
      exact hbudget.le
    · have hNE : p ≠ 4 := by intro e; rw [e] at hp; norm_num at hp
      exact decimal_prime_on_tail K p m B hKm (by omega) hpm hB hbudget gap
  obtain ⟨q,hq,hbig,hl,hu⟩ := hw
  have hmq : m < q := by have := unchanged 3 m (by decide); omega
  exact ⟨_, candidate_of_prime_power_window hp.pos hnpm hdiv hcard hq
    (hfresh q hq hmq) (hnpm.symm ▸ hl) (hnpm.symm ▸ hu)⟩

open Filter in
theorem of_eventual_theta
    (theta : ∀ᶠ z : ℝ in atTop,
      |Chebyshev.theta z - z| < (1/100 : ℝ)*z/(Real.log z)^2) :
    ∀ᶠ n : ℕ in atTop, 0 < n → ¬ Squarefree n → n ≠ 4 → ∃ W, Candidate n W := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp theta
  obtain ⟨K,hK⟩ := exists_nat_ge (max Z 3)
  have hnat : K ≤ 3^K := by have := unchanged 3 K (by decide); omega
  have hcut : max Z 3 ≤ (3:ℝ)^K := hK.trans (by exact_mod_cast hnat)
  apply eventually_atTop.mpr
  refine ⟨K^2,fun n hn ↦ of_prime_cutoff K ?_ n hn⟩
  intro x hx
  have hx3 : 3 < x := (le_max_right Z 3 |>.trans hcut).trans_lt hx
  have xpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le xpos).mpr (by linarith [Real.exp_one_lt_three])
  apply DusartAnalytic.prime_interval_of_theta_error x xpos hlog
  intro z hz
  have hZz : Z ≤ z := (le_max_left Z 3 |>.trans hcut).trans (hx.le.trans hz)
  apply (hZ z hZz).le.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by norm_num) (xpos.le.trans hz)

end SchoenfieldEventual

#print axioms SchoenfieldEventual.of_prime_cutoff
#print axioms SchoenfieldEventual.of_eventual_theta
