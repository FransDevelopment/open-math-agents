import OMAReductions.R_oeis_a182749_R1
import DusartFinite

open OMA.S_oeis_a182749 OMA.R_oeis_a182749_R1

namespace TwoPrimeDiagonal

/-- Bertrand scales an arbitrary large target into the certified finite interval. -/
private theorem semiprime (x : ℝ) (hx : 10^13 ≤ x) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 5000 < r ∧ r < q ∧
      x < (r:ℝ)*q ∧ (r:ℝ)*q ≤ x*(1+1/2500) := by
  let s := ⌊x/800000⌋₊
  have hs : 1 ≤ s := (Nat.le_floor_iff' one_ne_zero).mpr (by norm_num at hx ⊢; linarith)
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul s (by omega)
  have hxq : x/800000 < q := Nat.lt_of_floor_lt hlo
  have hsf : (s:ℝ) ≤ x/800000 := Nat.floor_le (by norm_num at hx; linarith)
  have hhi' : (q:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hhi
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  let y := x/(q:ℝ)
  have hyl : 400000 ≤ y := (le_div_iff₀ hq0).mpr (by linarith)
  have hyu : y < 800000 := (div_lt_iff₀ hq0).mpr (by linarith)
  obtain ⟨r,hr,hl,hu⟩ := DusartFinite.finite_interval y (by norm_num; linarith)
    (by norm_num; linarith)
  have hexp : Real.exp 10 ≤ y := calc
    Real.exp 10 = Real.exp ((10:ℕ)*(1:ℝ)) := by norm_num
    _ = (Real.exp 1)^10 := Real.exp_nat_mul 1 10
    _ ≤ (3:ℝ)^10 := pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
    _ ≤ y := by norm_num; linarith
  have hlog := (Real.le_log_iff_exp_le (by linarith : 0 < y)).mpr hexp
  have hd : (2500:ℝ) ≤ 25*(Real.log y)^2 := by nlinarith [sq_nonneg (Real.log y-10)]
  have hrec : 1/(25*(Real.log y)^2) ≤ (1/2500:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hru : (r:ℝ) ≤ y*(1+1/2500) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hr0 : (5000:ℝ) < r := by linarith
  have hqr : (r:ℝ) < q := by norm_num at hx; linarith
  have hyq : y*q = x := div_mul_cancel₀ _ hq0.ne'
  refine ⟨r,q,hr,hq,by exact_mod_cast hr0,by exact_mod_cast hqr,?_,?_⟩
  · simpa only [hyq] using mul_lt_mul_of_pos_right hl hq0
  · calc
      (r:ℝ)*q ≤ (y*(1+1/2500))*q := mul_le_mul_of_nonneg_right hru hq0.le
      _ = (y*q)*(1+1/2500) := by ring
      _ = _ := by rw [hyq]

private theorem width (k : ℕ) (hk : k ≤ 5000) : (1+1/2500:ℝ)^k < 10 := calc
  _ ≤ (Real.exp (1/2500))^k := pow_le_pow_left₀ (by norm_num)
    (by simpa only [add_comm] using Real.add_one_le_exp (1/2500:ℝ)) _
  _ = Real.exp ((k:ℝ)*(1/2500)) := (Real.exp_nat_mul _ _).symm
  _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by
    have hk' : (k:ℝ) ≤ 5000 := by exact_mod_cast hk
    linarith only [hk'])
  _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  _ < 10 := by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
    mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three]

private theorem pair_window (n k B : ℕ) (hn : 0 < n) (hk : 0 < k) (hle : k ≤ 5000)
    (hB : 0 < B) (hsize : B*(10^13)^k ≤ 10^(n-1)) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 5000 < r ∧ r < q ∧
      10^(n-1) ≤ B*r^k*q^k ∧ B*r^k*q^k < 10^n := by
  let L : ℝ := 10^(n-1)
  let x : ℝ := (L/(B:ℝ)) ^ (1/(k:ℝ))
  have hbr : 0 < (B:ℝ) := by exact_mod_cast hB
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; positivity
  have ha := div_pos hL hbr
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hroot : x^k = L/(B:ℝ) := by
    rw [← Real.rpow_natCast]
    dsimp only [x]
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hkr.ne', Real.rpow_one]
  have hBx : (B:ℝ)*x^k = L := by rw [hroot]; field_simp
  have hxlarge : 10^13 ≤ x := by
    by_contra! h
    have H : x^k < ((10:ℝ)^13)^k := by gcongr
    have H' := mul_lt_mul_of_pos_left H hbr
    rw [hBx] at H'
    have hs : (B:ℝ)*((10:ℝ)^13)^k ≤ L := by dsimp [L]; exact_mod_cast hsize
    linarith
  obtain ⟨r,q,hr,hq,hr0,hrq,hlo,hhi⟩ := semiprime x hxlarge
  refine ⟨r,q,hr,hq,hr0,hrq,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le k) hbr.le
    rw [hBx,mul_pow,← mul_assoc] at H
    dsimp only [L] at H
    exact_mod_cast H
  · have H : (B:ℝ)*((r:ℝ)*q)^k < 10^n := calc
      _ ≤ B*(x*(1+1/2500))^k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hhi _) hbr.le
      _ = L*(1+1/2500)^k := by rw [mul_pow,← mul_assoc,hBx]
      _ < L*10 := mul_lt_mul_of_pos_left (width _ hle) hL
      _ = _ := by dsimp [L]; conv_rhs => rw [show n = (n-1)+1 by omega,pow_succ]
    rw [mul_pow,← mul_assoc] at H
    exact_mod_cast H

/-- For every prime from 17 through 5000, every exponent at least three
has a witness with the exact number of decimal digits prescribed by its index. -/
theorem prime_power (p a : ℕ) (hp : p.Prime) (h17 : 17 ≤ p) (hmax : p ≤ 5000) :
    ∃ W, Candidate (p^(a+3)) W := by
  let E := p^(a+1)
  let B := p^(E-1)
  let n := p^(a+3)
  have hn : n = (p*p)*E := by dsimp [n,E]; rw [show a+3 = ((a+1)+1)+1 by omega,pow_succ,pow_succ]; ring
  have hg : ∀ j : ℕ, j+4 ≤ p^(j+1) := by
    intro j
    induction j with
    | zero => simpa using (show 4 ≤ p by omega)
    | succ j ih =>
      rw [pow_succ]
      have H := Nat.mul_le_mul ih (show 2 ≤ p by omega)
      omega
  have hE : a+4 ≤ E := hg a
  have hpE : p ≤ E := by
    have H := Nat.pow_le_pow_right hp.pos (show 1 ≤ a+1 by omega)
    simpa [E] using H
  have hbig : 17*E ≤ n := by
    rw [hn]
    apply Nat.mul_le_mul_right
    nlinarith
  have hsize : B*(10^13)^(p-1) ≤ 10^(n-1) := calc
    _ ≤ ((10^4)^(E-1))*(10^13)^(p-1) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (show p ≤ 10^4 by omega) _)
    _ = 10^(4*(E-1)+13*(p-1)) := by rw [pow_add,pow_mul,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hB : 0 < B := pow_pos hp.pos _
  have hnpos : 0 < n := pow_pos hp.pos _
  obtain ⟨r,q,hr,hq,hr0,hrq,hl,hu⟩ := pair_window n (p-1) B hnpos (by omega) (by omega) hB hsize
  have hpr : p ≠ r := by omega
  have hpq : p ≠ q := by omega
  have hbase : n ∣ B := pow_dvd_pow _ (by omega : a+3 ≤ E-1)
  have hcard : (B*r^(p-1)).divisors.card = E*p := by
    rw [(Nat.coprime_pow_primes (E-1) (p-1) hp hr hpr).card_divisors_mul]
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hr]
    rw [show E-1+1=E by omega,show p-1+1=p by omega]
  have hcop : (B*r^(p-1)).Coprime q := Nat.coprime_mul_iff_left.mpr
    ⟨((Nat.coprime_primes hp hq).mpr hpq).pow_left _, ((Nat.coprime_primes hr hq).mpr hrq.ne).pow_left _⟩
  exact ⟨_, candidate_of_prime_power_window hp.pos (by rw [hn]; ring : n = p*(E*p))
    (dvd_mul_of_dvd_left hbase _) hcard hq hcop hl hu⟩

end TwoPrimeDiagonal

#print axioms TwoPrimeDiagonal.prime_power
