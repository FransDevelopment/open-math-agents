import OMAReductions.R_oeis_a182749_R1
import DusartFinite

open OMA.S_oeis_a182749 OMA.R_oeis_a182749_R1

namespace EffectiveFamilies

/-- A fixed 1.21 prime ratio on the unbounded tail suffices. The tighter finite
certificate supplies the same ratio below the join. -/
private theorem prime_ratio
    (tail : ∀ x : ℝ, 7713133853 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧
      (q:ℝ) ≤ (121/100:ℝ)*x) (x : ℝ) (hx : 396738 < x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ (121/100:ℝ)*x := by
  by_cases ht : 7713133853 ≤ x
  · exact tail x ht
  obtain ⟨q,hq,hlo,hhi⟩ := DusartFinite.finite_interval x (by exact_mod_cast hx.le) (by change x < (7713133854:ℝ); linarith)
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by linarith [Real.exp_one_lt_three])
  have hd : (25:ℝ) ≤ 25*(Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x - 1)]
  have hrec : 1/(25*(Real.log x)^2) ≤ (1/25:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hfactor : 1+1/(25*(Real.log x)^2) ≤ (121/100:ℝ) := by linarith
  exact ⟨q,hq,hlo,hhi.trans (by simpa only [mul_comm x] using mul_le_mul_of_nonneg_left hfactor hx0.le)⟩

private theorem decimal_prime_from_ratio (p m B : ℕ) (hp : 5 ≤ p) (hle : p ≤ 13) (hm : 0 < m) (hB : 0 < B)
    (hb : B*3^((p-1)*m) < 10^(p*m-1))
    (ht : B*396739^(p-1) ≤ 10^(p*m-1))
    (ratio : ∀ y : ℝ, 396738 < y → ∃ q : ℕ, q.Prime ∧ y < q ∧
      (q:ℝ) ≤ (121/100:ℝ)*y) :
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
  obtain ⟨q,hq,hlo,hupper⟩ := ratio x hlarge
  have hqm : 3^m < q := by exact_mod_cast hsmall.trans hlo
  have hratio := (div_le_iff₀ hx).mpr hupper
  have hhi : ((q:ℝ)/x)^k < 10 := calc
    _ ≤ (121/100:ℝ)^k := pow_le_pow_left₀ (by positivity) hratio _
    _ ≤ (121/100:ℝ)^12 := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
    _ < 10 := by norm_num
  refine ⟨q,hq,hqm,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le k) hbr.le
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

/-- Every eligible index with a prime divisor at most thirteen admits a witness
once the fixed-ratio Chebyshev estimate is supplied. -/
theorem effective_families
    (tail : ∀ x : ℝ, 7713133853 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧
      (q:ℝ) ≤ (121/100:ℝ)*x)
    (n : ℕ) (hn : 0 < n) (hs : ¬ Squarefree n) (h4 : n ≠ 4)
    (hsmallprime : n.minFac ≤ 13) : ∃ W, Candidate n W := by
  obtain ⟨p,m,B,hprime,hnpm,hm3,hpm,hB,hdiv,hcard,hsmall,hmin,hfresh⟩ := baseline_checked n hn hs h4
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hs squarefree_one
  have hleast := hmin n.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn.ne'⟩)
  have hp13 := hleast.trans hsmallprime
  have hp2 := hprime.two_le
  have h4p : 2*p ≤ 4*p := by omega
  have hbudget := decimal_budget p m B hp2 hm3 (hsmall.trans (Nat.pow_le_pow_left h4p _))
  have hh : m ≤ 3^m := by
    have := unchanged 3 m (by decide)
    omega
  by_cases h25 : p=5 ∧ m=5
  · have hn25 : n=25 := by rw [hnpm, h25.1, h25.2]
    rw [hn25]
    exact ⟨_,twentyfive⟩
  have hw : ∃ q : ℕ, q.Prime ∧ 3^m < q ∧
      10^(p*m-1) ≤ B*q^(p-1) ∧ B*q^(p-1)<10^(p*m) := by
    by_cases hPS : p=2 ∨ p=3
    · apply bertrand_prime_window (by omega) hB (by positivity) hPS
      rw [← pow_mul, Nat.mul_comm m]
      exact hbudget.le
    · have hNE : p ≠ 4 := by intro e; rw [e] at hprime; norm_num at hprime
      have hp5 : 5 ≤ p := by omega
      have ht := prime_interval_threshold p m B hp5 hpm (by omega) hsmall hbudget
      exact decimal_prime_from_ratio p m B hp5 hp13 (by omega) hB hbudget ht (prime_ratio tail)
  obtain ⟨q,hq,hbig,hl,hu⟩ := hw
  exact ⟨_, candidate_of_prime_power_window hprime.pos hnpm hdiv hcard hq
    (hfresh q hq (lt_of_le_of_lt hh hbig)) (hnpm.symm ▸ hl) (hnpm.symm ▸ hu)⟩


end EffectiveFamilies

#print axioms EffectiveFamilies.effective_families
