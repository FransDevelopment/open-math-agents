import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1.H1`

Elementary Chebyshev proof of the dyadic prime reciprocal sum bounds:
for every `δ ∈ (0, 1/4]`, there exists `H₀ ≥ 2` such that for all `H ≥ H₀`,
writing `P_H = {p prime : ⌈δ H / 2⌉ ≤ p ≤ ⌊δ H⌋}`,
`1 / (4 log H) ≤ ∑ p ∈ P_H, 1 / p ≤ 2 / log H`.

Method (completely elementary, no PNT):
1. Using the multinomial integer `T(m) = choose(6m, 3m) * choose(3m, m) ≤ 432 ^ m`, every prime
   `p ∈ (m, 6m]` divides `T(m)`, giving `primorial (6m) ≤ primorial m * 432 ^ m` and hence
   `θ(n) ≤ 1.22 * n + 10000` for all `n : ℕ`.
2. Factoring `centralBinom M` via Mathlib's `Bertrand` / `Choose.Factorization` lemmas yields
   `4 ^ M < M * (2M) ^ √(2M) * primorial (2M / 3) * ∏_{p ∈ (M, 2M]} p`, giving
   `θ(2M) - θ(M) ≥ 0.56 * M` for all `M ≥ 10 ^ 13`.
3. From `primorial (2M) ≤ primorial M * 4 ^ M`, `θ(2M) - θ(M) ≤ 1.39 * M`.
4. Setting `N = ⌊δ H⌋`, `M = N / 2`, we have `Q_M ⊆ P_H ⊆ Q_M ∪ {M, 2M + 1}` where
   `Q_M = {p prime : M < p ≤ 2M}`, converting the `θ(2M) - θ(M)` bounds directly into
   `1 / (4 log H) ≤ ∑_{p ∈ P_H} 1 / p ≤ 2 / log H`.
-/

namespace Erdos67H1Helper

open Finset

private def T (m : ℕ) : ℕ :=
  Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m

private lemma T_pos (m : ℕ) : 0 < T m :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma T_le_pow (m : ℕ) : T m ≤ 432 ^ m := by
  have h1 : Nat.choose (6 * m) (3 * m) ≤ 64 ^ m := by
    have hcb : Nat.choose (6 * m) (3 * m) = Nat.centralBinom (3 * m) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      congr 1; omega
    rw [hcb]
    calc Nat.centralBinom (3 * m) ≤ 4 ^ (3 * m) := Nat.centralBinom_le_four_pow (3 * m)
      _ = (4 ^ 3) ^ m := by rw [pow_mul]
      _ = 64 ^ m := by norm_num
  have h2 : Nat.choose (3 * m) m * 4 ^ m ≤ 27 ^ m := by
    have hadd := add_pow (1 : ℕ) 2 (3 * m)
    have hmem : m ∈ Finset.range (3 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle : (1 : ℕ) ^ m * 2 ^ (3 * m - m) * Nat.choose (3 * m) m ≤
        ∑ k ∈ Finset.range (3 * m + 1), (1 : ℕ) ^ k * 2 ^ (3 * m - k) * Nat.choose (3 * m) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    rw [← hadd] at hle
    have hpow1 : (1 + 2 : ℕ) ^ (3 * m) = 27 ^ m := by
      calc (1 + 2 : ℕ) ^ (3 * m) = 3 ^ (3 * m) := by norm_num
        _ = (3 ^ 3) ^ m := by rw [pow_mul]
        _ = 27 ^ m := by norm_num
    have hpow2 : (1 : ℕ) ^ m * 2 ^ (3 * m - m) = 4 ^ m := by
      have hsub : 3 * m - m = 2 * m := by omega
      rw [one_pow, one_mul, hsub, pow_mul]
      norm_num
    rw [hpow1, hpow2, mul_comm] at hle
    exact hle
  have hmul : T m * 4 ^ m ≤ 432 ^ m * 4 ^ m := by
    calc T m * 4 ^ m
        = Nat.choose (6 * m) (3 * m) * (Nat.choose (3 * m) m * 4 ^ m) := by
          unfold T; ring
      _ ≤ 64 ^ m * 27 ^ m := Nat.mul_le_mul h1 h2
      _ = (64 * 27) ^ m := (mul_pow 64 27 m).symm
      _ = (432 * 4) ^ m := by norm_num
      _ = 432 ^ m * 4 ^ m := mul_pow 432 4 m
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma factorial_mul_T (m : ℕ) :
    (3 * m).factorial * (2 * m).factorial * m.factorial * T m = (6 * m).factorial := by
  have h1 : Nat.choose (6 * m) (3 * m) * (3 * m).factorial * (3 * m).factorial =
      (6 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    have hsub : 6 * m - 3 * m = 3 * m := by omega
    rwa [hsub] at this
  have h2 : Nat.choose (3 * m) m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    have hsub : 3 * m - m = 2 * m := by omega
    rwa [hsub] at this
  calc (3 * m).factorial * (2 * m).factorial * m.factorial * T m
      = Nat.choose (6 * m) (3 * m) * (3 * m).factorial *
          (Nat.choose (3 * m) m * m.factorial * (2 * m).factorial) := by
        unfold T; ring
    _ = Nat.choose (6 * m) (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h2]
    _ = (6 * m).factorial := h1

private lemma add_div_three_le (a b c d : ℕ) :
    a / d + b / d + c / d ≤ (a + b + c) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    have h1 : a / d * d ≤ a := Nat.div_mul_le_self a d
    have h2 : b / d * d ≤ b := Nat.div_mul_le_self b d
    have h3 : c / d * d ≤ c := Nat.div_mul_le_self c d
    calc (a / d + b / d + c / d) * d
        = a / d * d + b / d * d + c / d * d := by ring
      _ ≤ a + b + c := by omega

private lemma prime_dvd_T {m p : ℕ} (hp : p.Prime) (hmp : m < p) (hle : p ≤ 6 * m) :
    p ∣ T m := by
  rw [hp.dvd_iff_one_le_factorization (T_pos m).ne']
  have hfac_eq := congr_arg (fun n => n.factorization p) (factorial_mul_T m)
  have hf1 : (3 * m).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hf2 : (2 * m).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hf3 : m.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hT : T m ≠ 0 := (T_pos m).ne'
  have hadd :
      (3 * m).factorial.factorization p + (2 * m).factorial.factorization p +
        m.factorial.factorization p + (T m).factorization p =
      (6 * m).factorial.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hT,
      Nat.factorization_mul (mul_ne_zero hf1 hf2) hf3,
      Nat.factorization_mul hf1 hf2] at hfac_eq
    simpa only [Finsupp.coe_add, Pi.add_apply] using hfac_eq
  set b := Nat.log p (6 * m) + 1
  have hb6 : Nat.log p (6 * m) < b := Nat.lt_succ_self _
  have hb3 : Nat.log p (3 * m) < b :=
    (Nat.log_mono_right (by omega)).trans_lt hb6
  have hb2 : Nat.log p (2 * m) < b :=
    (Nat.log_mono_right (by omega)).trans_lt hb6
  have hb1 : Nat.log p m < b :=
    (Nat.log_mono_right (by omega)).trans_lt hb6
  rw [Nat.factorization_factorial hp hb6, Nat.factorization_factorial hp hb3,
    Nat.factorization_factorial hp hb2, Nat.factorization_factorial hp hb1] at hadd
  have hlog_ge1 : 1 ≤ Nat.log p (6 * m) :=
    Nat.le_log_of_pow_le hp.one_lt (by simpa using hle)
  have h1_mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hterm_le : ∀ i ∈ Finset.Ico 1 b,
      (3 * m) / p ^ i + (2 * m) / p ^ i + m / p ^ i ≤ (6 * m) / p ^ i := by
    intro i _
    have h6 : 3 * m + 2 * m + m = 6 * m := by omega
    simpa only [h6] using add_div_three_le (3 * m) (2 * m) m (p ^ i)
  have hterm_lt : (3 * m) / p ^ 1 + (2 * m) / p ^ 1 + m / p ^ 1 < (6 * m) / p ^ 1 := by
    rw [pow_one]
    have hm0 : m / p = 0 := Nat.div_eq_of_lt hmp
    rw [hm0, add_zero]
    set a := (3 * m) / p
    set q := (2 * m) / p
    set c := (6 * m) / p
    have ha_le : a ≤ 2 := by
      have : a < 3 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
      omega
    have hq_le : q ≤ 1 := by
      have : q < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
      omega
    have hc_ge1 : 1 ≤ c := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
    have ha_mul : a * p ≤ 3 * m := Nat.div_mul_le_self (3 * m) p
    have hq_mul : q * p ≤ 2 * m := Nat.div_mul_le_self (2 * m) p
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with ha0 | ha1 | ha2
    · have hmod := Nat.div_add_mod (3 * m) p
      have hmlt := Nat.mod_lt (3 * m) hp.pos
      have h3lt : 3 * m < p := by
        change p * a + 3 * m % p = 3 * m at hmod
        rw [ha0, mul_zero, zero_add] at hmod
        omega
      have hq0 : q = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · rcases (show q = 0 ∨ q = 1 by omega) with hq0 | hq1
      · have hc2 : 2 ≤ c := (Nat.le_div_iff_mul_le hp.pos).2 (by nlinarith)
        omega
      · have hc3 : 3 ≤ c := (Nat.le_div_iff_mul_le hp.pos).2 (by nlinarith)
        omega
    · have hc4 : 4 ≤ c := (Nat.le_div_iff_mul_le hp.pos).2 (by nlinarith)
      omega
  have hsum_lt :
      ∑ i ∈ Finset.Ico 1 b, ((3 * m) / p ^ i + (2 * m) / p ^ i + m / p ^ i) <
      ∑ i ∈ Finset.Ico 1 b, (6 * m) / p ^ i :=
    Finset.sum_lt_sum hterm_le ⟨1, h1_mem, hterm_lt⟩
  have hcomb :
      ∑ i ∈ Finset.Ico 1 b, (3 * m) / p ^ i + ∑ i ∈ Finset.Ico 1 b, (2 * m) / p ^ i +
        ∑ i ∈ Finset.Ico 1 b, m / p ^ i =
      ∑ i ∈ Finset.Ico 1 b, ((3 * m) / p ^ i + (2 * m) / p ^ i + m / p ^ i) := by
    simp only [Finset.sum_add_distrib]
  omega

private lemma primorial_six_mul_le (m : ℕ) : primorial (6 * m) ≤ primorial m * 432 ^ m := by
  have h6 : 6 * m = m + 5 * m := by omega
  rw [h6, primorial_add m (5 * m)]
  have hdvd : (∏ p ∈ (Finset.Ico (m + 1) (m + 5 * m + 1)).filter Nat.Prime, p) ∣ T m := by
    refine Finset.prod_primes_dvd _ (fun _ hk => (Finset.mem_filter.mp hk).2.prime) ?_
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    exact prime_dvd_T hp.2 (by omega) (by omega)
  have hle_T : (∏ p ∈ (Finset.Ico (m + 1) (m + 5 * m + 1)).filter Nat.Prime, p) ≤ T m :=
    Nat.le_of_dvd (T_pos m) hdvd
  exact Nat.mul_le_mul_left _ (hle_T.trans (T_le_pow m))

private lemma theta_six_mul_le (m : ℕ) :
    Chebyshev.theta (6 * m : ℕ) ≤ Chebyshev.theta (m : ℕ) + (m : ℝ) * Real.log 432 := by
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast, Nat.floor_natCast]
  have hle : (primorial (6 * m) : ℝ) ≤ (primorial m : ℝ) * (432 : ℝ) ^ m := by
    exact_mod_cast primorial_six_mul_le m
  have hpos1 : (0 : ℝ) < (primorial (6 * m) : ℝ) := by exact_mod_cast primorial_pos (6 * m)
  have hpos2 : (0 : ℝ) < (primorial m : ℝ) := by exact_mod_cast primorial_pos m
  calc Real.log (primorial (6 * m) : ℝ)
      ≤ Real.log ((primorial m : ℝ) * (432 : ℝ) ^ m) := Real.log_le_log hpos1 hle
    _ = Real.log (primorial m : ℝ) + Real.log ((432 : ℝ) ^ m) :=
        Real.log_mul hpos2.ne' (by positivity)
    _ = Real.log (primorial m : ℝ) + (m : ℝ) * Real.log 432 := by rw [Real.log_pow]

private lemma log_432_lt : Real.log 432 < 6.0685 := by
  have h432 : (432 : ℝ) = 2 ^ 4 * 3 ^ 3 := by norm_num
  rw [h432, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  push_cast
  linarith

private lemma theta_le_improved (n : ℕ) :
    Chebyshev.theta (n : ℝ) ≤ (1.22 : ℝ) * (n : ℝ) + 10000 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 1200
    · have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
      have h2 := Real.log_two_lt_d9
      have hn_r : (n : ℝ) ≤ 1200 := by exact_mod_cast hn
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · push_neg at hn
      set m := (n + 5) / 6
      have hm_lt : m < n := by omega
      have hn_le : n ≤ 6 * m := by omega
      have hm_ub : 6 * m ≤ n + 5 := by omega
      have hm_ub_r : (6 : ℝ) * (m : ℝ) ≤ (n : ℝ) + 5 := by exact_mod_cast hm_ub
      have hn_r : (1200 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hmono : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta ((6 * m : ℕ) : ℝ) :=
        Chebyshev.theta_mono (by exact_mod_cast hn_le)
      have hstep := theta_six_mul_le m
      have hih := ih m hm_lt
      have h432 := log_432_lt
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith

private lemma centralBinom_le_bound {M : ℕ} (hM : 2 < M) :
    Nat.centralBinom M ≤
      (2 * M) ^ Nat.sqrt (2 * M) * primorial (2 * M / 3) *
        (∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p) := by
  have hM_pos : 0 < M := by omega
  have h2M_pos : 1 ≤ 2 * M := by omega
  set S := (Finset.range (2 * M + 1)).filter Nat.Prime
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom M).factorization p
  have hprod_S : Nat.centralBinom M = ∏ p ∈ S, f p := by
    rw [← M.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom M) h, pow_zero]
  rw [hprod_S, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ M)]
  have h_gt :
      ∏ p ∈ S.filter (fun p => ¬ p ≤ M), f p ≤
      ∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p := by
    have hset : S.filter (fun p => ¬ p ≤ M) = (Finset.Ioc M (2 * M)).filter Nat.Prime := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hset]
    refine Finset.prod_le_prod' fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    dsimp only [f]
    have hsq : 2 * M < p ^ 2 := by nlinarith
    have hle1 : (Nat.centralBinom M).factorization p ≤ 1 := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_one hsq
    exact (pow_right_mono₀ hp.2.one_lt.le hle1).trans (pow_one p).le
  have h_le :
      ∏ p ∈ S.filter (· ≤ M), f p ≤
      (2 * M) ^ Nat.sqrt (2 * M) * primorial (2 * M / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (· ≤ M)) (· ≤ 2 * M / 3)]
    have h_mid : ∏ p ∈ (S.filter (· ≤ M)).filter (fun p => ¬ p ≤ 2 * M / 3), f p = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      dsimp only [f]
      have h3p : 2 * M < 3 * p := by omega
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hM hp.1.2 h3p, pow_zero]
    rw [h_mid, mul_one]
    set S_small := (S.filter (· ≤ M)).filter (· ≤ 2 * M / 3)
    rw [← Finset.prod_filter_mul_prod_filter_not S_small (· ≤ Nat.sqrt (2 * M))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * M)).trans ?_
      · dsimp only [f]
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le (by omega)
      have hcard_Icc : (Finset.Icc 1 (Nat.sqrt (2 * M))).card = Nat.sqrt (2 * M) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ h2M_pos ((Finset.card_le_card fun x hx => ?_).trans hcard_Icc.le)
      simp only [S_small, S, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1.1.2.one_lt.le, hx.2⟩
    · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · simp only [S_small, S, Finset.mem_filter] at hp
        dsimp only [f]
        have hsq : 2 * M < p ^ 2 := by
          have hlt : Nat.sqrt (2 * M) < p := not_le.mp hp.2
          have := Nat.sqrt_lt'.mp hlt
          simpa [sq] using this
        have hle1 : (Nat.centralBinom M).factorization p ≤ 1 := by
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.factorization_choose_le_one hsq
        exact (pow_right_mono₀ hp.1.1.1.2.one_lt.le hle1).trans (pow_one p).le
      unfold primorial
      refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        simp only [S_small, S, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.1.1.1.2⟩
      · intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
  exact Nat.mul_le_mul h_le h_gt

private lemma primorial_two_mul_eq (M : ℕ) :
    primorial (2 * M) = primorial M * ∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p := by
  have h2 : 2 * M = M + M := by omega
  rw [h2, primorial_add M M]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
  omega

private lemma theta_two_mul_sub_theta_eq_log_prod (M : ℕ) :
    Chebyshev.theta (2 * M : ℕ) - Chebyshev.theta (M : ℕ) =
      Real.log ((∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p : ℕ) : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast, Nat.floor_natCast, primorial_two_mul_eq M]
  have hpos1 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have hpos2 : (0 : ℝ) < ((∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  push_cast
  rw [Real.log_mul hpos1.ne' hpos2.ne']
  ring

private lemma theta_two_mul_sub_theta_eq_sum (M : ℕ) :
    Chebyshev.theta (2 * M : ℕ) - Chebyshev.theta (M : ℕ) =
      ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [theta_two_mul_sub_theta_eq_log_prod M, Nat.cast_prod,
    Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne']

private lemma theta_two_mul_sub_theta_ge {M : ℕ} (hM : 10 ^ 13 ≤ M) :
    (0.56 : ℝ) * (M : ℝ) ≤ Chebyshev.theta (2 * M : ℕ) - Chebyshev.theta (M : ℕ) := by
  have hM4 : 4 ≤ M := by omega
  have hM2 : 2 < M := by omega
  set D := ∏ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have h4_le : 4 ^ M ≤ M * ((2 * M) ^ Nat.sqrt (2 * M) * primorial (2 * M / 3) * D) := by
    have h1 := Nat.four_pow_lt_mul_centralBinom M hM4
    have h2 := centralBinom_le_bound hM2
    exact le_of_lt (h1.trans_le (Nat.mul_le_mul_left M h2))
  have h4_r : (4 : ℝ) ^ M ≤
      (M : ℝ) * (((2 * M : ℕ) : ℝ) ^ Nat.sqrt (2 * M) * (primorial (2 * M / 3) : ℝ) * (D : ℝ)) := by
    exact_mod_cast h4_le
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2M_pos_r : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
  have hP_pos_r : (0 : ℝ) < (primorial (2 * M / 3) : ℝ) := by exact_mod_cast primorial_pos _
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ M) h4_r
  rw [Real.log_pow, Real.log_four_eq] at hlog
  rw [Real.log_mul hM_pos_r.ne' (by positivity),
    Real.log_mul (by positivity) hD_pos_r.ne',
    Real.log_mul (by positivity) hP_pos_r.ne',
    Real.log_pow] at hlog
  have hth_D : Real.log (D : ℝ) = Chebyshev.theta (2 * M : ℕ) - Chebyshev.theta (M : ℕ) :=
    (theta_two_mul_sub_theta_eq_log_prod M).symm
  have hth_P : Real.log (primorial (2 * M / 3) : ℝ) = Chebyshev.theta (2 * M / 3 : ℕ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hth_D, hth_P] at hlog
  have hth_ub : Chebyshev.theta (2 * M / 3 : ℕ) ≤ (1.22 : ℝ) * (2 * (M : ℝ) / 3) + 10000 := by
    have h1 := theta_le_improved (2 * M / 3)
    have h2 : ((2 * M / 3 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / 3 := by
      have : (2 * M / 3) * 3 ≤ 2 * M := Nat.div_mul_le_self (2 * M) 3
      have hcast : ((2 * M / 3 : ℕ) : ℝ) * 3 ≤ 2 * (M : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  -- Elementary bound on log M + √(2M) * log(2M) + 10000 using u = (2M)^(1/4) ≥ 2000
  set u := Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Real.sqrt ((2 * M : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = ((2 * M : ℕ) : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 2 := by rw [hu2]
      _ = ((2 * M : ℕ) : ℝ) := Real.sq_sqrt h2M_pos_r.le
  have h2M_ge : (2000 : ℝ) ^ 4 ≤ ((2 * M : ℕ) : ℝ) := by
    have : 16 * 10 ^ 12 ≤ 2 * M := by omega
    have hcast : ((16 * 10 ^ 12 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast this
    norm_num at hcast ⊢
    linarith
  have hu_ge : (2000 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 2 < 2000 ^ 2 := by nlinarith
    have h2 : u ^ 4 < 2000 ^ 4 := by nlinarith
    linarith
  have hu_pos : 0 < u := by linarith
  have hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu_pos
    push_cast
    linarith
  have hlogM_le : Real.log (M : ℝ) ≤ 4 * u := by
    have hMle2M : (M : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
    exact (Real.log_le_log hM_pos_r hMle2M).trans hlog2M_le
  have hsqrt_le : (Nat.sqrt (2 * M) : ℝ) ≤ u ^ 2 := by
    have hsq : (Nat.sqrt (2 * M) : ℝ) ^ 2 ≤ ((2 * M : ℕ) : ℝ) := by
      have := Nat.sqrt_le (2 * M)
      have hcast : (Nat.sqrt (2 * M) : ℝ) * (Nat.sqrt (2 * M) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hu2_nn : 0 ≤ u ^ 2 := by positivity
    nlinarith [hu4]
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have herr_le :
      Real.log (M : ℝ) + (Nat.sqrt (2 * M) : ℝ) * Real.log ((2 * M : ℕ) : ℝ) + 10000 ≤
      (0.012 : ℝ) * (M : ℝ) := by
    have hprod : (Nat.sqrt (2 * M) : ℝ) * Real.log ((2 * M : ℕ) : ℝ) ≤ u ^ 2 * (4 * u) :=
      mul_le_mul hsqrt_le hlog2M_le hlog2M_nn (by positivity)
    have h2M_eq : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    have hu3 : (0 : ℝ) ≤ u ^ 3 := by positivity
    have h1 : 4 * u ≤ u ^ 3 := by nlinarith
    have h2 : (10000 : ℝ) ≤ u ^ 3 := by nlinarith
    have h3 : 6 * u ^ 3 ≤ 0.006 * u ^ 4 := by nlinarith
    linarith [hu4, h2M_eq]
  have hlog2 := Real.log_two_gt_d9
  nlinarith

private lemma theta_two_mul_sub_theta_le (M : ℕ) :
    Chebyshev.theta (2 * M : ℕ) - Chebyshev.theta (M : ℕ) ≤ (1.39 : ℝ) * (M : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast, Nat.floor_natCast]
  have hprim : primorial (2 * M) ≤ primorial M * 4 ^ M := by
    have h2 : 2 * M = M + M := by omega
    rw [h2]
    calc primorial (M + M) ≤ primorial M * Nat.choose (M + M) M := primorial_add_le le_rfl
      _ = primorial M * Nat.centralBinom M := by
          rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      _ ≤ primorial M * 4 ^ M := Nat.mul_le_mul_left _ (Nat.centralBinom_le_four_pow M)
  have hprim_r : (primorial (2 * M) : ℝ) ≤ (primorial M : ℝ) * (4 : ℝ) ^ M := by
    exact_mod_cast hprim
  have hpos1 : (0 : ℝ) < (primorial (2 * M) : ℝ) := by exact_mod_cast primorial_pos _
  have hpos2 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos _
  have hlog := Real.log_le_log hpos1 hprim_r
  rw [Real.log_mul hpos2.ne' (by positivity), Real.log_pow, Real.log_four_eq] at hlog
  have h2 := Real.log_two_lt_d9
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

private lemma recip_sum_Ioc_ge {M : ℕ} (hM : 10 ^ 13 ≤ M) :
    (0.28 : ℝ) / Real.log ((2 * M : ℕ) : ℝ) ≤
      ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2M_gt1 : (1 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * M by omega)
  have hlog2M_pos : 0 < Real.log ((2 * M : ℕ) : ℝ) := Real.log_pos h2M_gt1
  have hsum_ub :
      ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((2 * M : ℕ) : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) *
        ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hp_le : (p : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hp.1.2
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log ((2 * M : ℕ) : ℝ) :=
      Real.log_le_log hp_pos hp_le
    have h1_le : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) / (p : ℝ) := (one_le_div hp_pos).2 hp_le
    calc Real.log (p : ℝ)
        ≤ Real.log ((2 * M : ℕ) : ℝ) := hlogp_le
      _ ≤ Real.log ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) / (p : ℝ)) :=
          le_mul_of_one_le_right hlog2M_pos.le h1_le
      _ = (((2 * M : ℕ) : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by ring
  rw [← theta_two_mul_sub_theta_eq_sum M] at hsum_ub
  have hlb := theta_two_mul_sub_theta_ge hM
  have hdenom_pos : 0 < ((2 * M : ℕ) : ℝ) * Real.log ((2 * M : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hlog2M_pos]
  have h2M_cast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  have hstep : (0.56 : ℝ) * (M : ℝ) ≤
      (2 * (M : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) *
        ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← h2M_cast]
    exact hlb.trans hsum_ub
  nlinarith

private lemma recip_sum_Ioc_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (1.39 : ℝ) / Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have hsum_lb :
      ((M : ℝ) * Real.log (M : ℝ)) *
        ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc M (2 * M)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hM_le_p : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1.le
    have hdiv_le : (M : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 hM_le_p
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hM_pos hM_le_p
    calc ((M : ℝ) * Real.log (M : ℝ)) * ((1 : ℝ) / (p : ℝ))
        = ((M : ℝ) / (p : ℝ)) * Real.log (M : ℝ) := by ring
      _ ≤ 1 * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hdiv_le hlogM_pos.le
      _ = Real.log (M : ℝ) := one_mul _
      _ ≤ Real.log (p : ℝ) := hlogM_le
  rw [← theta_two_mul_sub_theta_eq_sum M] at hsum_lb
  have hub := theta_two_mul_sub_theta_le M
  rw [le_div_iff₀ hlogM_pos]
  nlinarith

end Erdos67H1Helper

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro δ hδ_pos hδ_le
  set H₀ : ℕ := Nat.ceil ((3 * 10 ^ 13 : ℝ) / δ ^ 4)
  have hδ4_pos : 0 < δ ^ 4 := by positivity
  have hδ4_le : δ ^ 4 ≤ 1 / 256 := by
    have : δ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hδ_pos.le hδ_le 4
    linarith [show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num]
  have hH₀_ge2 : 2 ≤ H₀ := by
    have h2 : (2 : ℝ) ≤ (3 * 10 ^ 13 : ℝ) / δ ^ 4 := by
      rw [le_div_iff₀ hδ4_pos]
      nlinarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  refine ⟨H₀, hH₀_ge2, ?_⟩
  intro H hH
  have hH_ge : (3 * 10 ^ 13 : ℝ) / δ ^ 4 ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hH)
  have hH_ge2 : 2 ≤ H := le_trans hH₀_ge2 hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogH_pos : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  set N : ℕ := Nat.floor (δ * (H : ℝ))
  set M : ℕ := N / 2
  set P_H : Finset ℕ :=
    (Finset.Icc (Nat.ceil (δ * (H : ℝ) / 2)) (Nat.floor (δ * (H : ℝ)))).filter Nat.Prime
  set Q_M : Finset ℕ := (Finset.Ioc M (2 * M)).filter Nat.Prime
  have hδH_ge : (3 * 10 ^ 13 : ℝ) ≤ δ * (H : ℝ) := by
    have h1 : (3 * 10 ^ 13 : ℝ) ≤ δ ^ 4 * (H : ℝ) := (div_le_iff₀ hδ4_pos).1 hH_ge
    have hδ3_le : δ ^ 3 ≤ 1 := by
      have : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδ_pos.le hδ_le 3
      linarith [show (1 / 4 : ℝ) ^ 3 = 1 / 64 by norm_num]
    have h4 : δ ^ 4 * (H : ℝ) = δ ^ 3 * (δ * (H : ℝ)) := by ring
    nlinarith
  have hN_gt : δ * (H : ℝ) - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (δ * (H : ℝ))
    linarith
  have hN_le : (N : ℝ) ≤ δ * (H : ℝ) := Nat.floor_le (by positivity)
  have hM_ge_large : 10 ^ 13 ≤ M := by
    have hN_ge : 2 * 10 ^ 13 ≤ N := by
      have : ((2 * 10 ^ 13 : ℕ) : ℝ) < (N : ℝ) := by
        push_cast; linarith
      exact_mod_cast this.le
    omega
  have hM_ge2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ge_dH3 : δ * (H : ℝ) / 3 ≤ (M : ℝ) := by
    have hN_le_2M1 : N ≤ 2 * M + 1 := by omega
    have hcast : (N : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hN_le_2M1
    linarith
  -- Inclusion 1: Q_M ⊆ P_H
  have hQ_sub_P : Q_M ⊆ P_H := by
    intro p hp
    simp only [Q_M, P_H, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · have hceil : Nat.ceil (δ * (H : ℝ) / 2) ≤ M + 1 := by
        rw [Nat.ceil_le]
        have hN_le_2M1 : N ≤ 2 * M + 1 := by omega
        have hcast : (N : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hN_le_2M1
        push_cast
        linarith
      omega
    · omega
  -- Inclusion 2: P_H ⊆ Q_M ∪ {M, 2 * M + 1}
  have hP_sub_Q : P_H ⊆ Q_M ∪ ({M, 2 * M + 1} : Finset ℕ) := by
    intro p hp
    simp only [P_H, Q_M, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    have hM_le_p : M ≤ p := by
      have h2M_le_N : 2 * M ≤ N := by omega
      have h2M_r : (2 * M : ℝ) ≤ δ * (H : ℝ) := by
        have hcast : (2 * M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2M_le_N
        linarith
      have hM_r : (M : ℝ) ≤ (p : ℝ) := by
        have h1 : δ * (H : ℝ) / 2 ≤ (Nat.ceil (δ * (H : ℝ) / 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (δ * (H : ℝ) / 2) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        linarith
      exact_mod_cast hM_r
    have hp_le : p ≤ 2 * M + 1 := by omega
    by_cases hpM : p = M
    · exact Or.inr (Or.inl hpM)
    · by_cases hp2M1 : p = 2 * M + 1
      · exact Or.inr (Or.inr hp2M1)
      · exact Or.inl ⟨⟨by omega, by omega⟩, hp.2⟩
  constructor
  · -- Lower bound: 1 / (4 * log H) ≤ ∑ p ∈ P_H, 1 / p
    have hsum_ge : ∑ p ∈ Q_M, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_P fun p _ _ => by positivity
    have hQ_lb := Erdos67H1Helper.recip_sum_Ioc_ge hM_ge_large
    have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have h2M_le_H : ((2 * M : ℕ) : ℝ) ≤ (H : ℝ) := by
      have h2M_le_N : 2 * M ≤ N := by omega
      have hcast : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2M_le_N
      nlinarith
    have hlog2M_le_H : Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log h2M_pos h2M_le_H
    have hlog2M_pos : 0 < Real.log ((2 * M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 * M by omega))
    have hfrac : 1 / (4 * Real.log (H : ℝ)) ≤ (0.28 : ℝ) / Real.log ((2 * M : ℕ) : ℝ) := by
      calc 1 / (4 * Real.log (H : ℝ))
          = (0.25 : ℝ) / Real.log (H : ℝ) := by ring
        _ ≤ (0.28 : ℝ) / Real.log (H : ℝ) := by gcongr; norm_num
        _ ≤ (0.28 : ℝ) / Real.log ((2 * M : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hlog2M_pos hlog2M_le_H
    exact hfrac.trans (hQ_lb.trans hsum_ge)
  · -- Upper bound: ∑ p ∈ P_H, 1 / p ≤ 2 / log H
    have hdisj : Disjoint Q_M ({M, 2 * M + 1} : Finset ℕ) := by
      rw [Finset.disjoint_right]
      intro p hp hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Q_M, Finset.mem_filter, Finset.mem_Ioc] at hQ
      omega
    have hsum_le :
        ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Q_M, (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (M : ℝ) + (1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ) := by
      calc ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ Q_M ∪ ({M, 2 * M + 1} : Finset ℕ), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub_Q fun p _ _ => by positivity
        _ = ∑ p ∈ Q_M, (1 : ℝ) / (p : ℝ) + ∑ p ∈ ({M, 2 * M + 1} : Finset ℕ), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_union hdisj
        _ = ∑ p ∈ Q_M, (1 : ℝ) / (p : ℝ) +
              ((1 : ℝ) / (M : ℝ) + (1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_pair (by omega)]
        _ = ∑ p ∈ Q_M, (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (M : ℝ) + (1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ) := by
            ring
    have hQ_ub := Erdos67H1Helper.recip_sum_Ioc_le hM_ge2
    have hbdry : (1 : ℝ) / (M : ℝ) + (1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ) ≤ 2 / (M : ℝ) := by
      have hle : (1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (M : ℝ) :=
        one_div_le_one_div_of_le hM_pos (by exact_mod_cast (show M ≤ 2 * M + 1 by omega))
      linarith
    -- Show log M ≥ 0.75 * log H via M^4 ≥ H^3
    have hlogM_ge : (0.75 : ℝ) * Real.log (H : ℝ) ≤ Real.log (M : ℝ) := by
      have hM4_ge_H3 : (H : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
        have h1 : (δ * (H : ℝ) / 3) ^ 4 ≤ (M : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hM_ge_dH3 4
        have h2 : (1 : ℝ) ≤ (δ ^ 4 / 81) * (H : ℝ) := by
          have : (3 * 10 ^ 13 : ℝ) ≤ δ ^ 4 * (H : ℝ) := (div_le_iff₀ hδ4_pos).1 hH_ge
          linarith
        have h3 : (δ * (H : ℝ) / 3) ^ 4 = ((δ ^ 4 / 81) * (H : ℝ)) * (H : ℝ) ^ 3 := by ring
        nlinarith [show (0 : ℝ) ≤ (H : ℝ) ^ 3 by positivity]
      have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (H : ℝ) ^ 3) hM4_ge_H3
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      push_cast at hlog_pow
      linarith
    have hlogM_pos : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    -- Show 2 / M ≤ 0.1 / log H via 20 * log H ≤ 40 * √H ≤ δ * H / 3 ≤ M
    have hbdry_log : 2 / (M : ℝ) ≤ (0.1 : ℝ) / Real.log (H : ℝ) := by
      set s := Real.sqrt (H : ℝ)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hH_pos
      have hs2 : s ^ 2 = (H : ℝ) := Real.sq_sqrt hH_pos.le
      have hlogH_le : Real.log (H : ℝ) ≤ 2 * s := by
        rw [← hs2, Real.log_pow]
        have := Real.log_le_sub_one_of_pos hs_pos
        push_cast
        linarith
      have hδs_ge : (120 : ℝ) ≤ δ * s := by
        have h1 : (3 * 10 ^ 13 : ℝ) ≤ δ ^ 4 * (H : ℝ) := (div_le_iff₀ hδ4_pos).1 hH_ge
        have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
        have h2 : (14400 : ℝ) ≤ (δ * s) ^ 2 := by
          have hsq : (δ * s) ^ 2 = δ ^ 2 * (H : ℝ) := by rw [mul_pow, hs2]
          nlinarith
        nlinarith [mul_pos hδ_pos hs_pos]
      have h20log_le_M : 20 * Real.log (H : ℝ) ≤ (M : ℝ) := by
        have h40s : 40 * s ≤ δ * (H : ℝ) / 3 := by
          have : 120 * s ≤ δ * s ^ 2 := by nlinarith
          linarith [hs2]
        linarith
      rw [div_le_div_iff₀ hM_pos hlogH_pos]
      linarith
    have hmain_term : (1.39 : ℝ) / Real.log (M : ℝ) ≤ (1.39 : ℝ) / ((0.75 : ℝ) * Real.log (H : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogM_ge
    have hcomb :
        (1.39 : ℝ) / ((0.75 : ℝ) * Real.log (H : ℝ)) + (0.1 : ℝ) / Real.log (H : ℝ) ≤
        2 / Real.log (H : ℝ) := by
      have hrew :
          (1.39 : ℝ) / ((0.75 : ℝ) * Real.log (H : ℝ)) + (0.1 : ℝ) / Real.log (H : ℝ) =
          ((1.39 : ℝ) / 0.75 + 0.1) / Real.log (H : ℝ) := by
        field_simp [hlogH_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right (by norm_num) hlogH_pos.le
    linarith
