import OMAStatements.S_oeis_a182749
import Mathlib.Tactic

-- Credit: @FransDevelopment
namespace OMA.R_oeis_a182749_R1

open OMA.S_oeis_a182749

/-- The remaining odd nonsquarefree indices. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree n → Odd n →
  ∃ m, Candidate n m

/-- Even indices outside both established infinite families and the exception. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree n → ¬ Odd n → n ≠ 4 →
  (¬ ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k) →
  (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = 4 * p) → ∃ m, Candidate n m

theorem exponent_bound (j : ℕ) : j + 3 ≤ 2 ^ (j + 2) - 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
    omega

/-- Every power of two from eight onward has a multiple of the required width
and divisor count. Bertrand's postulate supplies its single odd prime factor. -/
theorem candidate_two_pow (k : ℕ) (hk : 3 ≤ k) : ∃ m, Candidate (2 ^ k) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let a : ℕ := 2 ^ (j + 2) - 1
  have hka : 3 + j ≤ a := by simpa [a, Nat.add_comm] using exponent_bound j
  have hpos : 0 < (2 : ℕ) ^ (j + 2) := by positivity
  have hn : (2 : ℕ) ^ (3 + j) = 2 * a + 2 := by
    rw [show 3 + j = (j + 2) + 1 by omega, pow_succ]
    dsimp [a]
    omega
  let q : ℕ := 50 ^ a * 10
  have h50 : 0 < (50 : ℕ) ^ a := by positivity
  have hq : 2 < q := by dsimp [q]; omega
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hc : Nat.Coprime (2 ^ a) p := by
    simpa only [pow_one] using Nat.coprime_pow_primes a 1 Nat.prime_two hp (by omega)
  have hwidth : (2 : ℕ) ^ a * q = 10 ^ (2 * a + 1) := by
    dsimp [q]
    rw [← mul_assoc, ← mul_pow, pow_succ, pow_mul]
    norm_num
  have hcard : p.divisors.card = 2 := by
    simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  refine ⟨2 ^ a * p, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hka) p
  · rw [hn, show 2 * a + 2 - 1 = 2 * a + 1 by omega, ← hwidth]
    exact Nat.mul_le_mul_left _ hl.le
  · rw [hn, show 2 * a + 2 = (2 * a + 1) + 1 by omega, pow_succ, ← hwidth]
    have h := Nat.mul_le_mul_left (2 ^ a) hu
    have hposq : 0 < 2 ^ a * q := by positivity
    nlinarith only [h, hposq]
  · rw [hc.card_divisors_mul, hcard, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, hn]
    omega

/-- Multiplying a baseline by one new prime power multiplies its divisor count
by the chosen factor and preserves divisibility by the index. -/
theorem candidate_of_prime_power_window {n b p m q : ℕ} (hp : 0 < p)
    (hn : n = p * m) (hd : n ∣ b) (hc : b.divisors.card = m)
    (hq : q.Prime) (hcop : Nat.Coprime b q)
    (hl : 10 ^ (n - 1) ≤ b * q ^ (p - 1)) (hu : b * q ^ (p - 1) < 10 ^ n) :
    Candidate n (b * q ^ (p - 1)) := by
  refine ⟨dvd_mul_of_dvd_left hd _, hl, hu, ?_⟩
  have hmul : Nat.Coprime b (q ^ (p - 1)) := hcop.pow_right _
  rw [hmul.card_divisors_mul, hc, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hq, hn]
  rw [show p - 1 + 1 = p by omega, Nat.mul_comm]

/-- A sufficiently small multiple with half the required divisor count can
be enlarged to the required decimal width by one new prime. -/
theorem candidate_of_half_count {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hd : n ∣ b)
    (hc : b.divisors.card * 2 = n) (hsize : b * b ≤ 10 ^ (n - 1)) :
    ∃ m, Candidate n m := by
  let L : ℕ := 10 ^ (n - 1)
  have hq : b ≤ L / b := (Nat.le_div_iff_mul_le hb).mpr hsize
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (L / b) (by omega)
  have hcop := (Nat.coprime_of_lt_prime hb.ne' (lt_of_le_of_lt hq hl) hp).symm
  have hcard : p.divisors.card = 2 := by
    simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  refine ⟨b * p, dvd_mul_of_dvd_left hd _, ?_, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp hl).le
  · rw [show n = (n - 1) + 1 from by omega, pow_succ]
    change b * p < L * 10
    have ha := Nat.mul_le_mul_right b hu
    have hdq := Nat.div_mul_le_self L b
    have hL : 0 < L := by dsimp [L]; positivity
    nlinarith only [ha, hdq, hL]
  · rw [hcop.card_divisors_mul, hcard, hc]

/-- A second infinite family, with an odd prime factor in the index. -/
theorem candidate_four_mul_prime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∃ m, Candidate (4 * p) m := by
  let b : ℕ := 2 ^ (p - 1) * p
  have hp0 := hp.pos
  have hb : 0 < b := by dsimp [b]; positivity
  apply candidate_of_half_count (by positivity) hb
  · exact Nat.mul_dvd_mul (show 4 ∣ 2 ^ (p - 1) from pow_dvd_pow 2 (by omega : 2 ≤ p - 1)) (dvd_refl p)
  · have hcop : Nat.Coprime (2 ^ (p - 1)) p := by
      simpa only [pow_one] using Nat.coprime_pow_primes (p - 1) 1 Nat.prime_two hp (by omega)
    have hcard : p.divisors.card = 2 := by
      simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
        (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
    dsimp [b]
    rw [hcop.card_divisors_mul, hcard, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
    omega
  · have hbase : b ≤ 4 ^ p := calc
      b ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.lt_two_pow_self (n := p)).le
      _ = 4 ^ p := by rw [← mul_pow]; norm_num
    calc
      b * b ≤ 4 ^ p * 4 ^ p := Nat.mul_le_mul hbase hbase
      _ = 16 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ 100 ^ p := Nat.pow_le_pow_left (by decide) _
      _ = 10 ^ (2 * p) := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ (4 * p - 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A uniform bound for the cost of increasing the least prime factor. -/
theorem sixteen_mul_pow_three_le (p : ℕ) (hp : 2 ≤ p) :
    16 * p * 3 ^ (p - 1) ≤ 10 ^ p := by
  have aux (k : ℕ) : 16 * (k + 2) * 3 ^ (k + 1) ≤ 10 ^ (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      calc
        16 * (k + 1 + 2) * 3 ^ (k + 1 + 1)
            = (16 * (k + 1 + 2) * 3) * 3 ^ (k + 1) := by rw [pow_succ 3 (k+1)]; ring
        _ ≤ (10 * (16 * (k + 2))) * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * (16 * (k + 2) * 3 ^ (k + 1)) := by ring
        _ ≤ 10 * 10 ^ (k + 2) := Nat.mul_le_mul_left _ ih
        _ = 10 ^ (k + 1 + 2) := by rw [show k+1+2 = (k+2)+1 by omega, pow_succ 10 (k+2)]; ring
  simpa only [show p-2+2 = p by omega, show p-2+1 = p-1 by omega] using aux (p-2)

/-- If the initial multiple is small enough, the lower decimal threshold
allows a fresh prime of size larger than three to the m-th power. -/
theorem decimal_budget (p m B : ℕ) (hp : 2 ≤ p) (hm : 3 ≤ m) (hB : B ≤ (4*p)^m) :
    B * 3 ^ ((p-1)*m) < 10 ^ (p*m-1) := by
  have hscaled : 4^m * (B * 3^((p-1)*m)) ≤ 10^(p*m) := calc
    4^m * (B * 3^((p-1)*m)) ≤ 4^m * ((4*p)^m * (3^(p-1))^m) := by rw [pow_mul]; gcongr
    _ = (16*p*3^(p-1))^m := by
      simp only [show 16*p*3^(p-1) = 4*((4*p)*3^(p-1)) by ring, mul_pow]
    _ ≤ (10^p)^m := Nat.pow_le_pow_left (sixteen_mul_pow_three_le p hp) _
    _ = 10^(p*m) := (pow_mul _ _ _).symm
  have h4 : 10 < 4^m := lt_of_lt_of_le (by decide : 10 < 4^3)
    (Nat.pow_le_pow_right (by decide) hm)
  have hpm : 0 < p*m := Nat.mul_pos (by omega) (by omega)
  have hten : 10^(p*m) = 10 * 10^(p*m-1) := by
    conv_lhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  by_contra! h
  have hle := Nat.mul_le_mul_left (4^m) h
  have hlt := Nat.mul_lt_mul_of_pos_right h4 (show 0 < 10^(p*m-1) by positivity)
  omega

/-- The linear terms and constant term of a product fit inside the product. -/
theorem one_add_sum_le_product (w : List ℕ) :
    1 + w.sum ≤ (w.map (fun a => a+1)).prod := by
  induction w with
  | nil => decide
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 + (a + t.sum) ≤ (a+1) * (1+t.sum) := by nlinarith [Nat.zero_le (a*t.sum)]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- A tail entry (r,e) represents r^e in B and contributes e+1 to the
divisor count. The anchor's assigned factor bounds every tail base. -/
theorem tail_powers_le (a : ℕ) (t : List (ℕ × ℕ)) (hb : ∀ z ∈ t, z.1 ≤ a) :
    (t.map (fun z => z.1^z.2)).prod ≤ 2^(a*(t.map Prod.snd).sum) := by
  induction t with
  | nil => simp
  | cons z t ih =>
    have hz : z.1 ≤ 2^a := (hb z (by simp)).trans (Nat.lt_two_pow_self (n := a)).le
    have ht := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      z.1^z.2 * (t.map (fun w => w.1^w.2)).prod
          ≤ (2^a)^z.2 * 2^(a*(t.map Prod.snd).sum) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hz _) ht
      _ = 2^(a*(z.2+(t.map Prod.snd).sum)) := by
        rw [← pow_mul, ← pow_add, Nat.mul_add]

/-- With the largest prime assigned to the anchor, every tail base is at
most a. For m = a times the product of the remaining divisor-count factors,
this bounds the whole base by (2p)^m. -/
theorem assigned_base_bound (p a : ℕ) (t : List (ℕ × ℕ)) (hp : 0 < p)
    (hb : ∀ z ∈ t, z.1 ≤ a) :
    p^(a-1) * (t.map (fun z => z.1^z.2)).prod ≤
      (2*p)^(a*(t.map (fun z => z.2+1)).prod) := by
  let T := (t.map (fun z => z.2+1)).prod
  let S := (t.map Prod.snd).sum
  have hs : 1 + S ≤ T := by
    simpa only [S,T,List.map_map,Function.comp_def] using one_add_sum_le_product (t.map Prod.snd)
  have hstem : a ≤ a*T := calc
    a = a*1 := by simp
    _ ≤ a*T := Nat.mul_le_mul_left a (by omega)
  change p^(a-1) * _ ≤ (2*p)^(a*T)
  calc
    _ ≤ p^(a*T) * 2^(a*S) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega)) (tail_powers_le a t hb)
    _ ≤ p^(a*T) * 2^(a*T) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left a (by omega)))
    _ = _ := by rw [mul_pow]; exact Nat.mul_comm _ _

/-- Finite-prime-support version of the base bound. This consumes exactly
the assigned divisor factors d(r) on the support of n. -/
theorem assigned_base_bound_finset (s : Finset ℕ) (p : ℕ) (d : ℕ → ℕ)
    (hp0 : 0 < p) (hp : p ∈ s) (hd : ∀ r ∈ s, 0 < d r) (hr : ∀ r ∈ s, r ≤ d p) :
    (∏ r ∈ s, r^(d r-1)) ≤ (2*p)^(∏ r ∈ s, d r) := by
  let t := (s.erase p).toList.map (fun r => (r,d r-1))
  have ht : ∀ z ∈ t, z.1 ≤ d p := by
    intro z hz
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hz
    exact hr r (Finset.mem_of_mem_erase (Finset.mem_toList.mp hmem))
  have hb := assigned_base_bound p (d p) t hp0 ht
  simp only [t, List.map_map, Function.comp_def, Finset.prod_map_toList] at hb
  have he : (∏ r ∈ s.erase p, (d r-1+1)) = ∏ r ∈ s.erase p, d r := by
    apply Finset.prod_congr rfl
    intro r h
    have := hd r (Finset.mem_of_mem_erase h)
    omega
  rw [he] at hb
  simpa only [Finset.mul_prod_erase s (fun r => r^(d r-1)) hp, Finset.mul_prod_erase s d hp] using hb

/-- For an even index the base bound alone is enough to invoke Bertrand:
any small multiple with half the target divisor count yields a candidate. -/
theorem even_candidate_of_small_base (m B : ℕ) (hm : 2 ≤ m) (hB : 0 < B)
    (hd : 2*m ∣ B) (hc : B.divisors.card = m) (hs : B ≤ 4^m) :
    ∃ N, Candidate (2*m) N := by
  apply candidate_of_half_count (by omega) hB hd (by omega)
  have hten : 10 ≤ 4^m := (by decide : 10 ≤ 4^2).trans (Nat.pow_le_pow_right (by decide) hm)
  have hscaled : 10 * (B*B) ≤ 10^(2*m) := calc
    10 * (B*B) ≤ 4^m * (4^m * 4^m) := Nat.mul_le_mul hten (Nat.mul_le_mul hs hs)
    _ = 64^m := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ 100^m := Nat.pow_le_pow_left (by decide) _
    _ = 10^(2*m) := by rw [pow_mul]; norm_num
  have hsplit : 10^(2*m) = 10 * 10^(2*m-1) := by
    conv_lhs => rw [show 2*m = (2*m-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  omega

/-- Bertrand supplies the new prime when its exponent is one or two. R bounds
the old prime factors. The size assumption guarantees a fresh prime above R. -/
theorem bertrand_prime_window {n b p R : ℕ} (hn : 0 < n) (hb : 0 < b) (hR : 0 < R)
    (hp : p = 2 ∨ p = 3) (hsize : b * R ^ (p - 1) ≤ 10 ^ (n - 1)) :
    ∃ q : ℕ, q.Prime ∧ R < q ∧ 10 ^ (n - 1) ≤ b * q ^ (p - 1) ∧
      b * q ^ (p - 1) < 10 ^ n := by
  let L : ℕ := 10 ^ (n - 1)
  have hRpow : R ^ (p - 1) ≤ L / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hsize)
  have hcut : ∃ s : ℕ, R ≤ s ∧ s ^ (p - 1) ≤ L / b ∧
      ∀ q : ℕ, s < q → L / b < q ^ (p - 1) := by
    rcases hp with rfl | rfl
    · exact ⟨L / b, by simpa using hRpow, by simp, by simp⟩
    · refine ⟨(L / b).sqrt, Nat.le_sqrt'.mpr hRpow, Nat.sqrt_le' _, ?_⟩
      intro q hq
      exact Nat.sqrt_lt'.mp hq
  obtain ⟨s, hrs, hs, hs'⟩ := hcut
  obtain ⟨q, hq, hsql, hsqu⟩ := Nat.exists_prime_lt_and_le_two_mul s (by omega)
  refine ⟨q, hq, lt_of_le_of_lt hrs hsql, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp (hs' q hsql)).le
  · have h4 : 2 ^ (p - 1) ≤ 4 := by rcases hp with rfl | rfl <;> decide
    have hbase : s ^ (p - 1) * b ≤ L := (Nat.le_div_iff_mul_le hb).mp hs
    have hL : 0 < L := by dsimp [L]; positivity
    calc
      b * q ^ (p - 1) ≤ b * ((2 * s) ^ (p - 1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsqu _)
      _ = 2 ^ (p - 1) * (s ^ (p - 1) * b) := by rw [mul_pow]; ring
      _ ≤ 4 * L := Nat.mul_le_mul h4 hbase
      _ < 10 * L := by omega
      _ = 10 ^ n := by
        change 10 * 10 ^ (n - 1) = 10 ^ n
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        exact Nat.mul_comm _ _

/-- Every four-digit multiple of four has at least five divisors. -/
theorem no_candidate_four : ¬ ∃ m : ℕ, Candidate 4 m := by
  rintro ⟨m, hdiv, hlo, _, hcard⟩
  rcases hdiv with ⟨k, rfl⟩
  norm_num at hlo
  have hk : 250 ≤ k := by omega
  let s : Finset ℕ := {1, 2, 4, 2*k, 4*k}
  have hsub : s ⊆ (4*k).divisors := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨2*k, by omega⟩
    · exact ⟨k, rfl⟩
    · exact ⟨2, by omega⟩
    · exact dvd_refl _
  have hsize : s.card = 5 := by
    simp [s, Finset.card_insert_of_notMem, show 1 ≠ 2*k by omega,
      show 1 ≠ 4*k by omega, show 2 ≠ 2*k by omega, show 2 ≠ 4*k by omega,
      show 4 ≠ 2*k by omega, show 4 ≠ 4*k by omega, show 2*k ≠ 4*k by omega]
  have hle := Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182749.main := by
  intro hodd heven n hn hns
  constructor
  · rintro hx rfl
    exact no_candidate_four hx
  · intro h4
    by_cases ho : Odd n
    · exact hodd n hn hns ho
    by_cases h2 : ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k
    · obtain ⟨k, hk, rfl⟩ := h2
      exact candidate_two_pow k hk
    by_cases h4p : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = 4 * p
    · obtain ⟨p, hp, h3, rfl⟩ := h4p
      exact candidate_four_mul_prime p hp h3
    exact heven n hn hns ho h4 h2 h4p

end OMA.R_oeis_a182749_R1
