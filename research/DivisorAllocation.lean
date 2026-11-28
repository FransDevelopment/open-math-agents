import Mathlib

/-! Local factor-budget changes in the general A182749 construction.
Unchanged prime bases retain their full original prime powers as budgets.
The parameters a,b,c below are excess multiplicities above the minimum in
each case, so all exponent identities use ordinary natural addition. -/
namespace DivisorAllocation
noncomputable section

theorem scaled (k t c s : ℕ) (ht : 2 ≤ t) (hc : 0 < c) (hs : s ≤ c) :
    k+s ≤ c*t^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hp : 0 < c*t^k := Nat.mul_pos hc (pow_pos (by omega) _)
    have hh := Nat.mul_le_mul_left (c*t^k) ht
    omega

theorem unchanged (t e : ℕ) (ht : 2 ≤ t) : e+1 ≤ t^e := by
  simpa using scaled e t 1 1 ht (by decide) (by decide)

theorem single_odd (p a : ℕ) (hp : 3 ≤ p) :
    a+3 ≤ p^(a+1) ∧ p*p^(a+1) = p^(a+2) := by
  constructor
  · simpa [pow_succ, Nat.mul_comm] using scaled a p p 3 (by omega) (by omega) hp
  · ring

theorem single_binary (a : ℕ) :
    a+4 ≤ 2^(a+2) ∧ 2*2^(a+2) = (2:ℕ)^(a+3) := by
  constructor
  · simpa [pow_add, Nat.mul_comm] using scaled a 2 4 4 (by decide) (by decide) (by decide)
  · ring

/-- A repeated smallest base p: n contains p^(a+2), P^(c+1). -/
theorem repeated_min (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := p*P^c
    a+3 ≤ dp ∧ c+2 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 3 hp (by omega) hP, scaled c P p 2 (by omega) (by omega) hp, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- A repeated largest base P: n contains p^(a+1), P^(c+2). -/
theorem repeated_max (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := P^(c+1)
    a+2 ≤ dp ∧ c+3 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+1)*P^(c+2) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd P c hP).1, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- An interior repeated base r: n contains p^(a+1), r^(b+2), P^(c+1). -/
theorem repeated_interior (p r P a b c : ℕ) (hp : 2 ≤ p) (hr : 3 ≤ r) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dr := r^(b+1)
    let dP := r*P^c
    a+2 ≤ dp ∧ b+3 ≤ dr ∧ c+2 ≤ dP ∧ P ∣ dp ∧
      p*dp*dr*dP = p^(a+1)*r^(b+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd r b hr).1,
    scaled c P r 2 (by omega) (by omega) (by omega), ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

def base (n : ℕ) (d : ℕ → ℕ) := ∏ t ∈ n.primeFactors, t^(d t-1)

private theorem product_dvd {s : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ t ∈ s, f t ∣ g t) :
    (∏ t ∈ s, f t) ∣ ∏ t ∈ s, g t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_dvd_mul (h a (Finset.mem_insert_self ..))
      (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

theorem divides_base (n : ℕ) (hn : 0 < n) (d : ℕ → ℕ)
    (hd : ∀ t ∈ n.primeFactors, n.factorization t + 1 ≤ d t) : n ∣ base n d := by
  calc
    n = ∏ t ∈ n.primeFactors, t^(n.factorization t) := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ∣ _ := product_dvd (fun t ht => pow_dvd_pow _ (by have := hd t ht; omega))

theorem card_base (n : ℕ) (d : ℕ → ℕ) (hd : ∀ t ∈ n.primeFactors, 1 ≤ d t) :
    (base n d).divisors.card = ∏ t ∈ n.primeFactors, d t := by
  rw [base, ← ArithmeticFunction.sigma_zero_apply]
  rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
  · apply Finset.prod_congr rfl
    intro t ht
    rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors ht)]
    have := hd t ht
    omega
  · intro a ha b hb hab
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).2 hab).pow_left _).pow_right _

theorem fresh_coprime (n q : ℕ) (d : ℕ → ℕ) (hq : q.Prime)
    (hbig : ∀ t ∈ n.primeFactors, t < q) : (base n d).Coprime q := by
  apply Nat.Coprime.prod_left
  intro t ht
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht) hq).2 (hbig t ht).ne).pow_left _

private theorem two_prime_fourth_powers (a b : ℕ) (ha : a.Prime) (hb : b.Prime)
    (hne : a ≠ b) : (a^4*b^4).divisors.card = 25 := by
  have hcop : (a^4).Coprime (b^4) := Nat.coprime_pow_primes _ _ ha hb hne
  rw [hcop.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow ha,
    ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hb]

private theorem prime200003 : Nat.Prime 200003 := by norm_num

theorem twentyfive :
    let W : ℕ := 625*200003^4
    25 ∣ W ∧ 10^24 ≤ W ∧ W < 10^25 ∧ W.divisors.card = 25 := by
  refine ⟨dvd_mul_of_dvd_left (by decide : 25 ∣ 625) _, by decide, by decide, ?_⟩
  exact two_prime_fourth_powers 5 200003 (by decide) prime200003 (by decide)


/-- Below the uniform 3^m threshold, a finite calculation handles every
possible pair except (5,5), whose 25-digit witness is verified separately. -/
theorem prime_interval_threshold (p m B : ℕ) (hp : 5 ≤ p) (hm : p ≤ m)
    (hne : p ≠ 5 ∨ m ≠ 5) (hB : B ≤ (2*p)^m)
    (hbudget : B*3^((p-1)*m) < 10^(p*m-1)) :
    B*396739^(p-1) ≤ 10^(p*m-1) := by
  by_cases hlarge : 12 ≤ m
  · have hpow : 396739 ≤ 3^m :=
      (by decide : 396739 ≤ 3^12).trans (Nat.pow_le_pow_right (by decide) hlarge)
    calc
      _ ≤ B*(3^m)^(p-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
      _ = B*3^((p-1)*m) := by rw [← pow_mul, Nat.mul_comm m]
      _ ≤ _ := hbudget.le
  · have table : ∀ u v : Fin 12, 5 ≤ u.val → u.val ≤ v.val →
        (u.val ≠ 5 ∨ v.val ≠ 5) →
        (2*u.val)^v.val*396739^(u.val-1) ≤ 10^(u.val*v.val-1) := by decide
    exact (Nat.mul_le_mul_right _ hB).trans
      (table ⟨p, by omega⟩ ⟨m, by omega⟩ hp hm hne)


end
end DivisorAllocation
