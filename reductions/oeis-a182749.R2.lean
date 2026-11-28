import OMAStatements.S_oeis_a182749
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @FransDevelopment
namespace OMA.R_oeis_a182749_R2
open OMA.S_oeis_a182749
noncomputable section

/-- Lower Chebyshev estimate, only on the explicit tail used here. -/
def H1 : Prop := ∀ x : ℝ, 100000000 < x → x - x/(2*Real.log x) ≤ Chebyshev.theta x

/-- Upper Chebyshev estimate on the same tail. -/
def H2 : Prop := ∀ x : ℝ, 100000000 < x → Chebyshev.theta x ≤ x + x/(2*Real.log x)

/- The arithmetic allocation lemmas below reuse the independently checked R1 construction;
the project requires root reductions to import only their statement and Mathlib. -/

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

theorem fresh_coprime (n q : ℕ) (d : ℕ → ℕ) (hq : q.Prime)
    (hbig : ∀ t ∈ n.primeFactors, t < q) : (∏ t ∈ n.primeFactors, t^(d t-1)).Coprime q := by
  apply Nat.Coprime.prod_left
  intro t ht
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht) hq).2 (hbig t ht).ne).pow_left _

private theorem extend_budgets (s k : Finset ℕ) (e f : ℕ → ℕ) (p P : ℕ)
    (hk : k ⊆ s) (hp : p ∈ k) (ht : ∀ t ∈ s, 2 ≤ t)
    (hl : ∀ t ∈ k, e t + 1 ≤ f t) (ha : P ∣ f p)
    (hm : p * (∏ t ∈ k, f t) = ∏ t ∈ k, t ^ e t) :
    ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, e t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ e t := by
  classical
  let d (t : ℕ) := if t ∈ k then f t else t ^ e t
  refine ⟨d, by simpa [d, hp] using ha, ?_, ?_⟩
  · intro t h
    by_cases hh : t ∈ k
    · simpa [d, hh] using hl t hh
    · simpa [d, hh] using unchanged t (e t) (ht t h)
  · have htail : (∏ t ∈ s \ k, d t) = ∏ t ∈ s \ k, t ^ e t :=
      Finset.prod_congr rfl fun t h => by simp [d, (Finset.mem_sdiff.mp h).2]
    have hhead : (∏ t ∈ k, d t) = ∏ t ∈ k, f t :=
      Finset.prod_congr rfl fun t h => by simp [d, h]
    rw [← Finset.prod_sdiff (f := d) hk, ← Finset.prod_sdiff (f := fun t => t ^ e t) hk,
      htail, hhead, mul_left_comm, hm]

/-- An explicit allocation for every positive nonsquarefree index other than four. -/
theorem factorization_allocation (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) (h4 : n ≠ 4) :
    ∃ (p P : ℕ) (d : ℕ → ℕ), p ∈ n.primeFactors ∧ P ∈ n.primeFactors ∧
      (∀ t ∈ n.primeFactors, p ≤ t ∧ t ≤ P) ∧ P ∣ d p ∧
      (∀ t ∈ n.primeFactors, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ n.primeFactors, d t) = n := by
  classical
  rw [Nat.squarefree_iff_factorization_le_one hn] at hs
  push Not at hs
  obtain ⟨r, hr⟩ := hs
  have hrmem : r ∈ n.primeFactors := by
    change r ∈ n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  let s := n.primeFactors
  have hne : s.Nonempty := ⟨r, hrmem⟩
  let p := s.min' hne
  let P := s.max' hne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hP : P ∈ s := Finset.max'_mem _ _
  have hb (t : ℕ) (h : t ∈ s) : p ≤ t ∧ t ≤ P :=
    ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩
  have ht (t : ℕ) (h : t ∈ s) : 2 ≤ t := (Nat.prime_of_mem_primeFactors h).two_le
  have he (t : ℕ) (h : t ∈ s) : 0 < n.factorization t := by
    change t ∈ n.factorization.support at h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hnprod := Nat.prod_primeFactors_pow_factorization hn
  suffices hall : ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t by
    obtain ⟨d, h1, h2, h3⟩ := hall
    exact ⟨p, P, d, hp, hP, hb, h1, h2, h3.trans hnprod.symm⟩
  have hp2 := ht p hp
  have hmin := hb r hrmem
  have heP := he P hP
  have hep := he p hp
  by_cases hsing : p = P
  · have hpr : r = p := by omega
    have hset : s = {p} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun h => by have := hb t h; omega, fun h => by simpa [h] using hp⟩
    have hn_eq : n = p ^ n.factorization p := by
      change n = ∏ t ∈ s, t ^ n.factorization t at hnprod
      simpa [hset] using hnprod
    have hrep : 2 ≤ n.factorization p := by rw [hpr] at hr; omega
    obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 := ⟨n.factorization p - 2, by omega⟩
    have hlow : a+3 ≤ p^(a+1) := by
      by_cases hpbin : p = 2
      · have hpos : a ≠ 0 := by
          intro h
          rw [ha, h, hpbin] at hn_eq
          norm_num at hn_eq
          omega
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        simpa [hpbin, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (single_binary b).1
      · exact (single_odd p a (by omega)).1
    refine ⟨fun _ => p^(a+1), ?_, ?_, ?_⟩
    · rw [← hsing, pow_succ]
      exact dvd_mul_left _ _
    · intro t h
      have hv : t = p := by simpa [hset] using h
      simpa [hv, ha, Nat.add_assoc] using hlow
    · simp [hset, ha, pow_succ, Nat.mul_comm]
  · have hpP : p ≠ P := hsing
    have hPp : P ≠ p := Ne.symm hpP
    have h3P : 3 ≤ P := by have := hb P hP; omega
    have hp_cases (f : ℕ → ℕ)
        (hlp : n.factorization p + 1 ≤ f p)
        (hlP : n.factorization P + 1 ≤ f P) (hanchor : P ∣ f p)
        (hm : p * f p * f P = p^(n.factorization p)*P^(n.factorization P)) :
        ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
          p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t := by
      apply extend_budgets s {p,P} _ f _ _ (by
        intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hp
        · exact hP) (by simp) ht
      · intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hlp
        · exact hlP
      · exact hanchor
      · simpa [hpP, Nat.mul_assoc] using hm
    by_cases hrp : r = p
    · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 :=
        ⟨n.factorization p - 2, by simpa [hrp] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
      obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
      obtain ⟨h1,h2,h3,h4'⟩ := repeated_min p P a c hp2 h3P
      apply hp_cases (fun t => if t=p then P*p^a else p*P^c)
      · simpa [ha, hc, hPp, Nat.add_assoc] using h1
      · simpa [ha, hc, hPp, Nat.add_assoc] using h2
      · simp
      · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
    · by_cases hrP : r = P
      · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+2 :=
          ⟨n.factorization P-2, by simpa [hrP] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
        obtain ⟨h1,h2,h3,h4'⟩ := repeated_max p P a c hp2 h3P
        apply hp_cases (fun t => if t=p then P*p^a else P^(c+1))
        · simpa [ha, hc, hPp, Nat.add_assoc] using h1
        · simpa [ha, hc, hPp, Nat.add_assoc] using h2
        · simp
        · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
      · have h3r : 3 ≤ r := by omega
        obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨b, hb'⟩ : ∃ b, n.factorization r = b+2 := ⟨n.factorization r-2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
        obtain ⟨h1,h2,h3,h4',h5⟩ := repeated_interior p r P a b c hp2 h3r h3P
        let f (t : ℕ) := if t=p then P*p^a else if t=r then r^(b+1) else r*P^c
        apply extend_budgets s {p,r,P} _ f _ _
          (by
            intro t h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · exact hp
            · exact hrmem
            · exact hP) (by simp) ht
        · intro t h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simpa [f, ha, Nat.add_assoc] using h1
          · simpa [f, hrp, hb', Nat.add_assoc] using h2
          · simpa [f, hPp, Ne.symm hrP, hc, Nat.add_assoc] using h3
        · simp [f]
        · simpa [f, hpP, Ne.symm hrp, hrp, hrP, hPp, Ne.symm hrP, ha, hb', hc, Nat.mul_assoc] using h5


/-- Exact denominator and divisor count of the base constructed on the
prime support of n. Each d(r) is the divisor factor assigned to prime r. -/
theorem assigned_base_specs (n : ℕ) (hn : n ≠ 0) (d : ℕ → ℕ)
    (hd : ∀ r ∈ n.primeFactors, n.factorization r+1 ≤ d r) :
    n ∣ (∏ r ∈ n.primeFactors, r^(d r-1)) ∧
      (∏ r ∈ n.primeFactors, r^(d r-1)).divisors.card = ∏ r ∈ n.primeFactors, d r := by
  constructor
  · calc
      n = ∏ r ∈ n.primeFactors, r^n.factorization r := Nat.prod_primeFactors_pow_factorization hn
      _ ∣ _ := by
        apply Finset.prod_dvd_prod_of_dvd
        intro r hr
        have := hd r hr
        exact pow_dvd_pow r (by omega)
  · rw [← ArithmeticFunction.sigma_zero_apply]
    calc
      _ = ∏ r ∈ n.primeFactors, ArithmeticFunction.sigma 0 (r^(d r-1)) := by
        apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
        intro x hx y hy hxy
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy) hxy
      _ = _ := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)]
        have := hd r hr
        omega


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


theorem log_large_of_three_power (m p : ℕ) (x : ℝ) (hp : p ≤ m) (hm : 0 < m)
    (hx : (3:ℝ)^m < x) : (p:ℝ) < Real.log x := by
  have h3 : (1:ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hl := Real.log_lt_log (by positivity : 0 < (3:ℝ)^m) hx
  rw [Real.log_pow] at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hp
  nlinarith [mul_pos hm' (sub_pos.mpr h3)]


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


private theorem baseline_checked : ∀ n : ℕ, 0 < n → ¬ Squarefree n → n ≠ 4 →
  ∃ p m B : ℕ, p.Prime ∧ n=p*m ∧ 3 ≤ m ∧ p ≤ m ∧ 0 < B ∧
    n ∣ B ∧ B.divisors.card=m ∧ B≤(2*p)^m ∧ (∀ t ∈ n.primeFactors, p ≤ t) ∧
    ∀ q : ℕ, q.Prime → m < q → B.Coprime q := by
  intro n hn hs h4
  obtain ⟨p,P,d,hp,hP,hext,hanchor,hd,hprod⟩ :=
    factorization_allocation n hn.ne' hs h4
  let m := ∏ t ∈ n.primeFactors, d t
  let B := ∏ t ∈ n.primeFactors, t^(d t-1)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hdpos (t : ℕ) (ht : t ∈ n.primeFactors) : 0 < d t := by have := hd t ht; omega
  have hPdp : P ≤ d p := Nat.le_of_dvd (hdpos p hp) hanchor
  have hm : 0 < m := Finset.prod_pos (fun i hi => hdpos i hi)
  have hpP := (hext p hp).2
  have hPm : P ≤ m := Nat.le_of_dvd hm (hanchor.trans (Finset.dvd_prod_of_mem d hp))
  have hpm : p ≤ m := hpP.trans hPm
  have hnpm : p*m=n := hprod
  have hm3 : 3 ≤ m := by
    by_contra! h
    have he : p=2 := by omega
    have he' : m=2 := by omega
    rw [he,he'] at hnpm
    omega
  obtain ⟨hdiv,hcard⟩ := assigned_base_specs n hn.ne' d hd
  have hB : 0 < B := Finset.prod_pos (fun t ht => pow_pos (Nat.prime_of_mem_primeFactors ht).pos _)
  have hsmall : B ≤ (2*p)^m := assigned_base_bound_finset _ p d hprime.pos hp hdpos
    (fun t ht => (hext t ht).2.trans hPdp)
  refine ⟨p,m,B,hprime,hnpm.symm,hm3,hpm,hB,hdiv,hcard,hsmall,(fun t ht => (hext t ht).1),?_⟩
  intro q hq hbig
  exact fresh_coprime n q d hq (fun t ht => lt_of_le_of_lt ((hext t ht).2.trans hPm) hbig)

/-- A strict rise of the Chebyshev theta function detects a prime in (x,y]. -/
theorem prime_of_theta_rise {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hrise : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  classical
  by_contra hnone
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    constructor
    · exact fun hp => Nat.primesLE_mono (Nat.floor_le_floor hxy) hp
    · intro hp
      obtain ⟨hp_le, hp_prime⟩ := Nat.mem_primesLE.mp hp
      have hpy := (Nat.le_floor_iff (hx.trans hxy)).mp hp_le
      have hpx : (p : ℝ) ≤ x := le_of_not_gt fun h => hnone ⟨p, hp_prime, h, hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx).mpr hpx, hp_prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE x, Chebyshev.theta_eq_sum_primesLE y, heq] at hrise
  exact (lt_irrefl _ hrise)

private theorem tail_window (lo : H1) (hi : H2) (x : ℝ) (hx : 100000000 < x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x) := by
  have h9 : (9:ℝ) < x := (by norm_num : (9:ℝ) ≤ 100000000).trans_lt hx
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
  have upper : Chebyshev.theta x - x ≤ x/(2*Real.log x) := by linarith [hi x hx]
  rw [cv] at upper
  have lower : -(y/(2*Real.log y)) ≤ Chebyshev.theta y - y := by linarith [lo y (hx.trans_le hxy)]
  have e : y/(2*Real.log y) ≤ y*d/4 := by
    rw [← cv]
    apply div_le_div_of_nonneg_left (hpos.le.trans hxy) (by positivity)
    linarith
  apply prime_of_theta_rise hpos.le hxy
  have hy : y=x+x*d := by dsimp [y]; ring
  nlinarith [mul_le_mul_of_nonneg_right hyx hd.le,mul_pos hpos hd]

/-- Every integer in (a,b] divides M. -/
def Covers (M a b : ℕ) : Prop := ∀ d, a < d → d ≤ b → d ∣ M

theorem cover_join {M a b c : ℕ} (lo : Covers M a b) (hi : Covers M b c) :
    Covers M a c := by
  intro d ha hc
  by_cases h : d ≤ b
  · exact lo d ha h
  · exact hi d (by omega) hc

def checkBlock (M a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (M % (a+n+1) = 0) && checkBlock M a n

theorem cover_of_check (M a n : ℕ) (h : checkBlock M a n = true) :
    Covers M a (a+n) := by
  induction n with
  | zero =>
    intro d ha hd
    omega
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    intro d ha hd
    by_cases hdn : d ≤ a+n
    · exact ih h.2 d ha hdn
    · have he : d = a+n+1 := by omega
      rw [he]
      exact Nat.dvd_of_mod_eq_zero h.1

theorem prime_of_coprime {q B M : ℕ} (hq : 1 < q) (hsize : q ≤ B^2)
    (hcover : Covers M 0 B) (hc : q.Coprime M) : q.Prime := by
  by_contra h
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have hqmin := Nat.minFac_prime (by omega : q ≠ 1)
  have hle : q.minFac ≤ B := by
    by_contra! hgt
    have hdiff := mul_self_lt_mul_self (Nat.zero_le B) hgt
    simp only [pow_two] at hsize hsq
    omega
  exact (Nat.not_coprime_of_dvd_of_dvd hqmin.one_lt (Nat.minFac_dvd q)
    (hcover _ hqmin.pos hle)) hc
private def modulus : ℕ := 0x2eaed76ca0c23b0be2d8fa6db1d530fe4dc257b1c0c926050d87583d0bdad3ea0169ae86ba3302bdc56e984c004f1c59f6cf6e16e8c405d4157272afd774dc967f4edb8b8563ec2af77b2c9b17c19bf3e0cf014c0b160cd718c7ea80e722053fe9536f48d8a22c1e11e165cc3a7ae2188a51433c46925454353fec601ab12fdc3f47992b16c287a1805abe7f895599635b596f76983435aea3f70ac198ef0d0f5e02d40b8923f4e35222fcbab0cd7d7faacf6164cc7387e5eeda778c926a72cf380b8c7d73a778024f0ce943359fa4c9967a2a76982d68c0772d71504da14db56eeb32d133ad9b56fb8a0f33f52c095c11e77b8d0d0fc3df8af2d32d794db241663b86866f502088ea9cf243404c093f4719c3c0dd95891a9005128f6fb5df206ddb2bb1d7250a6122ae54a52b53f00029f5e6fdffdf94adb15be306eab78af79965111e45fd911b142cc51559ab42ea0b2a80b65be4809cdfd815203a680e8921729be088e65ced5af81be3d05b309b71987d96c022ffac9f058e135abf6b626a07c9ef1ea5e8abb63d88c6ab9f0235ceecf6d74f414c2ff45d0294fc7d71474687cb45e6c557d426842ef73dcedd343aca5e41a8286c14c1715a49b1ad5052f915c9c6e2aa5d6618aac6bbdaa684f9d34591554e809a9cb7ea0c35869857a023f664dba31eaaeda8e04cddc607a076185d45fbf678a641b345e77b0db444d73893bb30087feb19aca8acc68abe31aaceb69656b6af26bff2172afbc120867f9b13c943cc1557d5bc574cf468d67aed24c5b9677ce85695a13fbcd814b46664fb29ac47653e66097ba494501cd34a68a82fad051ffbd66e61e56a339d1612c93f39cbd19c8e3f4691c7df1cd05a7e2b3ac7b1c979f6be675d69161a5cbc07a9af7a964559e5e90a9cb9852cb98c6461bce5d82b4f898b4886864ab184fda941d662725445953db491bdfa56aa06c123ba1ada39175f3917c0c1a97a464f267ce8b9a83bac084bf6fc18fddefc6e9c68afef8db77974d5872ff11ec742d1b4a2598e986e81aabd57b3a2061f210bb754af0fcc5374fd6f63ceb1982fd588e20f8e05a61e55a718e92bf9b0762329cb2064d6fc5deb1042b1db4c8c8d949c3b966fc32ee50a569f4bf5707db3ed98e34d3a72e8b786552687adb407d3601ede4bd30c2d9d819a8ec91e7d740f5f41cc294ef040d4cbf2a44b97c49b7b1c2ca807405dc1541c52cf7e270f79cb39a24607a6f66aab7936ceaac917ab0546dc8da71c86fb81228eb8e69148c193ea40167f75f3bacf76484eb762d42eec0c6ebaba745d618deb6b818824c913d6b4d1756c2fa472922be27066b251e642070eec9f835459ff1f85fd5ccbc5d9e77c6655c6ff2f716bff6d01853304f615bb9b2f2a1392541c1aad978a7b7e6b60b639bd47385137a51094662e7f362ba3a06ff563e72060348ca9317cc7f8a9766fc002ed781824b73731ada045dff5d15ce540048d2c4526ed21120f876935e2d849e363efb230133041724cea0bef1a510588859bc2aefefce18da687a13fa8c7211e987444df0a80fa9d29211df63749200dcf64ce5b1738122cd0181b747d213bbfdaf51c8b6d44cb61e733c0e05fddc0228a91982bc0395f954ac97b65c2277256e0b41edc2a6d3b2b2a19606e085b31a82055dcfd1f018fca6cc8d09313e800ed70e085563c34fabc0d5ee7b805525fe3dd6e5ad4bbe2ace8ca774a7e790d45a8a202ac2055d9cc23c30645d32053bc79dd07a8faf0ab4e0db9b950ee3a0cc7f9b56d95744ebcdf6a7fe35084b79ee67250e2a291272e7be06a9d963b64a0ddd0ff87da30bc524539a9550f9456ade34521c53ff729129c1f93567dae949f545235e2ee3f4522e164bfb78f1da87e444a014829f2e06a375d818f25c4bb8a9b29f9e816c373471792ff4867321c3af5fdb5a8c7d1c385461f78045c1e1dc4033b7d4f9019c1b1d0cfd9b2956e9bd6492a1209e48ea37b93cfbbd46f73594690c761b8a47517acc74ed83811f0b45171ba828820c35ba10ad578d3a4f54e5946df3d804f9c6742ccc6442b9ecfabac85cf201393f2d9c95b1f59f481540a30e711609f67d4272d639b1032cc0c6c15d9e0d8965fd60ad1515a047973a193c283cb93f7d07b1ebdc19361139c055ce01a979650c6e4abfffbdced547fc26edc8582c1d08af3d3b06a971615545bd837397eab692eba2be6c78ec0ceb0fc2d1e2f080c8789d1e429764a0afa536e9a0bb902e4251b39dbc143b61a85560523db3d3b3bf7618ac461e1e228b899065682134f750118e5b67eab500417307749b132f21630ab03e09ee267f6e0906c81d043a3a3f0bef252538384c121a06e38ee76ba2e894f5cea4da1d7e634df74ef3da4e17dfcea8a9af65cbe3fdc95560c28e8fd028832f9f826f0a10d6cc84a54f0c93b132238bac8f43fd7fa994c693bb45d1f1ad88b207fd9a1204261e1598f2ba102de07de109a4a4ced135a86c49640052bf3857df74d6a85f9077f23ec38bcf46c54917243aa97cab108efbff4274a5b6d6db2acaf432d679f5da2845c3711f6bacd75dc93b76c595675acbe3850979836c276c8debdd580f2000

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover0 : Covers modulus 0 1024 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 0 128 (by decide)) (cover_of_check modulus 128 128 (by decide))) (cover_join (cover_of_check modulus 256 128 (by decide)) (cover_of_check modulus 384 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 512 128 (by decide)) (cover_of_check modulus 640 128 (by decide))) (cover_join (cover_of_check modulus 768 128 (by decide)) (cover_of_check modulus 896 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover1 : Covers modulus 1024 2048 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 1024 128 (by decide)) (cover_of_check modulus 1152 128 (by decide))) (cover_join (cover_of_check modulus 1280 128 (by decide)) (cover_of_check modulus 1408 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 1536 128 (by decide)) (cover_of_check modulus 1664 128 (by decide))) (cover_join (cover_of_check modulus 1792 128 (by decide)) (cover_of_check modulus 1920 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover2 : Covers modulus 2048 3072 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 2048 128 (by decide)) (cover_of_check modulus 2176 128 (by decide))) (cover_join (cover_of_check modulus 2304 128 (by decide)) (cover_of_check modulus 2432 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 2560 128 (by decide)) (cover_of_check modulus 2688 128 (by decide))) (cover_join (cover_of_check modulus 2816 128 (by decide)) (cover_of_check modulus 2944 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover3 : Covers modulus 3072 4096 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 3072 128 (by decide)) (cover_of_check modulus 3200 128 (by decide))) (cover_join (cover_of_check modulus 3328 128 (by decide)) (cover_of_check modulus 3456 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 3584 128 (by decide)) (cover_of_check modulus 3712 128 (by decide))) (cover_join (cover_of_check modulus 3840 128 (by decide)) (cover_of_check modulus 3968 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover4 : Covers modulus 4096 5120 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 4096 128 (by decide)) (cover_of_check modulus 4224 128 (by decide))) (cover_join (cover_of_check modulus 4352 128 (by decide)) (cover_of_check modulus 4480 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 4608 128 (by decide)) (cover_of_check modulus 4736 128 (by decide))) (cover_join (cover_of_check modulus 4864 128 (by decide)) (cover_of_check modulus 4992 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover5 : Covers modulus 5120 6144 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 5120 128 (by decide)) (cover_of_check modulus 5248 128 (by decide))) (cover_join (cover_of_check modulus 5376 128 (by decide)) (cover_of_check modulus 5504 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 5632 128 (by decide)) (cover_of_check modulus 5760 128 (by decide))) (cover_join (cover_of_check modulus 5888 128 (by decide)) (cover_of_check modulus 6016 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover6 : Covers modulus 6144 7168 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 6144 128 (by decide)) (cover_of_check modulus 6272 128 (by decide))) (cover_join (cover_of_check modulus 6400 128 (by decide)) (cover_of_check modulus 6528 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 6656 128 (by decide)) (cover_of_check modulus 6784 128 (by decide))) (cover_join (cover_of_check modulus 6912 128 (by decide)) (cover_of_check modulus 7040 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover7 : Covers modulus 7168 8192 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 7168 128 (by decide)) (cover_of_check modulus 7296 128 (by decide))) (cover_join (cover_of_check modulus 7424 128 (by decide)) (cover_of_check modulus 7552 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 7680 128 (by decide)) (cover_of_check modulus 7808 128 (by decide))) (cover_join (cover_of_check modulus 7936 128 (by decide)) (cover_of_check modulus 8064 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover8 : Covers modulus 8192 9216 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 8192 128 (by decide)) (cover_of_check modulus 8320 128 (by decide))) (cover_join (cover_of_check modulus 8448 128 (by decide)) (cover_of_check modulus 8576 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 8704 128 (by decide)) (cover_of_check modulus 8832 128 (by decide))) (cover_join (cover_of_check modulus 8960 128 (by decide)) (cover_of_check modulus 9088 128 (by decide)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cover9 : Covers modulus 9216 10240 :=
  (cover_join (cover_join (cover_join (cover_of_check modulus 9216 128 (by decide)) (cover_of_check modulus 9344 128 (by decide))) (cover_join (cover_of_check modulus 9472 128 (by decide)) (cover_of_check modulus 9600 128 (by decide)))) (cover_join (cover_join (cover_of_check modulus 9728 128 (by decide)) (cover_of_check modulus 9856 128 (by decide))) (cover_join (cover_of_check modulus 9984 128 (by decide)) (cover_of_check modulus 10112 128 (by decide)))))

private theorem modulus_covers : Covers modulus 0 10240 :=
  (cover_join (cover_join (cover_join (cover_join cover0 cover1) (cover_join cover2 cover3)) (cover_join (cover_join cover4 cover5) (cover_join cover6 cover7))) (cover_join cover8 cover9))

private def checkPrime (q : ℕ) : Bool :=
  if q ≤ 10240 then decide (Nat.Prime q) else decide (q ≤ 10240^2 ∧ q.Coprime modulus)

private theorem prime_of_checkPrime (q : ℕ) (h : checkPrime q = true) : q.Prime := by
  unfold checkPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hq
    obtain ⟨hs,hg⟩ := of_decide_eq_true h
    exact prime_of_coprime (by omega : 1 < q) hs modulus_covers hg

/-- Verified chains cover [a,stop) including the case where x equals a chain prime. -/
private theorem chain_window (d stop : ℕ) (qs : List ℕ) (a : ℕ)
    (hc : qs.foldr (fun q t (a : ℕ) => decide (checkPrime q = true ∧ d*q ≤ (d+1)*a) && t q)
      (fun a => decide (stop ≤ a)) a = true)
    (x : ℝ) (ha : (a:ℝ) ≤ x) (hs : x < (stop:ℝ)) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (d:ℝ)*q ≤ ((d:ℝ)+1)*x := by
  induction qs generalizing a with
  | nil =>
    have h : stop ≤ a := of_decide_eq_true hc
    have h' : (stop:ℝ) ≤ a := by exact_mod_cast h
    linarith
  | cons q qs ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hit : x < (q:ℝ)
    · have hq : (d:ℝ)*q ≤ ((d:ℝ)+1)*a := by exact_mod_cast hc.1.2
      exact ⟨q,prime_of_checkPrime q hc.1.1,hit,hq.trans (mul_le_mul_of_nonneg_left ha (by positivity))⟩
    · exact ih q hc.2 (le_of_not_gt hit)

private theorem chain_to_log (x : ℝ) (d : ℕ) (hd : 0 < d) (hx : 1 < x)
    (he : x ≤ (2:ℝ)^(2*d))
    (h : ∃ q : ℕ, q.Prime ∧ x < q ∧ (d:ℝ)*q ≤ ((d:ℝ)+1)*x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x) := by
  have hp : 0 < x := by linarith
  have hl := Real.log_le_log hp he
  rw [Real.log_pow] at hl
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.add_one_le_exp (1:ℝ)])
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hcast : ((2*d:ℕ):ℝ) = 2*(d:ℝ) := by push_cast; ring
  rw [hcast] at hl
  have hr : 1/(d:ℝ) ≤ 2/Real.log x := (div_le_div_iff₀ dr hlog).2 (by nlinarith [mul_nonneg dr.le (sub_nonneg.mpr hlog2)])
  obtain ⟨q,hq,hlow,hu⟩ := h
  refine ⟨q,hq,hlow,?_⟩
  calc (q:ℝ) ≤ (((d:ℝ)+1)*x)/d := (le_div_iff₀ dr).2 (by linarith only [hu])
       _ = x*(1+1/(d:ℝ)) := by field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hr 1) hp.le


set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem coarse_window (lo : H1) (hi : H2) (x : ℝ) (hx : 27 < x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x) := by
  by_cases tail : 100000000 < x
  · exact tail_window lo hi x tail
  by_cases small : x < 256
  · apply chain_to_log x 4 (by decide) (by linarith) (by norm_num; linarith)
    exact chain_window 4 256 [31, 37, 43, 53, 61, 73, 89, 109, 131, 163, 199, 241, 293] 27 (by decide) x hx.le (by exact_mod_cast small)
  · apply chain_to_log x 14 (by decide) (by linarith) (by norm_num; linarith)
    exact chain_window 14 100000001 [271, 283, 293, 313, 331, 353, 373, 397, 421, 449, 479, 509, 541, 577, 617, 661, 701, 751, 797, 853, 911, 971, 1039, 1109, 1187, 1259, 1327, 1409, 1499, 1601, 1709, 1831, 1951, 2089, 2237, 2393, 2557, 2731, 2917, 3121, 3343, 3581, 3833, 4099, 4391, 4703, 5023, 5381, 5749, 6151, 6581, 7043, 7541, 8069, 8641, 9257, 9907, 10613, 11369, 12163, 13009, 13933, 14923, 15973, 17107, 18313, 19609, 21001, 22501, 24107, 25819, 27653, 29611, 31723, 33967, 36389, 38977, 41761, 44741, 47933, 51349, 55009, 58937, 63131, 67631, 72461, 77621, 83137, 89071, 95429, 102241, 109541, 117361, 125743, 134707, 144323, 154621, 165653, 177481, 190147, 203713, 218249, 233837, 250501, 268343, 287503, 308027, 330019, 353567, 378821, 405871, 434857, 465917, 499189, 534841, 573031, 613957, 657809, 704783, 755107, 809041, 866819, 928703, 995023, 1066067, 1142201, 1223777, 1311181, 1404833, 1505177, 1612679, 1727851, 1851259, 1983491, 2125163, 2276957, 2439571, 2613817, 2800513, 3000541, 3214837, 3444449, 3690473, 3954077, 4236461, 4539013, 4863223, 5210591, 5582771, 5981539, 6408791, 6866551, 7357003, 7882489, 8445523, 9048773, 9695099, 10387603, 11129537, 11924503, 12776251, 13688819, 14666579, 15714191, 16836629, 18039233, 19327747, 20708297, 22187461, 23772277, 25470257, 27289553, 29238787, 31327229, 33564877, 35962309, 38531029, 41283241, 44232043, 47391439, 50776519, 54403409, 58289339, 62452861, 66913747, 71693263, 76814191, 82300903, 88179467, 94477991, 101226401] 256 (by decide) x (by norm_num; linarith) (by norm_num; linarith)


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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182749.main := by
  intro lo hi n hn hs
  constructor
  · rintro hw rfl
    exact no_candidate_four hw
  · intro h4
    obtain ⟨p,m,B,hp,hnpm,hm3,hpm,hB,hdiv,hcard,hsize,_,hfresh⟩ :=
      baseline_checked n hn hs h4
    have hbudget := decimal_budget p m B hp.two_le hm3
      (hsize.trans (Nat.pow_le_pow_left (by omega : 2*p ≤ 4*p) m))
    obtain ⟨q,hq,hqm,hl,hu⟩ := decimal_prime_on_tail 3 p m B hm3 hp.two_le hpm hB hbudget
      (by norm_num; exact coarse_window lo hi)
    have hmq : m < q := by have := unchanged 3 m (by decide); omega
    exact ⟨_,candidate_of_prime_power_window hp.pos hnpm hdiv hcard hq
      (hfresh q hq hmq) (hnpm.symm ▸ hl) (hnpm.symm ▸ hu)⟩

end
end OMA.R_oeis_a182749_R2
