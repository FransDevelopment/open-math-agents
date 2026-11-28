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

theorem prime_of_coprime {q B M : ℕ} (hq : 1 < q) (hsize : q ≤ B^2)
    (hcover : ∀ i, 0 < i → i ≤ B → i ∣ M) (hc : q.Coprime M) : q.Prime := by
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
private theorem prime_of_check (M q : ℕ) (hM : ∀ i, 0 < i → i ≤ 10240 → i ∣ M)
    (h : (if q ≤ 10240 then decide (Nat.Prime q)
          else decide (q ≤ 10240^2 ∧ q.Coprime M)) = true) : q.Prime := by
  split at h
  · exact of_decide_eq_true h
  · rename_i hq
    obtain ⟨hs,hg⟩ := of_decide_eq_true h
    exact prime_of_coprime (by omega : 1 < q) hs hM hg

/-- Verified chains cover [a,stop) including the case where x equals a chain prime. -/
private theorem chain_window (M : ℕ) (hM : ∀ i, 0 < i → i ≤ 10240 → i ∣ M)
    (d stop : ℕ) (qs : List ℕ) (a : ℕ)
    (hc : qs.foldr (fun q t (a : ℕ) => ((if q ≤ 10240 then decide (Nat.Prime q) else decide (q ≤ 10240^2 ∧ q.Coprime M)) && decide (d*q ≤ (d+1)*a)) && t q)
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
      exact ⟨q,prime_of_check M q hM hc.1.1,hit,hq.trans (mul_le_mul_of_nonneg_left ha (by positivity))⟩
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
       _ = x*(1+1/(d:ℝ)) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr]) hp.le


set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem coarse_window (lo : H1) (hi : H2) (x : ℝ) (hx : 27 < x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x) := by
  by_cases tail : 100000000 < x
  · exact tail_window lo hi x tail
  let M : ℕ := 0xa1412f987fdd08ad24e5a9441960ff37ba4349d699129bda8d4a8306a80541079d05d18ef9733d2922fd53766b14a02e2ae6d6c723975753fefb392bc346df089f9180e8712ee5e32144d72df1e47d12ac79e82bffa2591c09be621cd50180e32446025fe6e36250715164e780a2ca93222a69db4251f2e41cece9bfe5d4fbc682a25b671fdd59442df08260ac9e00c0b492a73f348b1c3155b49350900b02e57c854f86afb1e28adab95a590fd9c40e6962d6c56e6b5296facf1b229a5aa8404e151e55700e79249f3a271c4e727f051e44581f7ddbe5cb76241a9005ed704e87dde73b64c24bb3a98666cb2cf26cec17cedcac22334e2a8499576bcb62036015328a130d543a80666e138557c1fc5a318377755f410bf10aefde4ef39b171ebadfd1059df1777766943e66e2c88ca37c989e417e4ce2cb572d346e5553fac5384f71fe9076b22eb169d9c7655a01c08cccb4e49d75dda678c0cd838de43c99a68cc4e5f727ccfd2cdab54abbc45d0743c58ed7c440732abbbf14cee66df53eed24ecfd66d44666293a1aa58bf5891e9bfa64b9aa4c1ddb39a21b3bd47bd31399de35a7ec7cca900100870206814544bb336013022d69470d2b3c170a83f9eb5d074f618a02916c472bbf85a82a279097e49532c56c2ea81af63c52bc2cae61be96aa52d94505f7a948d17f6205f7b49ac9dd509ab63c607376a7949898916acdacfaf68065cdc916baeeab3b2d2d2ad587561059ee4a548abc0727c1924d5f875181318455eaa4560a2d049bb3fad1de66777da048e00ee14f8d35105fe478b79c168a88f65ff6ab2c66c538392e50d24a77b658a8c01a944a5f7f423852f3fc52a59d4c3fd6ad3bd7b77b8346487cdb098ffb7a06fb412075a3aa7f652d9cda4d33dfc8fc52e7e5176db70bdf6da403a19cb698ddd3d9ce1b71371da69897acbe17893f7eadc3ece2f3afd45a79d3f606d682ef41628f3966ef7b57371314b622a735f3108705eccec3900043acdb935602e32a9c14df23ce267122ede7becb3b423407eb4362e5024d0c757a90b518c76fd6fe8f125e30cf4133cbe0fa6298ab93fb66f72e818c605217ca00c4054828858285199e23ad14c8fa0f2f399ea4a5416f6b65c15f87b10442db802baba6fba4e767db88adbcefd5ce8005f5d0defc008860e0f95bc03c2a69d47d250c7542ccfc444015b07d311ac468b3fc923e59291ec040e1016a71a09bac3576ff989becc65f03f6eedd26e9460bf983df25ad2a18d7d21a259f3d8ad5fb4823ea39de1c12e1cf538f4ea3ddce57c9cc5964db5291044b7c0f403bb3540425e69409ca11291cfc7af3cf6dbd5113c4c7a0ea14062fb918ff09835c7d9f92807badc46a644717b9c06ee1c046d59a381b1dc482fe3d2dbde4aaf206d1ab91a9a00b4123dcabb267b24d18c7c0cf1b6df9f86ae45831fada778bd3d9823632b4b359de97e87f6886b225b2f50ef103fa187c810447ff211e16848b2efe1d91f29f0a7286034cf0a68a1165a780f09ebc6808cd1ca2c22d3bb12777bb29a64337216405ab14db9df30ef06201eb8c1eb246b522c11361da5a7ae258697db3c06369931dacc38f8d1f86accf6f92e032ccf66079ced1b95810fef1f0fa662ceea4565cc26010763f0f0829661dff7365273f8921685a67460f240ec1fe994838098b48e9abe073b530e389635dfb7df1b5c66e60a2d3faad0d2d72b53a500ea0512b767e6c661cd8a4ec348a6a704e776f5cd38f3da8a1bb7a483a8852c0722badf1cf69e3f217d12ff8aadde0bfdab2754fd757d28f4de821e312acefe7e9aa301f20bddc5793b32e084583f337bdf511a01cabb88c428424090ccd6dadf21a71e41f1def847eff21d16d3ba2ce3cb01f387d219ba5941661a9d6a6d20f8b61cdd982acf2e9f8282efe1d738b017d373db87adf509dc1c49c60da1447190f97232dde85926c10a6dd273eb6abbe78e4a93552ed400d16c40ab17642fbc6f686ce19398512223c3369ba1d445d8d7f87a97492bc5152f38d7a5c07f2440e708ad40702e18150b979db3959a5c38eec0995e01d5da44cf8a686d0ff0893f59f5fc5e71931babf209c0d7472cc23b662ced3c3739bb2ac3fe7bad65e2f6d5a6702c5217e51c175db1eb76380dff0f5300eed199aebbaa4844716b72abfd79db10335f1044a5b26a10ed7d2398067284ba86afe553bfe6ab85d3cdeca28f2876791a69e36944712a022c49fc4fb1f9ad92412073c6568331560fafec56a0d9ada04bf989448f1d803606f931de785ee64d19d39c2355971a70c62442fe6d75394f53132a96848624dcb68a795b28037039032fd3e4fce439814bb7cecfd3d9b43df8072e6e84b386ef82cba1cc3124b76e3d94e11486a8e094365e82e8b72264c82cfed2d41cb7a9dc4262c9652af42cc53f2267f3356466648c23c088950f65acae1a516eb42db15928e6b94c4e9b27c124f3f51ac7c673466ba034b602e0a43262f36292d4242141a83125d609df76b3380f7a4477807e6622b95c86a51dab54b78b594d43f4613c32a0186f6d441392e997791257ffaaeedf2f83e281639bebbfd01dca9eec5bb5ac1ee28b4a959e2f19acb8cc639f90651d99f9b215f16c3f015f15a7a083f04fb98811f8589ae4e1cf23464b7b7c6b63216c87e0721b44357f37e64f2568d89e34a0ca5ac250b49d0199772af44c94df5e0f18d7ac78c0cb3e9287d2de0bbbac1915cf252694f22d35a5a2665990b87cf6cdef3fc7b5cbd33b25bca987b47e223072323ae4d0ae8ba0ed752f7b2bc8cccdcc2a0d90c727e92706a375b927604fb113869441e0a01d41cb7aadfbea9b41838ad37451c53164f50e2df2f13c49b769facc52ed9955543f3279606c2c5f69f81844d805157fbbc7a7603d15b37bbfdb20e25dc06f7345d9c0853db49a0c705a32d26da157ce44b7632e08922446286d400327337f43603c0076e84e6719ad8974104f28538a82a55f71a5afd3f2fb736155438fa587e710949ba9ce1e8928f165280946f0379528d51f4340c6c7b3e011f257ef7347febff1556e6c7a1408d9068a065da9895c39d84940748076b757ffd3cc8e180e8f1468c91a773bc7323648b1b488d85b067001c2bde604773c0a73c81d969ae11c0dccb7c40f657ae1e32c83cfddcb5eb3f0ad1689d849020ec36067937d893bb435673b49a9d04dcf8a80ae7bd39efcc111c62b807625e4f888376bc68c858e67954ef1a2d71c0488dcedf787f48d6e76bb6038a50e0770001d42c6ca1519909dede14a463f2186aed17440c2864dc0f9278794ae7b8918b9d2783588e91d118aa6d776bfade0c8652f89b91e969ab20bab3300869f4593e5b10389873cc6ec4d4c71943989c224df39b37f9e7626caef7b0977d7494d79c77675e3e8871b07b93e4f428193bfac464fb89044cad4e44d2a52050fef7a169e3716206862fb205a38a30e50d750e9c0af3cee149d019bc88f25e99014d3d413b27f8182baffa846cf023bf72799c8113b15c57ca91fc3b9f2e44fb0b8f18aa09a449c869869cd748c75e7aea98841754c7a58e07b6272fc3dae39a6447d63825aeb62fffc8ff1891057a9437ac47386276e100aec0baca65232f59c2482c21575ebcb4d828723ac2d2677e4d44ac0d33984e5dbb2f613ccd2ac5fea4d0ee3b10014081d8a70f5b168af84cf5df816521499855f84203ce6a77c1167550802550a4a30c1ced2b579d20f678cc042244737bed18acdeb86e8a844e18993276a60dc2416dff37e3849a016352fd676c7652bcdbb1546bf225b6670c4511d7a80c630c47f7e5ece19dc81888f4f92681ac87cfd2e0c3de1405128c74bb3152e37965a587564fb2f5e0297b87078d151cca79471f0b11a096a597330488303a7c3d826f824103d89c607ff8bdea2d85b7de85d98c546a24e6c9a3fa38427bf011c77b70fe8a93957e739a9e815dd0472832451d57dd0b81cbcc9ed9a42ebf5a365c6e4e051d4913286ae2ab0d3514ec5c0a56f7d1c0f04c217bad3c82db8c6ac65b4abd6d1e431e1947f1dbe8fed4e9937a092ecdf32a33a24144aaf07f8121f7efb08c9c18ebcb84b4baaad043cd3c8cd40cf23e24b63d48c6f56275762e99b8855669c058b2cd444a5c8a76926f2279d96d9b9d3f8427d66eb6f9b1c31f73d2e4612988e89ae550526649848ff62c36617da55351417e49d7ede56ce79643528889c2b2d134b19df532f596386827df2f70ddfda86d691ebcd57a20cfd3ed7a7b88414cbfc71236e958ade370e799ed0ba00e21a64b8c00fa449ac8f89932fb07abf5677ba5f51c2afa3cd378352d8c6f59e0dfe6b3e064b9ae1440d3aa6a223a5f529c2438e9b6c338de8c781e21a3596136a4215dc679daa2ae6c2c73974641457bfdbf395516d5c0205dc026358cdbc8cead8028536c9b61197ac312d97a82f1932b149eea5e8fa893a1cf7f73e97042c80b2649dbe3aed2a894b0d6df91ee27948f5cd4af05a342100db18cb6b99a5277ac05285538f279e584cd2e9105c7718da0b17dfb662bd3ddc32a21748ec29c384b0d96ae8167ccdd9ce11254ae607b592f0db56c6b6156c3db76800e1c97818a4e58d4232bb05b3cf0835b33002fa4e59687f82d152ca44d37d5017149430a85ce80be6a425e8b5b686bc0daa2c9f3a8f2c3fc3e54cc3d251e30563d6071f0c50069bf21e99d30e7ad7862f2622d9703f8ddda41488d840790a2843668a9c50ec25fe35c69a1f53191d9f8828fa4155b1c46b30e9a17e8fb05c34d0f6783b547676e114834dada7a7881c4d9325f5670ffe2a01bf03b122c7981eaee40165cd687244230119808d2def81c858e9987158239fd3aca3ab088f3e803f99e4d073574e67fc5a25b7c4833cbf47b1400a0631e025f86683eb069f0fd2469d0ec0d502db50f9d2e2b4ccf1340aaa03adcb734baea0a8842129851698940d9961f8a83e1746d0e7c02c0689c7b51fcfb732a2ff8ef8cd1db72d8b704a5c9b09534885de00a3f2ffb918c68b345d1aeb3ee9fe109a47108c0440ac1fcbd54a9381b15ad574f761513709cc098d923b6b0932ae38d249d0f4852a4f45eeb2f1cb9b89f9d832f90f12819ef5bf6255ec4b4e57b4b12f846aaa6bb1ec536f44296ff4ca91c1f82453b7950e137fd1095e3251fa78066cb6e604c8e932085821d2f38ed994f10e17c858ce0d78469790781f61a439c11b8403ad89695212375dcc814eb5c2a3508295283261c37248894293cf3e866a6129eeb176e4c3fcc729fc189df75eeca63df3fd70dbb8130ed0345cd3cc29c7df5179c52eda7f533aa0cbc9b1982bf3bf41b2b593870d10a6e434d784fc28c6e99b73e9f6ddb3073fadc6f4891fb7a563c9cb1686a597ca795c18eecdbb5662b3c3c544f908d5a9bfbdb1107f959b31994196a2b0b0f7819e9185230cf78578a9c43b3bcab2798d56ca4ee0449f42b9d6bd314043af04c2746b1dcfb259e49ef067472cb57a382a9088f11e9b58fa4f8c21baad90e9b8ff5df0e4e5192a99274ec24dba1c054663ca1e4003b1c18f5608f9b8c1be2e4fb4c2401d4b80ac4e68679c7b35e011d6e0d3cd6fe5aa80dd09f92f576141af97eb9d27e5b2ad9233258e550c0bb9aa62087ad07cdb46909f5308aeec38d55e88953b92209b021df91523dd7514831db55714d2a8a51e862f435b790ca8f5006098740ce00cddb83ab8e9a9bab99a3b86da06ab5864154ccad128822aad61865bbbc52cdc2d46860526f28d4624625c196b7da04f29d635edd1c67e140c1c49a46cc7cb50f53016f22b2807077b3f96d5e0f24a8a31c1b54c6d6cb1b92a50b46c2d6cd4ee34e4456b43900185a5de2c6fe14ead9e7cef55ae4ad343bd5396c6701d7d0d7bbcc7d7b2e7cfe98c080484f2532c7380c23e2b7b078f56d55473d87a154e9f01cbcd5c25c45acc750970e0a4b0d26a49baf1052b85b24dc5e0547ac8bc7d8afe537a2c1981231cbf2efdab960306f1ac7e130510fbb687a5c42a048fd672b0dca3e5f287ce1cc5596999c1674970c7cf2558039c36503cbac8b4135537c59d9b0766124cc50c07e8900b16585a013360f277fe13c264070c3ff9342a4db60efd25ded99bcce89a68ec2819d8552a27511fa77db0c95f1515935d058f99ed22cacb5640de24522e4a8c0d076865df102de10af541d4efc0b1d9195176c58f111099a8a15b85c26de0e0d547c4b92534750c256754c04d6cb056d636c3a731bce385690f10dafdbd77f057b8c9508c74e1b119907b9391b39b0a32a28d8e63d0524e94fdba62a73f03f9ab5e5159de5db666a7558ced2c381b29f846bf52a739870220271f37203e588e8c41aface9aa1de7a35e3f6e5825d48b8d7e6b567b536f8ecef6b72538d4b2ad9107358e06117bbf80876a0b8ee88a59cd47230907bdda7652eeebcf9a6e97c0c0dca9fe3873afae7ce2d9d250da826ced2e3bfa29411a1ceb03664ac24226c6d3ab5796c58e0a1db3586ccc272b847e940ddc4953d46a92a8303673ae74cca62374556c78b071a8522522da0817d13acce4ad8387e188fe90d4797e6e79ea4fcd905d111f04d3e26943c0a7c2104e5bad4cf18b1a5d95639fde83c2b8db148cd13d0b7b9a099fbcf9ace7becd5a796054a72eb7029febdd315fd1f8c23c36eddcc807258a113f52be0ca33d3ca33ae0cd5d3e0103a0c0d3907cc065433326f2e28b729c4d6b819119e8519e0a66ac8317bca687edc405df22424b9a59e4dcbeeb3e77ac5f79a73bcc71595d07892da959b228c2d87d84241aa51f587a2edb0deedb735e80f339f3963ac4f49d5b99d586a04aaf65b8d9b67cb7952efbd0ac8df7e5e7bc0248df22427c57183d8013b0db092a1e437b787296396af9e962f3cf319487ee9b34b63317e031dca0804b34ae7fe8f7698046e87aa5bf8ae93704da33fa985cc4c780c12b9599e12846f6b3efe970532abd19be553d2bacf2b777dbb222db790d321ac625f12bb5cfa73ef2ac9bf534721ea8541c269a1c385271c22c372d122783fd035695b605a0c8b2cb5e8f1614014862c2abcd704866dec5bf803040fb37ec4409ae6666e8f725cb28f431511ad3a8290edf8c2de721172d1049c2c044924658df56b5f8d6351b39567cfcc6d2810eaecdfa0f6db9249177dc89a7128f0a6203ae10e10447045ab454833c5413670ffb62b3f6ca435a6c38a047079900b56d4c4e41c2fbb2a4b631b70a8232e175211648d8468a0b9c676e7d632cc98781f092d81f7906fba96a8b909adae6386a01080ccac0f34d2beb1265de91b3ee7854dd5b02507da2861d1592ef408e42faf59150429cec749733ef27f4faf780f2284b68402c717f90117f4e9c6231fa3644bfc1af04bbd39731f42811cf29e8793c9284661ce7b2b4011690f2800fdd6e0e5b6ac37071e046d8dd50040b96fcefe4d819c9e82bb0e29a502635cfa5dff615a388dff92f4d011b06f6941f343126a2d4e7b71d2a328e97f00a94e2e945d3b3cbd52ee749841a8aa4193542504c39dffa9b3ffecd04e125d83206eee5493572d82a5b57b35732a50abe5a287d020bc20f3dd594d0e69b67c6740fa7078a2ae1b230fe74a4fab396a0ec242f0065267d5c7939a101bc73bb9e5a788e489944cbf2e190c93ec747b6dedc6e8c3b74b166809ab1ef350f647a037c84dd5c209aa9d59ad2a9c608c3bf0d2bc9d5f692e7daa0c2ff57e36539c93d7e1d2cd0b70c6077db3941abd923990da00df4c95d1eb5a3490ca9c4f16aacec314e9e61fd4bc628f55b1b86ba3611fd22488c5baed56a8f84c71cb1723ff59b0fd11f3c14e367122014ee07025d623adf49dff57cb0d5e7b062b279354e02aeddb1001fed7f4f2f0785a895714ed5689808679343fcfa2eac0bfe3e4a768b73c78a06b22bc81d39106ee5d2cfb35e1d9b6bb8a131b30804615417044e8d36839e11cd76758b1fe274cbd895f12f4e606b691c9b20267b43f89e6fcb32bb0ff0d44e8c9ebabaf1a19c7695d4c97975783c356d3aac21192b34231fdf1d7f1eca857490f14e6c7ded098b725746f994648b69d306ab6592a02428779a12311e6e500df8b627eaecd675b40faba851e846171a9203fb61261b520ba5075dedabefc6f64b29b2f1ce9eb9736c7b6e576e9263063aaf312faffb7d5b0a4304abe20ebf3792622ec1861280042ecadf5a3da2a294510d2a7f38f5277d97f6d067ea1b47d7e33332e943faf149f0de28a0b5ddf43f31843d30420776c862bb76a56d709dc24005b6806d23b1ccabcfe0824fbbc5576dcc9b551254798ecc844e62dc985cb9c05702bffa029d5db29fd0f4bd68dfcb5494554f184cffad901ce8615f75d8b733b215523362cee7ca3b69891e06b4b686470ebc9aa3223ef90b6ef36a0dff4c38fd5ea657e4d60c385f9e6d799e2395aeed5510a9cafa21dca1f034dcc3047a887d528c46f76c026081e7bced70bf5a55ae6af5070d8bf2cbcb56a57db005ad3ee1d9b23c95f203ce6f3a92fa0b28f7f5c1e4aa99915364ce711f02e22dc711078c5ebaf28f941003c6fd57cd63c4ff6e529ade5f6562639c35d983f39f4599c30008b6571cd04cfd468d780622ad4958b59d6dedbab1b478ee8b219eae73768f6ce3f432c752076c0179c142fcdba11022d87156073c06b87d6116d14dda9b4f0d1ce8f3c0c6e4f68afb29eecd7ae1163f5e2a32553ec91678abc04d9427c59b96eb156f4d0206f90b3b1234ae674419c0b9faf01035496958c9f9403a519db0d3f5d04b131fec585d387f89baa709ad7fb29f4731996abd0d85b759391e9c3dcbc8d96c9ad036778c46f25c5db695df234ca072cb854b257885cc8d78e94bdce669ed36f0769929d377a3444248e199d87150b0dc39718d787d86102588835aa1fdc473dc2d3878778d8e6d6166b2f06a478e98e4432ac8beb0446948869dc7fba9d818421d06ad1fa6796ff51637a3f287dfc118d95262aa161828fb38a921e51d38bcf9b51d009808daa854264a6ecf2d472950066d428b22964f9009d2b2c05717b141acdf26bf097f03f63b12edaf75b232adf723a366bccfbb75f39036df9900692c79406627015ed7af2e91bb3985639345a09e6c7c1d220c3e07817d70d39c26caf066078239c94e2bcb1c58ab1788d253ca027e9ab42ee8b753d1f432e754ad70619fa67ab408df02980bede9e0d5f63a95add59e455cde1ec5124a2a5919332159e3374d6390de214016e2ac7829eb3c0d55275c8b8aabf5aebe508a0a1bd7671fc29cb1068959df14d5c4aa66b4abb0b25f660c2e94c1dd0a0f68fd94ac771e82e55821ffc2ecada824811603a9a22268226a2d75473f17142c6a86ac478b0365c2ccee200674bd519644b58f2016963f557ebb8971bf410aed37d6727132ebc6c2814e8c32d07ad3e8d5fc4999aea8acadcea88d3c38a3a2830e8567e4a30bb38506e2bb29c96ae673fc574354de7a45c7f0bfed72798b3a2226c1ead0330d52d4b44968771e1a17ccf4794cc79c69a7b631314793be92bbbfbc6c9961c93c19b8d78ec6ffef5e269713029fa708c4ee8a2d6cbc023231b9943dc2107b3f40a31dbaa806d062d931e4c10fcef7e67823ad082ceecfe57fdab226f117685b15b0572b431f385bbbfe197c19becfe627916565ec5777bd2e667e637e70a746398a10054a3f66fb3a95d9a4910757f55b8ff97bce34cb2a1ffe288f39ce258d1f48b573f11489b5c03e3a5d8a065d71744f49f60c0cbbfc38d595f2d3826d7ca821f9f0d06afd6c88793712373d39f08821d284ee24476d33cbc3e9a6b46d3dc758e8690f839245cb3999f061d88f0bcc7ae22a49617aff23f41036e0e9f7eb0bbd820e1aa023fc9b973fa9960f132c6bbf9745ed24b9a401ec0421463433a9682b7bc1ac71f40e41ed08b6df55026ed239029f6842e6d4e7f9260e6848083ebc41d4a76dfdf0c8b7090e12a04d8df2fb110a5e898d5782e43c0b9dea8d09d2ce71e8e9061229203804bcfebe3f725ccabb1eed5c2fb4292f750a972481dad0fabcaca914ea12b02a84c34d7ec29c00d70412f6f4445ff4a3def80eaeeafc52f606e118f77de24498d13fcf7a37460950b80b9acb453f39866034c57891c551d3395f03d0f9cbad0e5f4b7a71dba355948b3ee8d020ca85685bb74020140b8896d6b2f0303bdd10a8623f4ce61835d5790eb6e47defc7a86bc1a321afbe5caa22347d8569f37a6cb5eb3d2a8943afd4b4b4d00de933fedff904639a50d2c5e7fb240fa0efa80ddd444136dfaea5ea979f88e305860dc1a06be020007618359d43a51844bab3296a129e73a76ccbf46fad464d66c5e9049182999b0f77aaa8080cb323e5e0a0662693d7c37215909aa95ed1886555900957728c416d1068087613deffb28ad58a38916cd3591b999f3cbc52f1d9cbf030726594e72f50e205444c758d1fdb3722d44b97fbf439bd3c74af85c4847797922a3add0983f72da35267e9e3e8e3f532309bdf5d5fea10c2a262e7fb040c5406b0590d4c4c7b3cf331f714e5e8d5b228a541e56b032777baf9250b48b345de12ba012a804a5d3f2c34b6899d44e5b68859315c71aa7a19b6e3960a09e71efa70362b8d520f8b8574fea8ce586eef2e6f309c227bfb10394a42841921d3172652f271ece8417b0762b5a567de6d6dbb10f368559778452c2c3fddfc51727eb5e54fc0dfb517b179b868bd4c84d43baf29bef5cf012c90bf07dd7303c87142cd3c388cd67b04614f6528387820ab32c4e04226d2de9cd46797787b8d14979b16cb79321b87fa0a17495e11b726cf7beedc2d2949b163879f52752d753c03fdf87ff594bb2ce4d46a3223255fd779151472dbe3d9b65d7d9716b55ac57b5fd3674aad7a2f77b662f6d32d39a464a4573fc86d0f6820294338340a6ab08fe961892090ca57a58bf11b5150c071a6c7f09be04a50b08b4bd12b8705f57729a387bfa21263e2c208a92cc10919a64efd53076e2611bb13e7c8f04494c3b97a1c66717feebd9330bfd8477f0f0bb6829a52e62f7be59ae6e0cd509262d153ac8d4c7406ce06df5b40b05090883a457a3220622511a742b523e674c0543a0f3fc5c91c86b5cf649b08020493daedee69ff1e534385c32c9acf8a1da8cfde64fbcd7c9ddfabdea550979ff8291918f7b6eebbf3f0e57d60991218d0d108d090ee0abc9f2c47c87f9b22235f1e3db9ff4acd08d64cab29f89b44b819dc2d7f17641fc6519598632b3cdf01ff6c5f915a3661f5a7c7f9f12611d694fbc25f8fd04ca2b990f92d8bfe2f3b4df52a6d36954d6f0d6214c2625ad4d85dcf16d9e655f53be69b37d5e18bb977b8014bfe663f7b03246e53403c24f4989b90121715527a883ed6a4e3def55259877b5949af07e8374f51b138d2877ec8c2ba6500ba105d6eb750db9d3df9a8240c8ca4bc3fa73754f0627101c32c1759d26d3dc39ae0381f83b9523b94ae49cca1971c63074c46e3269fe6a2be700e7c99fb3a7e929fd515fed54b14a839cb1478a8474f03fd2aaa222c52c97c4f359edb852388b273548ff73bf1fd362772195abe2924f3225e9554eeb3ea0e9f3084963f7ef90c84fee7ff26e34462c9c374e0c4658d21ca6d939b2be0deffb7ba93f18c606523b7af9c4f58858662318426523264fe1caaf541c68edb7907c1253dd003ac15a041b952ece2980159cd627a642c37382656d44e1367ae655d2249e9b470af9ddda26f716535577cfef006e33aabb24f02dddc2af8a132cc655de703288cd37bf9cf1abbc16b8ebf84629f915de8fdcb59bd418d57321552c66409f3b0223734b6053d6742a9b82577f3815facb64b5dda1c17c73352836e2be125e0c16e03f9fb85331a846b7f56fef25fb6afac63db2447ce9628e63f66a0f4ed7baafc94cf57c51114dc5b0093c0458f910b0f4e3c8973ecedcaa9986bbef2a715ad60a12b9a3497add77f9fa53fe7d26028881507bcb62f045f1e05f5951997f697b302cf861df5aa805db4718952aa6d703436797d622fc2d7c4efc6d85ee332f54d4068dc4fbe41be40624d5459323109669d0e0fb9337dad7cc87e930ccd099622a36504359ca6cdefaf15cb017ad098855e43a51d248f2d44b094f080de9a0b7e205bd371dbf21d0d9258e951e8a57590bf1b0904b36b6b51b492ae534603dfeccf335e12d519927fd20460d719f3b33f9315ee3d6c33f9499063ee39edd061637e86be77f903bf68dafca9326d6bc53d4e8c842d06b4de0056e47b2d5d34be8b2b939e63b10acd71ccbd5ed99b588853bae325dbf92aaf49fc1f1bbcbe82c45291b76af7513010dd0c263d6914b5d0dc5c7eaee7e9f575803c54dd88dde992e6119b2934439cfed4295da741dfa0c6471e1682c60e14f57e03c481c0a2520ae2b7f1124f98f82fe39cc6f651f7d2aa1ee014c038c0071592211b7410545daa8f683a450c7dae1cdce93820e1a111006dd5855ca75946e7700056050f4da7586c8cf79e0a74deff436f7752a77715d470d73217dcc43601dcab889ace63eb20eadf80628f0ee05d0a68fa5664b1416d3a0787cbe964ffbada6486b4c1130c838df2a5f7915caf8acb1d9d87aee6238ec4c1e0c87245ae90bd1c17b3df73b32e80fb2386a0adb4037d7ac532482d7a25b3f59f0c5fd0be458ac1557b4f874c126e749f418ed0818af5ae014ddaa783d94f2deb1ceb2ce542d7d1b9e8c2098faa8cbcb6874b8a215a9f90b2eb4e80c6b4cc5e18655ebbe597f0589f2219251e504f426419cc1753c1cd1a7daedf552d5cef22f8ec4d0ca11e332a0959ece5eda0c59e5fd5232fe83965c98c86577e6e6bee23021fbf9b25bd865ea8787f23e3761109df57cff76672fd3c527a665c233b18f9036b29fd139def1907bd88b1149377821709d3cd674570e84fef9d4134cccdd3757aa9919795208a4f9dc24464b8db60bfccd88cd342dbadb72cc066a6ad35edf1e2b696e8f49d31a7333856d98eecd2985580ad5116cc04546d9c41102f5aa0b97c276d00afcef61cabb17bddc0073cadb1f1ad9571eaef8a66232b5fa387c800a6f12b6c55c43e273355f8e25d65ac72b1d18f20b816694419be3bc6943573aef41e95bf079200895ff6ddb8d29b964d990e8e260f984bea5368a87042a3b0318d729c551502425be31843af01f2f37132657a70b6f2beab35923e0dcf02dde6d3a6fcb12f03e32e887fabd3c84e817ed0b416c6e3f565dfb95d9d1463bf352442629141ff0980321cc98fbb3e7285887b744e7cbb2452dccd888f0794cf9aee3a87156111187c2acfe767d00d47d5887e4bf33d61c38da867ff4796f80f44c1911e4084bf9bc82efa96e90a31ae7d444d316084597c0d67fa240409ee20597e4814223099614a19dd42bd8b334f4f4a60365f402f0a8f34d90e88938d9cb7185479cf7dd240ea5f0a260e091b748b4075bea8ee34fcf95c2ae3b2b819ad9581893f5762e4907f5538b1fe4edad303c21fe908c65ee5626060afe09ceba397dded8297ef13bf03a32c2a443acda436868868c766ef65faae55660c58467416b00abd61440ddb864cfa97007ef9047e558ccd96b81cd96682ddae8a5be145f454947b463cbb5f331f6dc8c7d097e884462d0afddb00942cd5911465f908c888bc0211a33657007a903b52b6dd5ea787510ff779e021460db10548f72329496c3ed52591e0e2571041f8b4609c4de7c838c0784b7be6e7f8e51def657ae79f68ab3dc70e1df99d644afafcef8e4041fd174fa407c0e0b59e640a6822ef191f4d27486d81d2c5b7a4b93930378e663977b2ca7f31e9c8fed34432d9a68d569dd1d7b448992ac948581ab4e20e003ce92ff015483633b8ca529fe197757e11c37d463985c8a4e6a38f7d009c04997eb5b43f04cdb6b1e3349a06a4091212bc1b3b959731fa59d9a669591e901fb469e5e934cd32a8124ee59d018f1bc73f1198fefdfaad233a0de8c27ecc6c91d66c8e44243c6028be04bb54638f9d6f5c1412f8c5944c47c41232fd1e223ed987cc480644217ea024039dc0647d39214ed202693199b5580154d81f4f558fa1251c053986ae07e8837549d7073487661977176ae98a65e9d9fcb8c44af9832bf1eb78064482240f28e656327c519afafae8752913deca5008f8fdd945750b93df71699306546242dd6954a09ef6f53d223e44302b08ffaa36b5100e05eecebe5073782ba9e7ab033eb144996bcb8192a4a8517a22d918dfb91486627df1816e52145387baf50c2e5f2973af78e5f313a26a4271363beb37247142df0d723539156462b5a45a7ae44e80c15c2834371b89b95e632df27f3b490113169e9a46d96cf110cb3f5af134fc5767db89af6a8c16ea1ee3abf321c3956d93a4faaaaa82af7cb19092ea36f5ebb4af893f3a6a6e6f9860e7f42310a2e6cc2ecb292c6879347add33f82329808681558802ffe9e44289fa35a562dcbd856eab138f876a58b355aa1fc0bac19a8229ccba37738aa10703e0aa11d7e9d177173059480d6ed6cc53e5014f251e297a7700df25ae960a397864b6423a06b4f7e5cb812d986f9ea6862c8723716f6657f9f1318cc451aedc7455045944fbe5693a6a239359011b5a48780f32da58399d1bbd8e901559e38ca05b9b21d96dc634fc15ab88385f80dca44d9b84222eda98f85c1c1006c727406df35f5b5c587aa58ba4f2c6d1bb5040f2d31f3db4f04540fe6475590e3c9eb5c2e9c6599aafa9d6406701466e0ba5520725eea76fce7e241c2b9bac32af7b8ed5415840dcee01af73d73e58cc91973f962e7e8a46f6ce84f2154eb9edcbc45659acf36fb70bbe6b74c669a921bada1dc260976306b3b8225d2ffb86a2c0ad958acd49682084220e2334d67fa5de442db7a78b42990b193b8d385ef2d56baac3f98851b5e4f544cdb03de075a6408754f57b21d5fa8dd3dff377539cf39f7752987461b71b94aecfeb944e52d95d160201bd4ce52a86e0698fff5651df906b51277ad99fc10b72aed78792d574164c026e5b0d912e3fc02858c60803798fa9f29874378715bfd7308ee92575ed2025aa7a3892fe16208c1fc2c4844d95d2822c7b2f36bd1307ba56906ed7a6ccff5d7f38766250d37e1c64fc43135ad0554ccc3302097e2512c9a4c13b02dcd3d448226f70a258334a19ea1b1aa95fc39f0e5a0d22ae6f2f287a1105a24b54d98a3cb7fbc063628d42020b125748b214c2aedecd29a867d6079625ba8235bb4e4a48d59e64384f8e032d7948388d2adadd1064d7a1c8573f2a42403fd96d7039a95d82b0f377409869b55dae728a13af998f1c335155cd4289f3ecebf8e86287a492b510de5c2837c6f8f5938f9c3a3f74e0e363595db2637665da4e278b99f0e562cc41c115206d4e9b4c0048c28481a33361d002ad1453747ca05f048a1df489231895240e3d5f93a1befd4da8378da90dfb16ebfa0619b76b7a544dc0f358d2ddc9658d6fe754368192e835cf59bd83990d3f29b58bb44a8598b0fbd5bb498e462f98e3173061af3621bbd41efb01a225ded27404bfd37f6077a74530a5df5ac6ab95a6564cb4e8723f9d7ebeced81732672ea01518bb7eb24a8ded30f94357e0e4d0c858e62b3e65542570cfea242d2bdabbb3242bdc7b65fb16a1f5ab49157654543b4e62d46b56929b7ce125958428d8b73cb66111b48e0cdd4de7ac33a30c07a6e1f5fc68ed4c2180dbeaf402e38ae9e438fa49961fd2987ece7bbc0eec3c6da78ea8dd5fe4872da327467c8af1895ac8cb81c656075fe3c80a87c815eeed9f65b9199e1db20435e96e443ab9510cdecef010888ea91890e905cfde6d1b8b8f6254de2a420d1584cba2167f8487107b9582571f19a656a4d3e0880510eb54118c80baadb7760315f23737ef9aad9a6dda029a37dca47bd914f0f1115f63fa55dbdb5c04943063cb0823778d6439eca45f27c71b40b5133a05bc34be6ac7e047ccadbb05ff78eb8982d8facc0ef8776834edbbebf64f90b0c0dfe1a6da2a1bad4d4507c8a3b2d34ccc84ae44197b04fff7b7e2ca318a2b87f985a312b6af21f2b32c39c579a72e4ef8ceb561fadceccf7bddd5c601887bb7718c5bc63a4403d172407062b26fa314e16b83bb61df9aff0ff61f83ff09ec9744823ce7690103e84b7ecbcda80ba3f355783e0db7fdcc338972d8ffd86509d33dd31c36af499069778fac2a30fa961cc2f3ce1929209f1f02ad49bc036d9dedccaea4396aaf652773c6451854a18e0dc6495d1f1af8fafe0ed1b9eff7050e3922cb97ec16a502ecd1d283ff5185d4759ae012b41db2b3abf53e3d558f92e5df6ebd433fa7876ec054d7e378106d9f35b935f5afa13722e4ae73e8769f85f8f0db0bc2a1b30577eca344583ae28259a64739a50c1eb2ba9924c22c39136d64983da172a3d4dd65aaf9df723498ea885cf9982e5730a094f13155de0b7c0d22cda3e847539667e03c342d62e9a6425bc9caaef9eaacfbc46700faf01266eb1e54f886dc49573fc699f717812a87c9d9a05003c0d746b82432503819dc8c3b70af864deae95816b4a807075f6597ec1bc5502e635418aee4827058969692e5d2cf7234f083d18d1dea93d5199069a0e9848e28bcdda4c5e1a5aaf1cc7985a9d11b93c44d4b75225d7b0397c094c169d0328dfec1d3432470690644ce4a4a8e29aa0972e2e4582293464e4a4966d9afa0d8338463e7ad2241e6247e41591ad0cdeeaf3b836ca8f39d939a1fdf98af25c64058070955a5d8cfb8307d542f56c080157f2d8cf257e894b7e04d5d2cb2cccff3eb8a67d603db33a895a44bc48adbf44bf8be600f2fe1649e2ed307db88dea218f63bfce4e20f427d331903564f3f03d7d48622be46bb01d10095acface6daa28c4447c0709baa39ab04f4c1560df8bcf1606e60c478b19b01cab767277642592b389579c1bdaf5fe478eb98088c6cb59882dc5006a1a40e14969a7fd60cbc6323f175b50b8e135144f24e03829cff1ae2f40fe21a77255094a0d36b247b6bd749cf54912d563752dc7a9f998e2ecea768593cbee79b48bdfca62d9cf029d4ee6bf84e42605258fe0377b7a2b3910997d3abc69e374c5a0a59d9d3643aeaac076cb15b85d7727012a58b77f9e163ee169924fc2d004ec87c5041f4ff916539daedd718b2fd638f1bba3846a291abe5fbbfbb49568b602437b48dc34502227a982ae306a1be70eff8bd012bbe7d4a04045262640d140ca8c8e2ca5de110e27d77b6eeadc839751b3c9b1b49edad281502d303a0db77f301fb3668a70c1d6559874c12c5166dc63d69a54e791e0e8ffc8986cd075f310b51ae497a4536c2905d5c1283175c4f82a935cd555a97563585300ce38ac76395ad8b4c8ddf6963c377531751f1a72f9a50f2046eddaf3013e7c93536cbdd03d9410af003fb44f32a770cc9b1c947aca3c27a82f5907f95381901c41e8f5db1905649dca395f585a56fe323530aa946167d7175a478be9e62ffa724628f8623ced4eaf9261349a8868c05069f8df864ef2d398e5edaa3b2dc39cc075ccdfec7230e2d268f43d60c9a1e92866c73c26e0258c10d0732d8449167a5a03f24870fb30c3d394deb86cb413f8af91b27d5ba52bb270895f81c4731c27c6bcc2dc8feb3499660c31ccf14f049996e2d865019284471606958ad016dfe54604a9f56bb90406943b9095d2c23e5637b0626785d1dd33d42a406c9c6e1ecd324b924789662e4d207492293543d87db20e09c42e77997e4d9221720e22c81b8bf3f32d9753cde5d8b34ae15681bf3d2eae083f1535ea0b688e261aa1a03a2c33da3a50fe6f4444ca71c1c55912a33e76556cf282a89f841bb09a3be7d745f2f95a171eb60ff56f26ed589bed5c14fd00a1e4ab3de4cce5d98209dd4366883b9b1ba5d33ee7ede57423505549a2abeb8981b13030433a42eaef9c5f04a50de3f98230d1543e8ec0d45fac4f5eb65cac9225446d7d944d216e83319bb69b56342ed485f79b898122bd99b7b0a855238f18b21d3d93a19e3c095cd7698a6e2123933cf00c0892f0554332dbfb42f57faf37f3077668144929bafcd3d3dc1b0e4569479641ea722d450a5555c49639cfb1aa999f2b63ea0b580e6d1c086105684d0ef0a45123f4091c568b5cfb5fde2225c51dec829c28525b515e08173a8d3e42ff5dd1efbf11010b117bae486401be42005ce3997b9a5fe7251e886c11abaf2a339ad768754f842cd07382fa055874cf2e2248a9cd3aca77785ff64b2b188e5cf522216fda455efcf551163a9f7cad8f30cf89d9cf39c5287b08f0abcf83d7bd6c27744e56c24bf24654e6b39e2f8749b0c44707725c87efb15342320e1942fa9e24aedfe035dd5b2af9de70771830648e3f307e42d026eee72dd967c7f9f0f01d538bda08051dd0e117fe490fb64c1130ff61bf48e322a41e07eee50844334cc17198c7e7c7c4849dedf9db8e2589a99b6612749be7661f36fb77bc3ec27e6386876cba68ffe3e52507dd777747b5e4f9a185ea75d2658ca386ef9b2bc1e3358cd1263e40e3d57f4b8812c09b4eb8c490e63e8ef88e581ae7591a584e704478bd04936701b94de11c1106e99e6bb17eee51e767a0e89d52c03e9b7efeb3e5cb7d30e0f033e80156082833281c3986d7c0f6aea3de27fd514e5c40cfa04e259454e2de0384df0e1260cf3975a75849658363b8f96259bcccbd836462b3b5e08559f82defdbb1731a507b70e7b1bbeeae626e9ba014d34f42650d7d8b43697d971a61d3741d04cb3a83343fca7a7b739813eb4837e5819707678df89631c26ad9dfcebeadb252c41f4a13549ff36e0e8e1622150c8589fc0681aa3bf72057e6d49c54718bf20032878e784f6c71c962556bbb650640e2857319a5fbbd16fe7951a22434f7c20a32385fcdf0c9e3a8282107d9debca9f683819b185e490ab88a7f6eeb23d13943f43c88e7a75868a0e2b0bcbd3f6e9064d43c827ca10ad5f8cc3394c45b5ed6e3d0da83d9f725bd842a922fb8aa13b49ff7d715871c5c42a0b97f08922fb93648f8798b9b11ed8c4d91a393371a19a251f23af5eef2cbee9274881aa4a8ca665d8752cb98632899e7a741bbbef408a761b990db6a5acd2950dba5dcf293b30d3d55fc5296e56ff61c9888e534e73e0a03c7e02fdffaa3f98c25696acf694aeba707812174a083a6038b7a238109a5eff9e9e81365dafd269776ebef77dc518503e078452b083344d8b42478a48494ca42ede36a00ab82d9ddd40682eca080e532c00d90d7c4f413ced97365b3b41ca96a02f9d26077c367459105d682fda3d60bb8c4afc6790156a2cb1ff0ac8b263779ec8617236b8c6c6164ad24ebbf99d348be568a3be1f08c4b7b9b688943813a212f125c7a514962cf8429d0be31652dff4456a115a223a306846a1415de6cd3486770d30380d439703c139066924002c197a29e72478ca640d970fda0241583c7a29c65ad13cf07f879f236b4d35e8e3c44d125fdf21484085ff813dddd29a2b02462890445f199d81cfff857dbdcb7373b02c19fa98ff0891160c0c1cfdcacbfa6151e2b14abc8ecb2b660b85755c916aa65316f34c9fa5faa21b02f9c5f4594beecff2d757883519c9efbcc862aa3a8b6f0024190fa3fdafaf5fbfac14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have hfac : M = Nat.factorial 10240 := by dsimp only [M]; decide
  have cover (i : ℕ) (hi : 0 < i) (hb : i ≤ 10240) : i ∣ M :=
    hfac.symm ▸ Nat.dvd_factorial hi hb
  by_cases small : x < 256
  · apply chain_to_log x 4 (by decide) (by linarith) (by norm_num; linarith)
    exact chain_window M cover 4 256 [31, 37, 43, 53, 61, 73, 89, 109, 131, 163, 199, 241, 293] 27 (by dsimp only [M]; decide) x hx.le (by exact_mod_cast small)
  · apply chain_to_log x 14 (by decide) (by linarith) (by norm_num; linarith)
    exact chain_window M cover 14 100000001 [271, 283, 293, 313, 331, 353, 373, 397, 421, 449, 479, 509, 541, 577, 617, 661, 701, 751, 797, 853, 911, 971, 1039, 1109, 1187, 1259, 1327, 1409, 1499, 1601, 1709, 1831, 1951, 2089, 2237, 2393, 2557, 2731, 2917, 3121, 3343, 3581, 3833, 4099, 4391, 4703, 5023, 5381, 5749, 6151, 6581, 7043, 7541, 8069, 8641, 9257, 9907, 10613, 11369, 12163, 13009, 13933, 14923, 15973, 17107, 18313, 19609, 21001, 22501, 24107, 25819, 27653, 29611, 31723, 33967, 36389, 38977, 41761, 44741, 47933, 51349, 55009, 58937, 63131, 67631, 72461, 77621, 83137, 89071, 95429, 102241, 109541, 117361, 125743, 134707, 144323, 154621, 165653, 177481, 190147, 203713, 218249, 233837, 250501, 268343, 287503, 308027, 330019, 353567, 378821, 405871, 434857, 465917, 499189, 534841, 573031, 613957, 657809, 704783, 755107, 809041, 866819, 928703, 995023, 1066067, 1142201, 1223777, 1311181, 1404833, 1505177, 1612679, 1727851, 1851259, 1983491, 2125163, 2276957, 2439571, 2613817, 2800513, 3000541, 3214837, 3444449, 3690473, 3954077, 4236461, 4539013, 4863223, 5210591, 5582771, 5981539, 6408791, 6866551, 7357003, 7882489, 8445523, 9048773, 9695099, 10387603, 11129537, 11924503, 12776251, 13688819, 14666579, 15714191, 16836629, 18039233, 19327747, 20708297, 22187461, 23772277, 25470257, 27289553, 29238787, 31327229, 33564877, 35962309, 38531029, 41283241, 44232043, 47391439, 50776519, 54403409, 58289339, 62452861, 66913747, 71693263, 76814191, 82300903, 88179467, 94477991, 101226401] 256 (by dsimp only [M]; decide) x (by norm_num; linarith) (by norm_num; linarith)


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
