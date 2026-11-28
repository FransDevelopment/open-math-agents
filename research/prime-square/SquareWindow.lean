import OMAStatements.S_oeis_a182749

namespace SquareWindow
open OMA.S_oeis_a182749

private theorem card_power (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem one_of_card {d : ℕ} (hd : 0 < d) (h : d.divisors.card = 1) : d = 1 := by
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h
  have hm : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hd.ne'⟩
  have h1 : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr hd.ne'
  rw [ht,Finset.mem_singleton] at hm h1
  exact hm.trans h1.symm

private theorem split (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    ∃ a B : ℕ, 0 < a ∧ 0 < B ∧ p.Coprime B ∧ p^a*B = m ∧
      (a+1)*B.divisors.card = m.divisors.card := by
  let a := m.factorization p
  let B := ordCompl[p] m
  have hprod : p^a*B=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : p.Coprime B := Nat.coprime_ordCompl hp hm.ne'
  refine ⟨a,B,hp.factorization_pos_of_dvd hm.ne' hd,Nat.ordCompl_pos p hm.ne',hcop,hprod,?_⟩
  calc (a+1)*B.divisors.card = (p^a*B).divisors.card := by
         rw [(hcop.pow_left a).card_divisors_mul,card_power _ _ hp]
       _ = m.divisors.card := by rw [hprod]

private theorem prime_card {B p : ℕ} (hB : 0 < B) (hp : p.Prime) (hc : B.divisors.card=p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ B ∧ B = q^(p-1) := by
  have h1 : B ≠ 1 := by
    rintro rfl
    simp at hc
    have := hp.two_le
    omega
  let q := B.minFac
  have hq : q.Prime := Nat.minFac_prime h1
  have hd : q ∣ B := Nat.minFac_dvd B
  obtain ⟨a,D,ha,hD,_,hprod,hcount⟩ := split B q hB hq hd
  have h : (a+1)*D.divisors.card=p := hcount.trans hc
  have he := (hp.eq_one_or_self_of_dvd (a+1) ⟨_,h.symm⟩).resolve_left (by omega)
  have hcard : D.divisors.card = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [he,mul_one] using h)
  have hD1 := one_of_card hD hcard
  have hae : a = p-1 := by omega
  exact ⟨q,hq,hd,by simpa only [hD1,mul_one,hae] using hprod.symm⟩

private theorem length_excludes_single {p : ℕ} (hp : 11 ≤ p) :
    10^(p^2) ≤ p^(p^2-1) := by
  have h26 : 26 ≤ p^2 := by nlinarith [Nat.mul_le_mul hp hp]
  let t := p^2-26
  have h0 : p^2 = 26+t := by dsimp [t]; omega
  have h1 : p^2-1 = 25+t := by omega
  have h10 : 10 ≤ p := by omega
  calc 10^(p^2) = 10^26*10^t := by rw [h0,pow_add]
       _ ≤ p^25*p^t := Nat.mul_le_mul
         ((by decide : 10^26 ≤ 11^25).trans (Nat.pow_le_pow_left hp _)) (Nat.pow_le_pow_left h10 _)
       _ = _ := by rw [h1,pow_add]

private theorem reflect_le {a b k : ℕ} (hk : 0<k) (h : a^k ≤ b^k) : a ≤ b := by
  by_contra! hlt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hpos : 0<a^j := pow_pos (by omega) _
  rw [pow_succ,pow_succ] at h
  exact h.not_gt ((Nat.mul_le_mul_right b (Nat.pow_le_pow_left hlt.le j)).trans_lt
    (Nat.mul_lt_mul_of_pos_left hlt hpos))

private theorem form {p W : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hw : Candidate (p^2) W) :
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ W=(p*q)^(p-1) := by
  obtain ⟨hd,hl,hu,hc⟩ := hw
  have hW : 0<W := lt_of_lt_of_le (by positivity : 0 < 10^(p^2-1)) hl
  have hdiv : p ∣ W := (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right p p).trans hd
  obtain ⟨a,B,ha,hB,hcop,hprod,hcount⟩ := split W p hW hp hdiv
  have h : (a+1)*B.divisors.card=p^2 := hcount.trans hc
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp (show a+1 ∣ p^2 from ⟨_,h.symm⟩)
  interval_cases j
  · simp at he
    omega
  · rw [pow_one] at he
    have hbcard : B.divisors.card = p := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [he,pow_two] using h)
    obtain ⟨q,hq,hqb,hqpow⟩ := prime_card hB hp hbcard
    have hne : p ≠ q := fun e => hp.coprime_iff_not_dvd.mp hcop (e.symm ▸ hqb)
    exact ⟨q,hq,hne,by rw [← hprod,hqpow,mul_pow,show a=p-1 by omega]⟩
  · have ha' : a=p^2-1 := by omega
    have hp2pos : 0 < p^2 := pow_pos hp.pos _
    have hcard : B.divisors.card = 1 := Nat.eq_of_mul_eq_mul_left hp2pos (by simpa only [he,mul_one] using h)
    have hB1 := one_of_card hB hcard
    have hsingle : W = p^(p^2-1) := by simpa only [hB1,mul_one,ha'] using hprod.symm
    have hk : 0 < p^2-1 := by nlinarith [Nat.mul_le_mul h3 h3, Nat.sub_add_cancel (show 1≤p^2 from hp2pos)]
    rw [hsingle] at hl hu
    have h10 : 10 ≤ p := reflect_le hk hl
    have hnot : p ≠ 10 := by rintro rfl; norm_num at hp
    exact False.elim (hu.not_ge (length_excludes_single (p:=p) (by omega)))

private theorem lower_power (p : ℕ) (hp : 1≤p) :
    (10^(p+1))^(p-1) = (10:ℕ)^(p^2-1) := by
  rw [← pow_mul]
  congr 1
  have h := Nat.sub_add_cancel hp
  have ht : 0 < p^2 := pow_pos (by omega) _
  nlinarith [congrArg (fun t : ℕ => p*t) h, Nat.sub_add_cancel (show 1≤p^2 by omega)]

/-- Exact integer form of the prime interval. The lower endpoint is inclusive
and the upper endpoint is strict. -/
def Window (p q : ℕ) : Prop :=
  q.Prime ∧ p ≠ q ∧ 10^(p+1) ≤ p*q ∧ (p*q)^(p-1) < 10^(p^2)

theorem candidate_iff_unique {p W : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    Candidate (p^2) W ↔ ∃! q : ℕ, Window p q ∧ W=(p*q)^(p-1) := by
  have hk : 0 < p-1 := by omega
  have hlow := lower_power p (by omega)
  constructor
  · intro hw
    obtain ⟨q,hq,hne,hW⟩ := form hp h3 hw
    have h : (10^(p+1))^(p-1) ≤ (p*q)^(p-1) := by rw [hlow,← hW]; exact hw.2.1
    refine ⟨q,⟨⟨hq,hne,reflect_le hk h,hW ▸ hw.2.2.1⟩,hW⟩,?_⟩
    rintro r ⟨_,hr⟩
    have he := hr.symm.trans hW
    exact Nat.eq_of_mul_eq_mul_left hp.pos (le_antisymm (reflect_le hk he.le) (reflect_le hk he.ge))
  · rintro ⟨q,⟨⟨hq,hne,hl,hu⟩,rfl⟩,_⟩
    refine ⟨?_,?_,hu,?_⟩
    · rw [mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : 2≤p-1)) _
    · rw [← hlow]
      exact Nat.pow_le_pow_left hl _
    · rw [mul_pow,(Nat.coprime_pow_primes (p-1) (p-1) hp hq hne).card_divisors_mul,
        card_power _ _ hp,card_power _ _ hq,show p-1+1=p by omega,pow_two]

theorem candidate_of_window {p q : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hq : Window p q) :
    Candidate (p^2) ((p*q)^(p-1)) := by
  apply (candidate_iff_unique hp h3).mpr
  refine ⟨q,⟨hq,rfl⟩,?_⟩
  rintro r ⟨_,hr⟩
  have h := hr.symm
  exact Nat.eq_of_mul_eq_mul_left hp.pos (le_antisymm (reflect_le (by omega) h.le) (reflect_le (by omega) h.ge))

theorem existence_iff {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    (∃ W, Candidate (p^2) W) ↔ ∃ q, Window p q := by
  constructor
  · rintro ⟨W,hW⟩
    obtain ⟨q,⟨hq,_⟩,_⟩ := (candidate_iff_unique hp h3).mp hW
    exact ⟨q,hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨_,candidate_of_window hp h3 hq⟩

/-- The first fresh prime above the lower endpoint determines both existence
and the least witness at the exact diagonal. -/
structure First (p q : ℕ) : Prop where
  prime : q.Prime
  fresh : p ≠ q
  lower : 10^(p+1) ≤ p*q
  minimal : ∀ r : ℕ, r.Prime → p ≠ r → 10^(p+1) ≤ p*r → q ≤ r

theorem first_exists {p : ℕ} (hp : 0 < p) : ∃ q, First p q := by
  classical
  let P (q : ℕ) : Prop := q.Prime ∧ p ≠ q ∧ 10^(p+1) ≤ p*q
  have hex : ∃ q, P q := by
    obtain ⟨q,hbig,hq⟩ := Nat.exists_infinite_primes (10^(p+1)+p+1)
    have hle : q ≤ p*q := by simpa using Nat.mul_le_mul_right q hp
    have hpq : p < 10^(p+1)+p+1 := Nat.lt_succ_of_le (Nat.le_add_left _ _)
    have ht : 10^(p+1) ≤ 10^(p+1)+p+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    exact ⟨q,hq,(hpq.trans_le hbig).ne,(ht.trans hbig).trans hle⟩
  obtain ⟨hq,hne,hl⟩ := (show P (Nat.find hex) from Nat.find_spec hex)
  exact ⟨Nat.find hex,⟨hq,hne,hl,fun r hr hpr hlr =>
    Nat.find_min' hex (show P r from ⟨hr,hpr,hlr⟩)⟩⟩

theorem least_candidate {p q W : ℕ} (hp : p.Prime) (h3 : 3≤p) (first : First p q)
    (hw : Candidate (p^2) W) : (p*q)^(p-1) ≤ W := by
  obtain ⟨r,⟨⟨hr,hne,hl,_⟩,rfl⟩,_⟩ := (candidate_iff_unique hp h3).mp hw
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left p (first.minimal r hr hne hl)) _

theorem first_prime_test {p q : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (first : First p q) :
    (∃ W, Candidate (p^2) W) ↔ (p*q)^(p-1) < 10^(p^2) := by
  constructor
  · rintro ⟨W,hw⟩
    exact (least_candidate hp h3 first hw).trans_lt hw.2.2.1
  · intro h
    exact (existence_iff hp h3).mpr ⟨q,first.prime,first.fresh,first.lower,h⟩

theorem minimum_if_exists {p q : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (first : First p q)
    (h : ∃ W, Candidate (p^2) W) :
    Candidate (p^2) ((p*q)^(p-1)) ∧ ∀ W, Candidate (p^2) W → (p*q)^(p-1) ≤ W :=
  ⟨candidate_of_window hp h3 ⟨first.prime,first.fresh,first.lower,(first_prime_test hp h3 first).mp h⟩,
    fun _ hw => least_candidate hp h3 first hw⟩

end SquareWindow
#print axioms SquareWindow.candidate_iff_unique
#print axioms SquareWindow.existence_iff
#print axioms SquareWindow.first_exists
#print axioms SquareWindow.least_candidate
#print axioms SquareWindow.first_prime_test
#print axioms SquareWindow.minimum_if_exists
