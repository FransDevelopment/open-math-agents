import Mathlib

namespace ThetaSieve

/-- The sieve retains the small primes themselves. -/
def survivors (v p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 v).filter fun n => n.Prime ∨ p ≤ n.minFac

def multipliers (v p : ℕ) : Finset ℕ :=
  (Finset.Icc p (v/p)).filter fun m => p ≤ m.minFac

private theorem mem_step {v p n : ℕ} :
    n ∈ survivors v p ↔ (2 ≤ n ∧ n ≤ v) ∧ (n.Prime ∨ p ≤ n.minFac) := by
  simp [survivors]

private theorem mem_mult {v p m : ℕ} :
    m ∈ multipliers v p ↔ (p ≤ m ∧ m ≤ v/p) ∧ p ≤ m.minFac := by
  simp [multipliers]

/-- At a prime sieve step, cross out p*m precisely for the specified multipliers. -/
theorem removed {v p : ℕ} (hp : p.Prime) :
    survivors v p \ survivors v (p+1) = (multipliers v p).image (p * ·) := by
  ext n
  rw [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨hin,hout⟩
    obtain ⟨hn,hr⟩ := mem_step.mp hin
    have hnpr : ¬n.Prime := fun h => hout (mem_step.mpr ⟨hn,Or.inl h⟩)
    have hmin : n.minFac = p := by
      have hlo := hr.resolve_left hnpr
      have hhi : ¬ p+1 ≤ n.minFac := fun h => hout (mem_step.mpr ⟨hn,Or.inr h⟩)
      omega
    have hd : p ∣ n := by simpa only [hmin] using Nat.minFac_dvd n
    have heq : p*(n/p) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
    have hnpos : 0 < n := by omega
    have hmp := Nat.minFac_le_div hnpos hnpr
    rw [hmin] at hmp
    have hdiv : (n/p).minFac ∣ n := calc
      _ ∣ p*(n/p) := dvd_mul_of_dvd_right (Nat.minFac_dvd (n/p)) p
      _ = n := heq
    have hmpr := Nat.minFac_prime (show n/p ≠ 1 by have := hp.two_le; omega)
    refine ⟨n/p,mem_mult.mpr ⟨⟨hmp,Nat.div_le_div_right hn.2⟩,?_⟩,heq⟩
    simpa only [hmin] using Nat.minFac_le_of_dvd hmpr.two_le hdiv
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨⟨hpm,hmv⟩,hmin⟩ := mem_mult.mp hm
    have hp2 := hp.two_le
    have hstrict : p < p*m := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) hp.pos
    have hprod : 2 ≤ p*m := by omega
    have hle : p*m ≤ v := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmv
    have hnot : ¬(p*m).Prime := by
      intro h
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right p m)
      omega
    have heq : (p*m).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right p m))
      apply (Nat.le_minFac.mpr ?_).resolve_left (by omega)
      intro r hr hdiv
      rcases hr.dvd_mul.mp hdiv with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).ge
      · exact hmin.trans (Nat.minFac_le_of_dvd hr.two_le h)
    exact ⟨mem_step.mpr ⟨⟨hprod,hle⟩,Or.inr heq.ge⟩,fun h =>
      (by have := (mem_step.mp h).2.resolve_left hnot; omega : False)⟩

theorem scale_count (s : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (s.image (p * ·)).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)

theorem scale_log_sum (s : Finset ℕ) {p : ℕ} (hp : 0 < p) (hs : ∀ m ∈ s, 0 < m) :
    ∑ n ∈ s.image (p * ·), Real.log (n:ℝ) =
      (s.card:ℝ)*Real.log p + ∑ m ∈ s, Real.log (m:ℝ) := by
  rw [Finset.sum_image]
  · calc
      _ = ∑ m ∈ s, (Real.log (p:ℝ) + Real.log (m:ℝ)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne') (by exact_mod_cast (hs m hm).ne')]
      _ = _ := by simp [Finset.sum_add_distrib]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h

/-- The exact pair of updates for the prime count and logarithmic prime sum. -/
theorem step_updates {v p : ℕ} (hp : p.Prime) :
    (survivors v p \ survivors v (p+1)).card = (multipliers v p).card ∧
    ∑ n ∈ survivors v p \ survivors v (p+1), Real.log (n:ℝ) =
      ((multipliers v p).card:ℝ)*Real.log p + ∑ m ∈ multipliers v p, Real.log (m:ℝ) := by
  rw [removed hp]
  exact ⟨scale_count _ hp.pos, scale_log_sum _ hp.pos
    (fun _ hm => hp.pos.trans_le (mem_mult.mp hm).1.1)⟩

/-- The multipliers are the survivors through ⌊v/p⌋ after omitting the prefix below p. -/
theorem multiplier_range {v p : ℕ} (hp : p.Prime) :
    multipliers v p = survivors (v/p) p \ survivors (p-1) p := by
  ext m
  rw [mem_mult, Finset.mem_sdiff, mem_step, mem_step]
  have hp2 := hp.two_le
  constructor
  · rintro ⟨⟨hpm,hmv⟩,hmin⟩
    exact ⟨⟨⟨by omega,hmv⟩,Or.inr hmin⟩,fun h => by have := h.1.2; omega⟩
  · rintro ⟨⟨⟨hm,hmv⟩,hr⟩,hn⟩
    have hpm : p ≤ m := by
      by_contra! h
      exact hn ⟨⟨hm,by omega⟩,hr⟩
    refine ⟨⟨hpm,hmv⟩,?_⟩
    rcases hr with h | h
    · simpa only [h.minFac_eq] using hpm
    · exact h

end ThetaSieve

#print axioms ThetaSieve.removed
#print axioms ThetaSieve.step_updates

#print axioms ThetaSieve.multiplier_range
