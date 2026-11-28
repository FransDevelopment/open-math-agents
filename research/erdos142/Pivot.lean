import Std

namespace Erdos142Finite

/-- A true entry is omitted from the progression-free set. Use positions 0,...,n-1. -/
def holes (missing : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => holes missing a n + (if missing (a+n) then 1 else 0)

def Hits (missing : Nat → Bool) (k n : Nat) : Prop :=
  ∀ a d, 0 < d → a + (k-1)*d < n → ∃ i < k, missing (a+i*d) = true

theorem holes_append (f : Nat → Bool) (a m n : Nat) :
    holes f a (m+n) = holes f a m + holes f (a+m) n := by
  induction n with
  | zero => simp [holes]
  | succ n ih =>
    change holes f a (m+n) + (if f (a+(m+n)) then 1 else 0) =
      holes f a m + (holes f (a+m) n + (if f ((a+m)+n) then 1 else 0))
    rw [ih, Nat.add_assoc a m n, Nat.add_assoc]

private theorem hole_in_block {f : Nat → Bool} {a i n : Nat}
    (hi : i < n) (hf : f (a+i) = true) : 1 ≤ holes f a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; simp [holes, hf]
    · have H := ih (by omega)
      simp only [holes]
      omega

theorem disjoint_blocks {f : Nat → Bool} {k N : Nat} (hk : 0 < k)
    (h : Hits f k N) (a t : Nat) (hend : a + t*k ≤ N) :
    t ≤ holes f a (t*k) := by
  induction t with
  | zero => simp [holes]
  | succ t ih =>
    rw [Nat.succ_mul] at hend ⊢
    have prev := ih (by omega)
    obtain ⟨i, hi, hf⟩ := h (a+t*k) 1 (by decide) (by simp; omega)
    simp only [Nat.mul_one] at hf
    have last := hole_in_block hi hf
    rw [holes_append]
    omega

/-- Remove a missing point at position j*k. Both remaining intervals tile by k-blocks. -/
theorem pivot_bound {f : Nat → Bool} {k t : Nat} (hk : 2 ≤ k)
    (ht : k-1 ≤ t) (h : Hits f k (t*k+1)) : t+1 ≤ holes f 0 (t*k+1) := by
  have hspan := Nat.mul_le_mul_right k ht
  obtain ⟨j, hj, hf⟩ := h 0 k (by omega) (by simpa using Nat.lt_succ_of_le hspan)
  simp only [Nat.zero_add] at hf
  have hjt : j ≤ t := by omega
  have partition : j*k + (t-j)*k = t*k := by rw [← Nat.add_mul, Nat.add_comm j, Nat.sub_add_cancel hjt]
  have left := disjoint_blocks (by omega : 0 < k) h 0 j (by omega)
  have right := disjoint_blocks (by omega : 0 < k) h (j*k+1) (t-j) (by omega)
  have decomp : t*k+1 = (j*k+1)+(t-j)*k := by omega
  rw [decomp, holes_append]
  simp only [Nat.zero_add, holes, hf, if_true]
  omega

/-- Computable form used for explicit witnesses, with the same endpoints as Hits. -/
def check (f : Nat → Bool) (k n : Nat) : Bool :=
  (List.range n).all fun a => (List.range (n+1)).all fun d =>
    decide (d = 0 ∨ n ≤ a+(k-1)*d) || (List.range k).any (fun i => f (a+i*d))

theorem hits_of_check {f : Nat → Bool} {k n : Nat} (hk : 2 ≤ k)
    (hc : check f k n = true) : Hits f k n := by
  intro a d hd hend
  have hdle : d ≤ (k-1)*d := by
    have := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
    simpa using this
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true] at hc
  exact (hc a (by omega) d (by omega)).resolve_left (by omega)

def periodicWitness (p : Nat) (i : Nat) : Bool := decide (i = 0 ∨ i % p = 1)

theorem exact_five : (∀ f, Hits f 5 21 → 5 ≤ holes f 0 21) ∧
    ∃ f, Hits f 5 21 ∧ holes f 0 21 = 5 := by
  constructor
  · intro f h; exact pivot_bound (k := 5) (t := 4) (by decide) (by decide) h
  · exact ⟨periodicWitness 5, hits_of_check (by decide) (by decide), by decide⟩

theorem exact_seven : (∀ f, Hits f 7 43 → 7 ≤ holes f 0 43) ∧
    ∃ f, Hits f 7 43 ∧ holes f 0 43 = 7 := by
  constructor
  · intro f h; exact pivot_bound (k := 7) (t := 6) (by decide) (by decide) h
  · exact ⟨periodicWitness 7, hits_of_check (by decide) (by decide), by decide⟩

#print axioms pivot_bound
#print axioms exact_five
#print axioms exact_seven

end Erdos142Finite
