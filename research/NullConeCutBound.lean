import Mathlib

/-!
# Error from omitting intermediate states at finitely many cuts

An independent formalization of the norm estimate in equation (4.31) of
V. Chandrasekaran, arXiv:2611.34924v1. The full evolution and the state
truncation are assumed nonexpansive. Unitaries and orthogonal projections
satisfy these hypotheses. A final uncut evolution is allowed by taking the
last truncation to be the identity.
-/

namespace NullConeCuts

theorem state_error {E : Type*} [NormedAddCommGroup E]
    (U P : ℕ → E → E) (x y : ℕ → E)
    (hU : ∀ k a b, ‖U k a - U k b‖ ≤ ‖a - b‖)
    (hP : ∀ k a b, ‖P k a - P k b‖ ≤ ‖a - b‖)
    (h0 : x 0 = y 0)
    (hx : ∀ k, x (k + 1) = U k (x k))
    (hy : ∀ k, y (k + 1) = P k (U k (y k))) (m : ℕ) :
    ‖x m - y m‖ ≤ ∑ k ∈ Finset.range m, ‖x (k + 1) - P k (x (k + 1))‖ := by
  induction m with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ‖x (k + 1) - P k (x (k + 1))‖ + ‖P k (x (k + 1)) - y (k + 1)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (x (k+1)) (P k (x (k+1))) (y (k+1))
      _ ≤ ‖x (k+1) - P k (x (k+1))‖ + (∑ i ∈ Finset.range k, ‖x (i+1) - P i (x (i+1))‖) := by
        refine add_le_add le_rfl ?_
        rw [hx k, hy k]
        exact ((hP k _ _).trans (hU k _ _)).trans ih
      _ = _ := add_comm _ _

open scoped InnerProductSpace in
theorem amplitude_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U P : ℕ → E → E) (x y : ℕ → E) (φ : E)
    (hU : ∀ k a b, ‖U k a - U k b‖ ≤ ‖a - b‖)
    (hP : ∀ k a b, ‖P k a - P k b‖ ≤ ‖a - b‖)
    (h0 : x 0 = y 0)
    (hx : ∀ k, x (k + 1) = U k (x k))
    (hy : ∀ k, y (k + 1) = P k (U k (y k))) (m : ℕ) :
    ‖⟪φ, x m⟫_ℂ - ⟪φ, y m⟫_ℂ‖ ≤
      ‖φ‖ * ∑ k ∈ Finset.range m, ‖x (k + 1) - P k (x (k + 1))‖ := by
  rw [← inner_sub_right]
  exact (norm_inner_le_norm (𝕜 := ℂ) φ (x m - y m)).trans
    (mul_le_mul_of_nonneg_left (state_error U P x y hU hP h0 hx hy m) (norm_nonneg _))

end NullConeCuts
