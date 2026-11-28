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

namespace NullConeCuts

/-- Equation (4.31) in the GNS representation of the deformation algebra.
The physical input is membership of each admissible relative S-matrix in the
unitary group. Both estimates required by `amplitude_error` are derived here. -/
open scoped InnerProductSpace in
theorem gns_cut_error {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (S : ℕ → unitary A) (K : ℕ → Submodule ℂ ω.GNS)
    [∀ k, (K k).HasOrthogonalProjection] (x y : ℕ → ω.GNS) (φ : ω.GNS)
    (h0 : x 0 = y 0)
    (hx : ∀ k, x (k+1) = ω.gnsStarAlgHom (S k : A) (x k))
    (hy : ∀ k, y (k+1) = (K k).starProjection (ω.gnsStarAlgHom (S k : A) (y k)))
    (m : ℕ) :
    ‖⟪φ, x m⟫_ℂ - ⟪φ, y m⟫_ℂ‖ ≤
      ‖φ‖ * ∑ k ∈ Finset.range m, ‖x (k+1) - (K k).starProjection (x (k+1))‖ := by
  apply amplitude_error (fun k => ω.gnsStarAlgHom (S k : A))
    (fun k => (K k).starProjection) x y φ _ _ h0 hx hy m
  · intro k a b
    rw [← map_sub]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem ω.gnsStarAlgHom (S k).property) (a-b)).le
  · intro k a b
    rw [← map_sub]
    exact (K k).norm_starProjection_apply_le _

/-- The finite radial-mode rotation of equation (4.32), on occupation amplitudes.
Index k has physical frequency k+1. Occupations themselves are unbounded. -/
noncomputable def rotateModes {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ) (n : Fin N → ℕ) : ℂ :=
  Complex.exp (((-t * ∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) * n k : ℝ) : ℂ) * Complex.I) * c n

theorem rotateModes_norm {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ) (n : Fin N → ℕ) :
    ‖rotateModes t c n‖ = ‖c n‖ := by
  simp [rotateModes, norm_mul, Complex.norm_exp]

theorem rotateModes_inverse {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ) :
    rotateModes (-t) (rotateModes t c) = c := by
  funext n
  simp only [rotateModes, neg_neg, neg_mul, Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]
  simp

theorem rotateModes_mass {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ)
    (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    Summable (fun n => ‖rotateModes t c n‖ ^ 2) ∧
      (∑' n, ‖rotateModes t c n‖ ^ 2) = ∑' n, ‖c n‖ ^ 2 := by
  simpa only [rotateModes_norm] using And.intro hc (Eq.refl (∑' n, ‖c n‖ ^ 2))

end NullConeCuts
