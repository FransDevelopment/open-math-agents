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

open scoped ComplexOrder InnerProductSpace

/-- Equation (4.31) in the GNS representation of the deformation algebra.
The physical input is membership of each admissible relative S-matrix in the
unitary group. Both estimates required by `amplitude_error` are derived here. -/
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

/-- The eigenvalue of the frequency-weighted occupation operator in (4.32). -/
noncomputable def modeEnergy {N : ℕ} (n : Fin N → ℕ) : ℝ :=
  ∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) * n k

/-- Occupation is unrestricted even for a single retained mode. Thus the
generator in (4.32) has no uniform eigenvalue bound on these eigenstates. -/
theorem single_mode_energy_unbounded (B : ℝ) :
    ∃ n : Fin 1 → ℕ, B < modeEnergy n := by
  obtain ⟨j, hj⟩ := exists_nat_gt B
  refine ⟨fun _ => j, ?_⟩
  simpa [modeEnergy, Fin.sum_univ_one] using hj

/-- The finite radial-mode rotation of equation (4.32), on occupation amplitudes.
Index k has physical frequency k+1. Occupations themselves are unbounded. -/
noncomputable def rotateModes {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ) (n : Fin N → ℕ) : ℂ :=
  Complex.exp (((-t * modeEnergy n : ℝ) : ℂ) * Complex.I) * c n

theorem rotateModes_norm {N : ℕ} (t : ℝ) (c : (Fin N → ℕ) → ℂ) (n : Fin N → ℕ) :
    ‖rotateModes t c n‖ = ‖c n‖ := by
  simp [rotateModes, Complex.norm_exp]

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

namespace NullConeCuts.Graph

/-- Components in (t,v,x,y) at one point, using orthonormal transverse axes. -/
structure Components where
  t : ℝ
  v : ℝ
  x : ℝ
  y : ℝ

/-- The metric (B.1) in this frame. -/
def metric (F N Vx Vy : ℝ) (a b : Components) : ℝ :=
  -F*a.t*b.t - N*(a.t*b.v+a.v*b.t)
    + (a.x+Vx*a.t)*(b.x+Vx*b.t) + (a.y+Vy*a.t)*(b.y+Vy*b.t)

/-- The covector N d(v-b) of (B.8a), evaluated on a tangent vector. -/
def normal (N bt bx by' : ℝ) (a : Components) : ℝ :=
  N*(a.v-bt*a.t-bx*a.x-by'*a.y)

noncomputable def raised (F N Vx Vy bt bx by' : ℝ) : Components :=
  ⟨-1, F/N + bt - Vx*bx - Vy*by', Vx-N*bx, Vy-N*by'⟩

theorem metric_dual (F N Vx Vy bt bx by' : ℝ) (hN : N ≠ 0) (a : Components) :
    metric F N Vx Vy (raised F N Vx Vy bt bx by') a = normal N bt bx by' a := by
  simp only [metric, raised, normal]
  field_simp [hN]
  ring

/-- A graph motion keeps this normal null precisely for the velocity determined
by (B.8d). This concerns a null boundary, including one bounding a cap. -/
theorem null_iff_velocity (F N Vx Vy bt bx by' : ℝ) (hN : N ≠ 0) :
    normal N bt bx by' (raised F N Vx Vy bt bx by') = 0 ↔
    bt = Vx*bx + Vy*by' - F/(2*N) - N*(bx^2+by'^2)/2 := by
  have eval : normal N bt bx by' (raised F N Vx Vy bt bx by') =
      (2*N)*(bt - (Vx*bx + Vy*by' - F/(2*N) - N*(bx^2+by'^2)/2)) := by
    simp only [normal, raised]
    field_simp [hN]
    ring
  rw [eval, mul_eq_zero]
  simp [hN, sub_eq_zero]

/-- In the flat metric -2 dt dv + dx² + dy² the graph v=t fails the null test. -/
theorem flat_moving_graph :
    normal 1 1 0 0 (raised 0 1 0 0 1 0 0) = 2 := by norm_num [normal, raised]

end NullConeCuts.Graph
