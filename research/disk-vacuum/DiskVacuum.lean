import Mathlib

namespace DiskVacuum
open Filter
open scoped Topology

/-- Uniformly nonexpansive maps need only be tested on a dense set. -/
theorem dense_contractions {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (A : ℕ → E → F) (U : E → F) (s : Set E) (hd : Dense s)
    (hA : ∀ n x y, dist (A n x) (A n y) ≤ dist x y)
    (hU : ∀ x y, dist (U x) (U y) ≤ dist x y)
    (h : ∀ x ∈ s, Tendsto (fun n => A n x) atTop (𝓝 (U x))) :
    ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (U x)) := by
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hd x) (ε/3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 (h y hy) (ε/3) (by linarith)] with n hn
  have hu := hU y x
  rw [dist_comm y x] at hu
  linarith [hA n x y, dist_triangle (A n x) (A n y) (U x),
    dist_triangle (A n y) (U y) (U x)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The orbit itself need not be dense; its finite linear combinations
suffice for a sequence of linear contractions. -/
theorem dense_orbit_span {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℕ → E →L[ℂ] F) (U : E →L[ℂ] F) (s : Set E)
    (hd : Dense (Submodule.span ℂ s : Set E))
    (hA : ∀ n x y, dist (A n x) (A n y) ≤ dist x y)
    (hU : ∀ x y, dist (U x) (U y) ≤ dist x y)
    (h : ∀ x ∈ s, Tendsto (fun n => A n x) atTop (𝓝 (U x))) :
    ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (U x)) := by
  apply dense_contractions (fun n x => A n x) (fun x => U x) _ hd hA hU
  intro x hx
  refine Submodule.span_induction (p := fun x _ => Tendsto (fun n => A n x) atTop (𝓝 (U x)))
    h ?_ ?_ ?_ hx
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:F)) atTop (𝓝 0))
  · intro x y _ _ hx hy
    simpa using hx.add hy
  · intro c x _ hx
    simpa using hx.const_smul c

/-- For a contraction image with target of full norm, the mixed real
matrix element alone suffices. No convergence in norm is assumed. -/
theorem mixed_to_vector (x : ℕ → E) (y : E)
    (hb : ∀ n, ‖x n‖ ≤ ‖y‖)
    (hm : Tendsto (fun n => RCLike.re (inner ℂ (x n) y)) atTop (𝓝 (‖y‖^2))) :
    Tendsto x atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : ‖y‖^2-ε^2/2 < ‖y‖^2 := by nlinarith [sq_pos_of_pos hε]
  filter_upwards [hm.eventually_const_lt he] with n hn
  rw [dist_eq_norm]
  by_contra! hg
  have hsq := mul_self_le_mul_self hε.le hg
  have hsmall := mul_self_le_mul_self (norm_nonneg (x n)) (hb n)
  have hid : ‖x n-y‖^2 = ‖x n‖^2 - 2*RCLike.re (inner ℂ (x n) y)+‖y‖^2 := by
    rw [@norm_sub_sq ℂ]
  nlinarith only [hsq, hsmall, hn, hid]

/-- Approximate covariance transports the single vacuum test to each orbit
vector. V x denotes the output-side operator for the orbit vector x. -/
theorem vacuum_and_covariance (A : ℕ → E →L[ℂ] E) (U : E →L[ℂ] E) (Ω : E)
    (s : Set E) (hd : Dense (Submodule.span ℂ s : Set E)) (V : E → E →L[ℂ] E)
    (hA : ∀ n x y, dist (A n x) (A n y) ≤ dist x y)
    (hU : ∀ x y, dist (U x) (U y) ≤ dist x y)
    (hb : ∀ n, ‖A n Ω‖ ≤ ‖U Ω‖)
    (hm : Tendsto (fun n => RCLike.re (inner ℂ (A n Ω) (U Ω))) atTop (𝓝 (‖U Ω‖^2)))
    (ht : ∀ x ∈ s, U x = V x (U Ω))
    (hcov : ∀ x ∈ s, Tendsto (fun n => A n x - V x (A n Ω)) atTop (𝓝 0)) :
    ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (U x)) := by
  have hv := mixed_to_vector (fun n => A n Ω) (U Ω) hb hm
  apply dense_orbit_span A U s hd hA hU
  intro x hx
  have htrans := (V x).continuous.continuousAt.tendsto.comp hv
  have h := (hcov x hx).add htrans
  simpa [Function.comp_def, ht x hx] using h

/-- A unit-ball vector gives a nonexpansive output probe. -/
theorem probe_nonexpansive (v : E) (hv : ‖v‖ ≤ 1) (a b : E) :
    dist (innerSL ℂ v a) (innerSL ℂ v b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, innerSL_apply_apply]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)

/-- Two-sided scalar amplitudes on independently total probe sets imply
strong convergence to the nominated isometry. Only unit-ball input probes
are needed. No insertion of an inverse target evolution is assumed. -/
theorem two_probe_amplitudes {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℕ → E →L[ℂ] F) (U : E →L[ℂ] F) (s : Set E) (t : Set F) (hd : Dense (Submodule.span ℂ s : Set E))
    (ht : Dense (Submodule.span ℂ t : Set F))
    (hA : ∀ n x y, dist (A n x) (A n y) ≤ dist x y)
    (hU : ∀ x y, dist (U x) (U y) ≤ dist x y)
    (hb : ∀ x ∈ s, ∀ n, ‖A n x‖ ≤ ‖U x‖) (hu : ∀ x ∈ s, ‖U x‖ ≤ 1)
    (hp : ∀ x ∈ s, ∀ y ∈ t, Tendsto (fun n => inner ℂ (A n x) y) atTop
      (𝓝 (inner ℂ (U x) y))) :
    ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (U x)) := by
  apply dense_orbit_span A U s hd hA hU
  intro x hx
  have h := dense_orbit_span (fun n => innerSL ℂ (A n x)) (innerSL ℂ (U x)) t ht
    (fun n => probe_nonexpansive _ ((hb x hx n).trans (hu x hx)))
    (probe_nonexpansive _ (hu x hx)) (hp x hx) (U x)
  apply mixed_to_vector _ _ (hb x hx)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun n => RCLike.re (inner ℂ (A n x) (U x))) atTop
    (𝓝 (RCLike.re (inner ℂ (U x) (U x)))) at hre
  rw [inner_self_eq_norm_sq] at hre
  exact hre

/-- Scaling the two probe displacements by integers produces geometric
Vandermonde nodes. Strict growth of their moduli separates the nodes. -/
theorem geometric_det (q : ℂ) (hq : 1 < ‖q‖) (d : ℕ) :
    (Matrix.vandermonde (fun j : Fin (d+1) => q^(j:ℕ))).det ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.2
  intro i j hij
  have hm : StrictMono (fun k : ℕ => ‖q‖^k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    change ‖q‖^k < ‖q‖^(k+1)
    rw [pow_succ]
    nlinarith only [mul_pos (pow_pos (lt_trans zero_lt_one hq) k) (sub_pos.mpr hq)]
  apply Fin.ext
  apply hm.injective
  simpa only [norm_pow] using congrArg (fun a : ℂ => ‖a‖) hij

/-- Any (d+1)-probe kernel factoring through d intermediate coordinates
has zero determinant, even when its factors depend on the cutoff. -/
theorem factored_det_zero (d : ℕ) (A : Matrix (Fin (d+1)) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin (d+1)) ℂ) : (A*B).det = 0 := by
  by_contra hn
  have hfull : (A*B).rank = d+1 := by simpa using Matrix.rank_of_det_ne_zero hn
  have hlow : (A*B).rank ≤ d := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  omega

/-- Determinant continuity rules out even entrywise approximation of the
calibrated kernel through a fixed d-dimensional intermediate Hilbert space. -/
theorem no_fixed_dim_limit (q : ℂ) (hq : 1 < ‖q‖) (d : ℕ)
    (A : ℕ → Matrix (Fin (d+1)) (Fin d) ℂ) (B : ℕ → Matrix (Fin d) (Fin (d+1)) ℂ) :
    ¬ ∀ i j, Tendsto (fun n => (A n * B n) i j) atTop
      (𝓝 (Matrix.vandermonde (fun k : Fin (d+1) => q^(k:ℕ)) i j)) := by
  intro entry
  let K := Matrix.vandermonde (fun k : Fin (d+1) => q^(k:ℕ))
  have hm : Tendsto (fun n => A n*B n) atTop (𝓝 K) :=
    tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => entry i j))
  have hc : Continuous (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℂ => M.det) :=
    continuous_id.matrix_det
  have hd : Tendsto (fun n => (A n * B n).det) atTop (𝓝 K.det) := hc.continuousAt.tendsto.comp hm
  have hz : Tendsto (fun n => (A n * B n).det) atTop (𝓝 0) := by
    simpa only [factored_det_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  exact geometric_det q hq d (tendsto_nhds_unique hd hz)

/-- The axis term in the completed square of the cylindrical
Raychaudhuri density uses the positive radial coordinate. -/
theorem raychaudhuri_density (r s : ℝ) (hr : 0 < r) :
    (r/2)*(2*s-1/r)^2 = 2*r*s^2-2*s+1/(2*r) := by
  field_simp [hr.ne']
  <;> ring

end DiskVacuum
#print axioms DiskVacuum.dense_contractions
#print axioms DiskVacuum.dense_orbit_span
#print axioms DiskVacuum.mixed_to_vector
#print axioms DiskVacuum.vacuum_and_covariance
#print axioms DiskVacuum.probe_nonexpansive
#print axioms DiskVacuum.two_probe_amplitudes
#print axioms DiskVacuum.geometric_det
#print axioms DiskVacuum.factored_det_zero
#print axioms DiskVacuum.no_fixed_dim_limit
#print axioms DiskVacuum.raychaudhuri_density
