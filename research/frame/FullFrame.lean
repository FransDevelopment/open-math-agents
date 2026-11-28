import Mathlib

namespace FullFrame
open Filter
open scoped Topology BigOperators

/-- Subtract the original-disk action, integrate its exterior wave
density by parts, and substitute the swept energy balance. -/
theorem action_difference (T H0 C bh2 ih2 ih iweighted : ℝ)
    (exterior corner : ℝ) (he : exterior = 2*C-bh2-ih2)
    (hc : corner = T*H0-4*iweighted-2*ih) :
    corner-exterior = T*H0-2*C+bh2+ih2-4*iweighted-2*ih := by linarith

/-- Evaluation on all data variations and on one time direction
determines an extended one-form, including the embedding contribution. -/
theorem cartan_all_directions {V : Type*} [AddCommGroup V] [Module ℝ V]
    (cap ref dF : (ℝ × V) →ₗ[ℝ] ℝ)
    (space : ∀ v, cap (0,v) = ref (0,v)+dF (0,v))
    (time : cap (1,0) = ref (1,0)+dF (1,0)) :
    ∀ v, cap v = ref v + dF v := by
  rintro ⟨t,v⟩
  have hd : (t,v) = t • ((1,0) : ℝ × V) + (0,v) := by simp
  rw [hd, map_add, map_smul, map_add, map_smul, map_add, map_smul, time, space]
  simp only [smul_eq_mul]
  ring

/-- In equal-time Darboux data the entire dt coefficient is fixed.
Removing the same connection primitive recovers the oscillator clock. -/
theorem canonical_generator (capTime Hwave dotF Hcanonical : ℝ)
    (hform : capTime = -Hwave+dotF) (hrecipe : Hcanonical = -capTime+dotF) :
    Hcanonical=Hwave := by linarith

/-- At trace zero a compact interior velocity tests the momentum part of F. -/
theorem no_position_multiplier (T normSq bracket : ℝ) (hT : 0<T) (hn : 0<normSq)
    (h : bracket=T*normSq) : bracket ≠ 0 := by rw [h]; positivity

/-- Vertical connection covariance is just the product rule, before
identifying either polarized section with its configuration wavefunction. -/
theorem connection_gauge (phase field deriv dF theta : ℂ) :
    (Complex.I*dF*phase*field+phase*deriv) -
      Complex.I*(theta+dF)*(phase*field) =
        phase*(deriv-Complex.I*theta*field) := by ring

/-- Transporting the embedding and the propagator by the same frame
implements exact compatibility for the full finite-cutoff dynamics. -/
theorem dressed_evolution {X Y : Type*} (j : X → Y) (U : X → X) (V : Y → Y)
    (inter : ∀ x, V (j x) = j (U x))
    (Xi Xf : X ≃ X) (Yi Yf : Y ≃ Y) (x : X) :
    Yf (V (Yi.symm (Yi (j (Xi.symm x))))) =
      Yf (j (Xf.symm (Xf (U (Xi.symm x))))) := by simp [inter]

/-- A common frame preserves the omitted norm when both the incoming
vector and its projected component are transported. -/
theorem transported_projector {E : Type*} [PseudoMetricSpace E] (D : E → E)
    (hD : Isometry D) (P P' : E → E) (hP : ∀ v, P' (D v)=D (P v)) (v : E) :
    dist (D v) (P' (D v)) = dist v (P v) := by rw [hP, hD.dist_eq]

/-- At any fixed positive energy gap the omitted occupation probability is
controlled by the expectation of the positive conserved joint energy. -/
theorem energy_tail {ι : Type*} (s : Finset ι) (w E reject : ι → ℝ) (gap : ℝ)
    (hg : 0<gap) (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, gap*reject i ≤ E i) :
    (∑ i ∈ s, w i*reject i) ≤ (∑ i ∈ s, w i*E i)/gap := by
  apply (le_div_iff₀ hg).2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have H := mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  nlinarith only [H]

/-- In a chain with one transported conserved spectral cut, every
intermediate application collapses to the one transported projection. -/
theorem collapse_cuts {X : Type*} (P U : ℕ → X → X) (x y : ℕ → X)
    (hid : ∀ n v, P n (P n v) = P n v)
    (hU : ∀ n v, U n (P n v) = P (n+1) (U n v))
    (hx : ∀ n, x (n+1) = U n (x n))
    (hy : ∀ n, y (n+1) = P (n+1) (U n (y n)))
    (hi : y 0 = P 0 (x 0)) (m : ℕ) : y m = P m (x m) := by
  induction m with
  | zero => exact hi
  | succ n ih => rw [hy, ih, hU, hid, hx]

/-- Control on finite-dimensional blocks plus uniform tail tightness
implies strong convergence on the tested vector. -/
theorem blocks_and_tails {E : Type*} [NormedAddCommGroup E]
    (P : ℕ → E → E) (u : ℕ → E) (v : E)
    (hblock : ∀ k, Tendsto (fun n => P k (u n)) atTop (𝓝 (P k v)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ k, ‖v-P k v‖ < ε ∧
        ∀ᶠ n in atTop, ‖u n-P k (u n)‖ < ε) : Tendsto u atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨k,hv,hu⟩ := htail (ε/3) (by linarith)
  have hb := Metric.tendsto_nhds.1 (hblock k) (ε/3) (by linarith)
  filter_upwards [hu,hb] with n hn hm
  have h1 := dist_triangle (u n) (P k (u n)) v
  have h2 := dist_triangle (P k (u n)) (P k v) v
  rw [dist_comm (P k v) v] at h2
  simp only [dist_eq_norm] at h1 h2 hm ⊢
  linarith

end FullFrame
#print axioms FullFrame.action_difference
#print axioms FullFrame.cartan_all_directions
#print axioms FullFrame.canonical_generator
#print axioms FullFrame.no_position_multiplier
#print axioms FullFrame.connection_gauge
#print axioms FullFrame.dressed_evolution
#print axioms FullFrame.transported_projector
#print axioms FullFrame.energy_tail
#print axioms FullFrame.collapse_cuts
#print axioms FullFrame.blocks_and_tails
