import Mathlib

namespace CapRepresentation
open Filter
open scoped Topology

/-- If unit vectors in the two exchange orders converge, the exchange
scalar itself converges. The two candidate limits need not be specified
as products of unitaries for this inference. -/
theorem exchange_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ℕ → E) (z : ℕ → ℂ) (a b : E)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hunit : ∀ n, ‖y n‖ = 1) (hxy : ∀ n, x n = z n • y n) :
    Tendsto z atTop (𝓝 (inner ℂ b a)) := by
  have hid : (fun n => inner ℂ (y n) (x n)) = z := by
    funext n
    rw [hxy n, inner_smul_right, inner_self_eq_norm_sq_to_K, hunit n]
    simp
  rw [← hid]
  exact hy.inner hx

/-- Diagonal squeezing by the positive width ratio s has opposite
effects on the real and imaginary parts of the Weyl parameter. -/
theorem squeezed_norm (u v s : ℝ) :
    Complex.normSq ⟨u/s,s*v⟩ = u^2/s^2 + s^2*v^2 := by
  change (u/s)*(u/s)+(s*v)*(s*v) = _
  rw [← div_pow]
  ring

end CapRepresentation
#print axioms CapRepresentation.exchange_limit
#print axioms CapRepresentation.squeezed_norm
