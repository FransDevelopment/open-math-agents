import Mathlib

/-! One polarized mode on the contracting Einstein–Rosen cap. Units 8G=ℏ=1.
The metric constraints, canonical mass and Komar orientation are inputs from
the accompanying derivation. All Hamiltonian symbols below are restricted to
the entire two-dimensional mode phase space before quantization. -/
namespace ShrinkingBoundary
noncomputable section
open MeasureTheory

/-- Wronskian of the two mode traces. The derivative of the radial envelope
cancels even though the rim is moving. -/
theorem trace_wronskian (w dw c s : ℝ) (h : c^2+s^2=1) :
    (w*c)*(dw*s/4+w*c) - (w*s/4)*(dw*c-4*w*s) = w^2 := by
  linear_combination w^2 * h

theorem split_weight {cap escaped total : ℝ} (hc : 0 ≤ cap) (he : 0 ≤ escaped)
    (ht : 0 < total) (h : cap+escaped=total) :
    (Real.sqrt (cap/total))^2 + (Real.sqrt (escaped/total))^2 = 1 := by
  rw [Real.sq_sqrt (div_nonneg hc ht.le), Real.sq_sqrt (div_nonneg he ht.le)]
  field_simp
  linarith

/-- The centered frequency-four wavefunction, analytically continued from ℝ.
The coordinate operator is x+q₀, so the mean geometry has A=1, B=0. -/
def packet (n x : ℂ) := n * Complex.exp (-2*x^2)

theorem packet_mass : (∫ x : ℝ, (2 / Real.sqrt Real.pi)*Real.exp (-4*x^2)) = 1 := by
  rw [MeasureTheory.integral_const_mul,
    show (∫ x : ℝ, Real.exp (-4*x^2)) = Real.sqrt (Real.pi/4) from integral_gaussian 4,
    Real.sqrt_div Real.pi_pos.le, show Real.sqrt 4 = 2 by norm_num]
  field_simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]

theorem packet_derivative (n x : ℂ) : HasDerivAt (packet n) ((-4*x)*packet n x) x := by
  have hd := (((hasDerivAt_pow 2 x).const_mul (-2 : ℂ)).cexp).const_mul n
  convert hd using 1 <;> try rfl
  all_goals try norm_num [packet]
  all_goals ring

/-- Position-momentum quadrature aQ+cP in centered coordinates. -/
def quadrature (q a c : ℂ) (f : ℂ → ℂ) (x : ℂ) :=
  a*(x+q)*f x - Complex.I*c*deriv f x

def multiplier (q a c x : ℂ) := a*(x+q)+4*Complex.I*c*x

theorem quadrature_packet (q a c n x : ℂ) :
    quadrature q a c (packet n) x = multiplier q a c x * packet n x := by
  rw [quadrature, (packet_derivative n x).deriv]
  unfold multiplier
  ring

theorem quadrature_product (q a c d e n x : ℂ) :
    quadrature q a c (quadrature q d e (packet n)) x =
    (multiplier q a c x * multiplier q d e x - Complex.I*c*(d+4*Complex.I*e))*packet n x := by
  have hm : HasDerivAt (multiplier q d e) (d+4*Complex.I*e) x := by
    unfold multiplier
    convert (((hasDerivAt_id x).add_const q).const_mul d).add
      ((hasDerivAt_id x).const_mul (4*Complex.I*e)) using 1 <;> try rfl
    all_goals try norm_num
    all_goals ring
  have hf : quadrature q d e (packet n) = fun y => multiplier q d e y * packet n y :=
    funext (quadrature_packet q d e n)
  have hp : deriv (fun y => multiplier q d e y * packet n y) x = _ :=
    (hm.mul (packet_derivative n x)).deriv
  rw [hf, quadrature, hp]
  unfold multiplier
  ring

theorem unequal_time_commutator (q a c d e n x : ℂ) :
    quadrature q a c (quadrature q d e (packet n)) x -
    quadrature q d e (quadrature q a c (packet n)) x =
    Complex.I*(a*e-c*d)*packet n x := by
  rw [quadrature_product, quadrature_product]
  ring

/-- The coefficient of dφ∧dz in (3.50c), scaled by 16πG.
st and sr are the derivatives of σ; b is the rim radius. -/
theorem komar_rim (b st sr : ℝ) (hb : b ≠ 0) :
    b*((-(1/b)-2*st)-(-2*sr)) = -1-2*b*(st-sr) := by
  field_simp
  ring

def embedding (b l : ℝ) := 1-2*b*l-2*b^2*l^2

theorem embedding_symbol (b l : ℝ) :
    1+2*b*(-b*l^2-l) = embedding b l := by unfold embedding; ring

/-- Kη with K=2b and b'=−1. Each term is displayed in a specified endpoint
convention; this identity alone does not give the complete H_c. -/
theorem joint_balance (b l η : ℝ) :
    embedding b l + ((-2)*η + 2*b*(b*l^2+l)) = 1-2*η := by
  unfold embedding
  ring

def orderedEmbedding (b q a c : ℂ) (f : ℂ → ℂ) (x : ℂ) :=
  f x - 2*b*quadrature q a c f x -
    2*b^2*quadrature q a c (quadrature q a c f) x

theorem ordered_on_packet (b q a c n x : ℂ) :
    orderedEmbedding b q a c (packet n) x =
    (1-2*b*multiplier q a c x-2*b^2*
      ((multiplier q a c x)^2-Complex.I*c*(a+4*Complex.I*c)))*packet n x := by
  unfold orderedEmbedding
  rw [quadrature_packet, quadrature_product]
  ring

theorem initial_joint_on_packet (b q a n x : ℂ) :
    orderedEmbedding b q a 0 (packet n) x +
    (2*b*(b*(a*(x+q))^2+a*(x+q)))*packet n x = packet n x := by
  rw [ordered_on_packet]
  simp only [multiplier, mul_zero, zero_mul, add_zero, sub_zero]
  ring

/-- At the initial Dirichlet zero w=0, a₀=−w'/√D and c'₀=−2w'/√D.
The commutator coefficient has a strictly positive right derivative. -/
theorem commutator_slope (wp mass : ℝ) (hw : wp ≠ 0) (hm : 0 < mass) :
    0 < (-wp / Real.sqrt mass)*(-2*wp / Real.sqrt mass) := by
  have h : 0 < wp^2 / mass := div_pos (sq_pos_of_ne_zero hw) hm
  have hr := Real.sq_sqrt hm.le
  have hn := ne_of_gt (Real.sqrt_pos.2 hm)
  have eqn : (-wp / Real.sqrt mass)*(-2*wp / Real.sqrt mass) = 2*(wp^2/mass) := by
    calc
      _ = (2*wp^2) / (Real.sqrt mass)^2 := by field_simp
      _ = _ := by rw [hr]; ring
  rw [eqn]
  linarith

/-- Mode mass at a simple Dirichlet Bessel zero is D=2R²J₁²,
so a frequency-four coherent packet adds precisely 1/R² to the
second moment of the rim slope. Here j denotes J₁ at that zero. -/
theorem rim_variance (r j : ℝ) (hr : 0 < r) (hj : j ≠ 0) :
    ((4*j) / Real.sqrt (2*r^2*j^2))^2 / 8 = 1/r^2 := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem initial_expectation_shift (r l : ℝ) (hr : r ≠ 0) :
    1-2*r*l-2*r^2*(l^2+1/r^2) = embedding r l-2 := by
  unfold embedding
  field_simp
  ring

/-- A second Dirichlet mode at the initial cut enters through its position.
The divided outgoing wavefunction cannot be independent of the spectator
coordinate: the second centered difference is strictly negative. -/
theorem spectator_leakage (r l a : ℝ) (hr : r ≠ 0) (ha : a ≠ 0) :
    embedding r (l+a) + embedding r (l-a) - 2*embedding r l < 0 := by
  have h : embedding r (l+a) + embedding r (l-a) - 2*embedding r l =
      -4*r^2*a^2 := by unfold embedding; ring
  rw [h]
  nlinarith [mul_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero ha)]

/-- Each independent, vacuum-frequency Dirichlet mode contributes ω/(4R²)
to the variance of the unsmeared initial characteristic derivative. -/
theorem mode_variance (r j ω : ℝ) (hr : 0 < r) (hj : j ≠ 0) (hω : 0 < ω) :
    ((ω*j)/Real.sqrt (2*r^2*j^2))^2 / (2*ω) = ω/(4*r^2) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem cutoff_shift (r l : ℝ) (hr : r ≠ 0) (n : ℕ) (ω : ℕ → ℝ) :
    1-2*r*l-2*r^2*(l^2+(∑ j ∈ Finset.range n, ω j)/(4*r^2)) =
    embedding r l-(∑ j ∈ Finset.range n, ω j)/2 := by
  unfold embedding
  field_simp
  ring

theorem cutoff_growth (n : ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 4 ≤ ω j) :
    2*(n : ℝ) ≤ (∑ j ∈ Finset.range n, ω j)/2 := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => (4 : ℝ)) (g := ω) (fun i _ => hω i)
  simp at h
  linarith

end
end ShrinkingBoundary
