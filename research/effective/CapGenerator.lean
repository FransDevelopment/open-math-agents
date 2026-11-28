import Mathlib

namespace CapGenerator

/-- Universal CCR polynomial identity. The doubled charge is 3-U², U=1+2bL. -/
theorem charge_comm {A : Type*} [Ring A] (u v k : A)
    (h : u*v-v*u=k) (hu : k*u=u*k) (hv : k*v=v*k) :
    (3-u^2)*(3-v^2)-(3-v^2)*(3-u^2) =
      k*(u*v+v*u)+k*(u*v+v*u) := by
  have h1 : u*v^2-v^2*u = k*v+k*v := calc
    _ = (u*v-v*u)*v+v*(u*v-v*u) := by noncomm_ring
    _ = _ := by rw [h, ← hv]
  calc
    _ = u*(u*v^2-v^2*u)+(u*v^2-v^2*u)*u := by noncomm_ring
    _ = (u*k)*v+(u*k)*v+k*(v*u)+k*(v*u) := by rw [h1]; noncomm_ring
    _ = _ := by rw [← hu]; noncomm_ring

/-- For two linear combinations the commutator acquires their determinant. -/
theorem linear_comm {A : Type*} [Ring A] [Algebra ℂ A] (q p : A) (a b c d : ℂ) :
    (a • q+b • p)*(c • q+d • p)-(c • q+d • p)*(a • q+b • p) =
      (a*d-b*c) • (q*p-p*q) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, sub_smul, smul_sub]
  module

/-- Initial-cut commutator determinant. w and v are the pulled-back w(R-t)
and radial derivative w'(R-t), and cs,sn are cos(ωt),sin(ωt). -/
theorem determinant_rate (a D ω v' : ℝ) (hD : D ≠ 0) (hω : ω ≠ 0)
    (w v cs sn : ℝ → ℝ) (hw : HasDerivAt w (-a) 0) (hv : HasDerivAt v v' 0)
    (hc : HasDerivAt cs 0 0) (hs : HasDerivAt sn ω 0)
    (hw0 : w 0=0) (hv0 : v 0=a) (hc0 : cs 0=1) (hs0 : sn 0=0) :
    HasDerivAt (fun t => (-a/D)*(w t*cs t-(v t/ω)*sn t)) (2*a^2/D) 0 := by
  convert (((hw.mul hc).sub ((hv.div_const ω).mul hs)).const_mul (-a/D)) using 1
  simp only [hw0,hv0,hc0,hs0]
  field_simp
  <;> ring

/-- In the displaced oscillator, the real short-time commutator coefficient
is 4b₀bₜ δ(t) times the symmetrized moment of U₀ and Uₜ. -/
theorem expectation_rate (R rate moment : ℝ) (b δ symU : ℝ → ℝ) (db dU : ℝ)
    (hb : HasDerivAt b db 0) (hδ : HasDerivAt δ rate 0) (hU : HasDerivAt symU dU 0)
    (hb0 : b 0=R) (hδ0 : δ 0=0) (hU0 : symU 0=moment) :
    HasDerivAt (fun t => 4*R*b t*δ t*symU t) (4*R^2*rate*moment) 0 := by
  convert (((hb.const_mul (4*R)).mul hδ).mul hU) using 1
  rw [hb0,hδ0,hU0]
  ring

/-- Insert D=2R²J₁² and w'(R)=-ωJ₁, including the coherent displacement m. -/
theorem normalized_rate (R ω j m : ℝ) (hR : R ≠ 0) (hj : j ≠ 0) (hω : ω ≠ 0) :
    4*R^2 * (2*(-ω*j)^2/(2*R^2*j^2)) *
      ((1+2*R*m)^2 + 4*R^2*((-ω*j)^2/(2*(2*R^2*j^2)*ω))) =
      4*ω^2*((1+2*R*m)^2+ω) := by
  field_simp
  <;> ring

theorem displaced_rate_pos (R ω m : ℝ) (hω : 0 < ω) :
    0 < 4*ω^2*((1+2*R*m)^2+ω) := by positivity

theorem vacuum_four : (4:ℝ)*4^2*((1+0)^2+4)=320 := by norm_num

/-- The initial embedding term is a polynomial in position. -/
theorem initial_charge_position {A : Type*} [Ring A] (u : A) :
    (3-u^2)*u-u*(3-u^2)=0 := by noncomm_ring

/-- Twice the instantaneous oscillator Hamiltonian is p² plus a commuting
position potential. Its commutator gives the missing position velocity. -/
theorem oscillator_position {A : Type*} [Ring A] (p q k v : A)
    (h : q*p-p*q=k) (hk : k*p=p*k) (hv : v*q=q*v) :
    (p^2+v)*q-q*(p^2+v) = -(k*p+k*p) := by
  calc
    _ = -(p*(q*p-p*q)+(q*p-p*q)*p)+(v*q-q*v) := by noncomm_ring
    _ = _ := by rw [h, ← hk, hv]; noncomm_ring

end CapGenerator

#print axioms CapGenerator.charge_comm
#print axioms CapGenerator.linear_comm
#print axioms CapGenerator.determinant_rate
#print axioms CapGenerator.expectation_rate
#print axioms CapGenerator.normalized_rate
#print axioms CapGenerator.displaced_rate_pos
#print axioms CapGenerator.vacuum_four
#print axioms CapGenerator.initial_charge_position

#print axioms CapGenerator.oscillator_position
