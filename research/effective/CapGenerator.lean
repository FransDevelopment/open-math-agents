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
    sub_smul, smul_sub]
  module

/-- Initial-cut commutator determinant. w and v are the pulled-back w(R-t)
and radial derivative w'(R-t), and cs,sn are cos(ωt),sin(ωt). -/
theorem determinant_rate (a D ω v' : ℝ) (hD : D ≠ 0) (hω : ω ≠ 0)
    (w v cs sn : ℝ → ℝ) (hw : HasDerivAt w (-a) 0) (hv : HasDerivAt v v' 0)
    (hc : HasDerivAt cs 0 0) (hs : HasDerivAt sn ω 0)
    (hw0 : w 0=0) (hv0 : v 0=a) (hc0 : cs 0=1) (hs0 : sn 0=0) :
    HasDerivAt (fun t => (-a/D)*(w t*cs t-(v t/ω)*sn t)) (2*a^2/D) 0 := by
  have hcoeff : (-a/D)*((-a*cs 0+w 0*0) - ((v'/ω)*sn 0+(v 0/ω)*ω)) = 2*a^2/D := by
    rw [hw0, hv0, hc0, hs0]
    field_simp
    ring
  rw [← hcoeff]
  exact (((hw.mul hc).sub ((hv.div_const ω).mul hs)).const_mul (-a/D))

/-- In the displaced oscillator, the real short-time commutator coefficient
is 4b₀bₜ δ(t) times the symmetrized moment of U₀ and Uₜ. -/
theorem expectation_rate (R rate moment : ℝ) (b δ symU : ℝ → ℝ) (db dU : ℝ)
    (hb : HasDerivAt b db 0) (hδ : HasDerivAt δ rate 0) (hU : HasDerivAt symU dU 0)
    (hb0 : b 0=R) (hδ0 : δ 0=0) (hU0 : symU 0=moment) :
    HasDerivAt (fun t => 4*R*b t*δ t*symU t) (4*R^2*rate*moment) 0 := by
  have hcoeff : ((4*R*db)*δ 0+(4*R*b 0)*rate)*symU 0 +
      ((4*R*b 0)*δ 0)*dU = 4*R^2*rate*moment := by
    rw [hb0, hδ0, hU0]
    ring
  rw [← hcoeff]
  exact (((hb.const_mul (4*R)).mul hδ).mul hU)

/-- Insert D=2R²J₁² and w'(R)=-ωJ₁, including the coherent displacement m. -/
theorem normalized_rate (R ω j m : ℝ) (hR : R ≠ 0) (hj : j ≠ 0) (hω : ω ≠ 0) :
    4*R^2 * (2*(-ω*j)^2/(2*R^2*j^2)) *
      ((1+2*R*m)^2 + 4*R^2*((-ω*j)^2/(2*(2*R^2*j^2)*ω))) =
      4*ω^2*((1+2*R*m)^2+ω) := by
  field_simp
  ring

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

/-- Independent mode commutators and covariances add before taking the square
of the rim observable. Both normalized sums simplify exactly at finite cutoff. -/
theorem cutoff_rate {ι : Type*} (s : Finset ι) (R u : ℝ) (ω j : ι → ℝ)
    (hR : R ≠ 0) (hω : ∀ i ∈ s, ω i ≠ 0) (hj : ∀ i ∈ s, j i ≠ 0) :
    4*R^2*(∑ i ∈ s, 2*(-ω i*j i)^2/(2*R^2*(j i)^2)) *
      (u^2 + 4*R^2*(∑ i ∈ s, (-ω i*j i)^2/(2*(2*R^2*(j i)^2)*ω i))) =
      4*(∑ i ∈ s, (ω i)^2)*(u^2+∑ i ∈ s, ω i) := by
  have h1 : R^2*(∑ i ∈ s, 2*(-ω i*j i)^2/(2*R^2*(j i)^2)) =
      ∑ i ∈ s, (ω i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    field_simp [hR, hj i hi]
  have h2 : 4*R^2*(∑ i ∈ s, (-ω i*j i)^2/(2*(2*R^2*(j i)^2)*ω i)) =
      ∑ i ∈ s, ω i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    field_simp [hR, hj i hi, hω i hi]
    ring
  rw [h2, mul_assoc 4, h1]

open intervalIntegral
open MeasureTheory (volume)

private theorem ordered_inner (Γ u : ℝ) :
    (∫ v in (0:ℝ)..u, Γ*(v-u)) = (-Γ/2)*u^2 := by
  have split : (∫ v in (0:ℝ)..u, v-u) =
      (∫ v in (0:ℝ)..u, v) - (∫ _v in (0:ℝ)..u, u) :=
    intervalIntegral.integral_sub (f := fun v : ℝ => v) (g := fun _ : ℝ => u)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  rw [integral_const_mul, split, integral_id, integral_const]
  simp only [zero_pow (by decide : (2:ℕ)≠0), sub_zero, smul_eq_mul]
  ring

private theorem ordered_outer (Γ t : ℝ) :
    (∫ u in (0:ℝ)..t, (-Γ/2)*u^2) = -Γ*t^3/6 := by
  rw [integral_const_mul, integral_pow]
  norm_num
  ring

/-- Imaginary coefficient of the ordered second Dyson term minus the ordinary
exponential's second term for the linear commutator expectation Γ(v-u). -/
theorem dyson_cubic (Γ t : ℝ) :
    (-1/2:ℝ)*(∫ u in (0:ℝ)..t, ∫ v in (0:ℝ)..u, Γ*(v-u)) = Γ*t^3/12 := by
  simp_rw [ordered_inner]
  rw [ordered_outer]
  ring

/-- Uniform quadratic error on the time triangle gives a quartic error,
including the one-half from the second-order commutator difference. -/
theorem dyson_cubic_error (g : ℝ → ℝ → ℝ) (Γ C t : ℝ) (ht : 0 ≤ t)
    (hg : ∀ u, IntervalIntegrable (g u) volume 0 u)
    (hG : IntervalIntegrable (fun u => ∫ v in (0:ℝ)..u, g u v) volume 0 t)
    (herr : ∀ u v, 0 ≤ v → v ≤ u → u ≤ t → |g u v-Γ*(v-u)| ≤ C*t^2) :
    |(-1/2:ℝ)*(∫ u in (0:ℝ)..t, ∫ v in (0:ℝ)..u, g u v) - Γ*t^3/12| ≤ C*t^4/4 := by
  let r : ℝ → ℝ := fun u => (∫ v in (0:ℝ)..u, g u v) - (-Γ/2)*u^2
  have hpoly : Continuous (fun u : ℝ => (-Γ/2)*u^2) := by fun_prop
  have hr : IntervalIntegrable r volume 0 t := hG.sub (hpoly.intervalIntegrable _ _)
  have hlin : Continuous (fun u : ℝ => (C*t^2)*u) := by fun_prop
  have hlocal (u : ℝ) (hu : u ∈ Set.Icc 0 t) : |r u| ≤ (C*t^2)*u := by
    have rem : r u = ∫ v in (0:ℝ)..u, (g u v-Γ*(v-u)) := by
      dsimp only [r]
      have hcont : Continuous (fun v : ℝ => Γ*(v-u)) := by fun_prop
      rw [integral_sub (hg u) (hcont.intervalIntegrable _ _), ordered_inner]
    rw [rem]
    have h := norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := C*t^2)
      (f := fun v : ℝ => g u v-Γ*(v-u)) (fun v hv => by
        rw [Set.uIoc_of_le hu.1] at hv
        simpa only [Real.norm_eq_abs] using herr u v hv.1.le hv.2 hu.2)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] using h
  have hup := integral_mono_on ht hr (hlin.intervalIntegrable _ _)
    (fun u hu => (abs_le.mp (hlocal u hu)).2)
  have hlo := integral_mono_on ht (hlin.neg.intervalIntegrable _ _) hr
    (fun u hu => (abs_le.mp (hlocal u hu)).1)
  have lin : (∫ u in (0:ℝ)..t, (C*t^2)*u) = C*t^4/2 := by
    rw [integral_const_mul, integral_id]
    ring
  change (∫ u in (0:ℝ)..t, -((C*t^2)*u)) ≤ _ at hlo
  rw [integral_neg, lin] at hlo
  rw [lin] at hup
  have hi : (∫ u in (0:ℝ)..t, r u) =
      (∫ u in (0:ℝ)..t, ∫ v in (0:ℝ)..u, g u v) - (-Γ*t^3/6) := by
    dsimp only [r]
    rw [integral_sub hG (hpoly.intervalIntegrable _ _), ordered_outer]
  rw [hi] at hlo hup
  apply abs_le.mpr
  constructor <;> linarith only [hlo,hup]

/-- The constant and linear coefficients of η'=(1-E)/(2b). The
coefficient from differentiating the inverse radius drops out of the bracket. -/
theorem joint_rate_comm {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) (a c : ℂ) :
    (a • (1-x))*(c • (1-x)+(-a) • y) - (c • (1-x)+(-a) • y)*(a • (1-x)) =
      (a^2) • (x*y-y*x) := by
  have h := linear_comm (1-x) y a 0 c (-a)
  have hv : (1-x)*y-y*(1-x) = -(x*y-y*x) := by noncomm_ring
  simp only [zero_smul, add_zero, zero_mul, sub_zero, hv, smul_neg] at h
  rw [h, ← neg_smul]
  congr 1
  ring

/-- The quadratic Taylor polynomial of 1-2η(s) is 1-2s h₀-s² h₁. -/
def jointTaylor {A : Type*} [Ring A] [Algebra ℂ A] (h₀ h₁ : A) (s : ℂ) : A :=
  1+((-2*s) • h₀+(-s^2) • h₁)

theorem joint_taylor_comm {A : Type*} [Ring A] [Algebra ℂ A] (h₀ h₁ : A) (u v : ℂ) :
    jointTaylor h₀ h₁ u * jointTaylor h₀ h₁ v - jointTaylor h₀ h₁ v * jointTaylor h₀ h₁ u =
      (2*u*v*(v-u)) • (h₀*h₁-h₁*h₀) := by
  calc
    _ = ((-2*u) • h₀+(-u^2) • h₁)*((-2*v) • h₀+(-v^2) • h₁) -
        ((-2*v) • h₀+(-v^2) • h₁)*((-2*u) • h₀+(-u^2) • h₁) := by
      have shift (a b : A) : (1+a)*(1+b)-(1+b)*(1+a)=a*b-b*a := by noncomm_ring
      exact shift _ _
    _ = _ := by
      rw [linear_comm]
      congr 1
      ring

private theorem joint_inner (u : ℝ) :
    (∫ v in (0:ℝ)..u, u*v*(v-u)) = (-1/6:ℝ)*u^4 := by
  calc
    _ = ∫ v in (0:ℝ)..u, (u*v^2-u^2*v) := by
      apply integral_congr
      intro v _
      ring
    _ = _ := by
      have ha : Continuous (fun v : ℝ => u*v^2) := by fun_prop
      have hb : Continuous (fun v : ℝ => u^2*v) := by fun_prop
      rw [integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
        integral_const_mul, integral_const_mul, integral_pow, integral_id]
      norm_num
      ring

theorem joint_dyson_quintic (Γ R t : ℝ) :
    (-1/2:ℝ)*(Γ/(2*R^2))*(∫ u in (0:ℝ)..t, ∫ v in (0:ℝ)..u, u*v*(v-u))
      = Γ*t^5/(120*R^2) := by
  simp_rw [joint_inner]
  rw [integral_const_mul, integral_pow]
  by_cases hR : R = 0
  · simp [hR]
  · norm_num
    field_simp
    ring

/-- For a Gaussian U with mean μ and variance S, the norm squared of
((3-U²)/2-c)Ω separates into the variance and the squared bias. -/
theorem gaussian_shift_norm (μ S c m₂ m₄ : ℝ)
    (h₂ : m₂=μ^2+S) (h₄ : m₄=μ^4+6*μ^2*S+3*S^2) :
    ((3-2*c)^2-2*(3-2*c)*m₂+m₄)/4 =
      μ^2*S+S^2/2+((3-m₂)/2-c)^2 := by
  rw [h₂,h₄]
  ring

/-- Every real scalar subtraction retains the diverging variance if the mode
frequency sum tends to infinity. The input is the common-space norm squared. -/
theorem shift_norm_diverges (μ : ℝ) (S c : ℕ → ℝ)
    (hS : Filter.Tendsto S Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => μ^2*S n+(S n)^2/2+((3-(μ^2+S n))/2-c n)^2)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro y
  filter_upwards [Filter.tendsto_atTop.1 hS (2+|y|)] with n hn
  have hpos : 0 ≤ S n := by linarith [abs_nonneg y]
  nlinarith [sq_nonneg (S n-1), le_abs_self y, mul_nonneg (sq_nonneg μ) hpos,
    sq_nonneg ((3-(μ^2+S n))/2-c n)]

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

#print axioms CapGenerator.cutoff_rate

#print axioms CapGenerator.dyson_cubic
#print axioms CapGenerator.dyson_cubic_error

#print axioms CapGenerator.joint_rate_comm
#print axioms CapGenerator.joint_taylor_comm
#print axioms CapGenerator.joint_dyson_quintic

#print axioms CapGenerator.gaussian_shift_norm
#print axioms CapGenerator.shift_norm_diverges
