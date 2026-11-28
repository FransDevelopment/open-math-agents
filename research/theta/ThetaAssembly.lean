import PrimeNumberTheoremAnd.MediumPNT
import ThetaEventual
import SchoenfieldEventual

open Filter
open OMA.S_oeis_a182749

theorem dusart_theta_eventually :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| < (1/100:ℝ)*x/(Real.log x)^2 :=
  DusartEventual.theta_eventually MediumPNT

theorem schoenfield_eventually :
    ∀ᶠ n : ℕ in atTop, 0 < n → ¬ Squarefree n → n ≠ 4 → ∃ W, Candidate n W :=
  SchoenfieldEventual.of_eventual_theta dusart_theta_eventually

#print axioms MediumPNT
#print axioms dusart_theta_eventually
#print axioms schoenfield_eventually
