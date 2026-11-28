import PrimeRatio
import EffectiveFamilies

theorem schoenfield_smallest_prime_le_thirteen (n : ℕ) (hn : 0 < n)
    (hs : ¬ Squarefree n) (h4 : n ≠ 4) (hp : n.minFac ≤ 13) :
    ∃ W, OMA.S_oeis_a182749.Candidate n W :=
  EffectiveFamilies.effective_families PrimeRatio.tail n hn hs h4 hp

#print axioms schoenfield_smallest_prime_le_thirteen
