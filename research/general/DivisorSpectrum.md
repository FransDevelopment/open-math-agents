# Which divisor counts occur at every large digit length?

Fix a positive integer $n$, a nonnegative integer $k$, and an integer base $b\ge2$. Write $\tau(W)$ for the number of positive divisors of a positive integer $W$. The following conditions are equivalent.

1. There are arbitrarily large multiples $W$ of $n$ satisfying $\tau(W)=k$.
2. At every sufficiently large length $d$, at least one such multiple lies in $[b^{d-1},b^d)$.
3. There is a divisor $B$ of $n^{\max(k-1,0)}$ such that $n\mid B$ and $\tau(B)$ is a proper divisor of $k$. Here “proper” means $\tau(B)\mid k$ and $\tau(B)<k$, which also handles $k=0$.

Condition 3 is a finite arithmetic test independent of the base. If it fails, every positive witness $W$ divides $n^{\max(k-1,0)}$. If it succeeds, the proof gives one fixed $B$ and one fixed $e=k/\tau(B)-1>0$. Varying a fresh prime $q$ suffices to populate the large digit lengths. The equivalence supplies no uniform numerical cutoff for the first such length.

## Proof

If every prime dividing $W$ also divides $n$, then $W\mid n^{\max(k-1,0)}$. Indeed, for a prime $q$, whenever $q^a\mid W$, the $a+1$ divisors $1,q,\ldots,q^a$ imply $a+1\le k$. If $W$ fails to divide that bound, choose a prime $q\mid W$ absent from $n$. Removing its full power writes $W=Bq^e$, with $e>0$, $n\mid B$, and $\tau(B)(e+1)=k$.

Choose the smallest positive $B$ admitting such an allocation of factors of $k$, where the allocation itself requires only $n\mid B$ and $\tau(B)(e+1)=k$, $e>0$. If some $r^a$ exactly divides $B$ with $r\nmid n$, remove $r^a$ and replace $e+1$ by $(a+1)(e+1)$. The divisor count and divisibility by $n$ persist, contradicting minimality. Thus $B\mid n^{\tau(B)-1}\mid n^{k-1}$ and $\tau(B)$ is a proper divisor of $k$. This proves 1 implies 3.

Conversely, fix $B,e$ from condition 3 and take $W=Bq^e$ for a prime $q\nmid B$. Multiplicativity gives precisely $k$ divisors. For each desired digit length, the admissible primes lie between $(b^{d-1}/B)^{1/e}$ and $(b^d/B)^{1/e}$, whose ratio $b^{1/e}$ is strictly greater than 1. The eventual prime interval estimate places a prime strictly inside these endpoints once $d$ is large, also ensuring $q>B$. This proves 2. The lower endpoints of the digit intervals tend to infinity, proving 1.

## Worked cases

**$n=4, k=4$.** The candidate bases are multiples of 4 dividing $4^3=64$, namely $4,8,16,32,64$, with respective divisor counts $3,4,5,6,7$. None is a proper divisor of 4. Every witness therefore divides 64. The same list shows that **8 is the unique positive multiple of 4 with four divisors**.

**$n=12, k=12$.** The base $B=12=2^2\cdot3$ has six divisors. The free exponent is $12/6-1=1$. For every prime $q>3$, $12q$ is a multiple of 12 with twelve divisors. Examples are $60=12\cdot5$ and $132=12\cdot11$. Such multiples occur at every sufficiently large digit length in any fixed integer base.

## Lean declarations

- `DivisorSpectrum.alloc_of_witness_not_dvd` proves the obstruction for a single positive witness.
- `DivisorSpectrum.alloc_iff_bases_nonempty` proves that the finite filter `DivisorSpectrum.allocationBases` is exact. Its implementation enumerates divisors of the explicit power. That bound can be large.
- `DivisorSpectrum.no_allocation_four` and `DivisorSpectrum.allocation_twelve` are the two worked allocation decisions.
- `DivisorSpectrum.unbounded_iff_eventual_digits_of_placement` isolates the prime-placement input. `PrimePlacement.of_theta` supplies it from an eventual theta estimate.
- `DivisorSpectrum.finite_radix_criterion` in `GeneralAssembly.lean` combines the finite filter with the analytic input.
- `check_spectrum.py` implements a smaller search. For each prime power $p^a$ exactly dividing $n$, it chooses a factor $c\ge a+1$ of the remaining divisor count and assigns exponent $c-1$ to $p$ in $B$. A leftover factor of at least two determines the fresh exponent. This enumerates allocations on the prime support of $n$ without constructing $n^{k-1}$.

[The accompanying decision program](check_spectrum.py) avoids enumerating the integers up to the Lean bound. Factor n and write each of its exponents as vᵢ. For the supported base B, choose a factor dᵢ of the remaining divisor count with dᵢ ≥ vᵢ+1, and assign exponent dᵢ−1 to that prime. The unassigned factor must be at least two; it gives the free exponent after subtracting one. Conversely every supported B in the finite criterion yields precisely such a list. A separate enumeration of exponent vectors agreed on all 4,000 test pairs with 1 ≤ n ≤ 100 and 1 ≤ k ≤ 40. The source returns the factorization of B, so even a large witness need not be expanded. Formal verification applies to the equivalent finite predicate in Lean.
