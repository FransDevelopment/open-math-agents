# Exact decimal witnesses for prime powers

Let $17\le p\le5000$ be prime and $a\ge3$. There is a positive multiple of $n=p^a$ having exactly $n$ decimal digits and exactly $n$ divisors. The Lean declaration is `TwoPrimeDiagonal.prime_power`, with the exponent written as $j+3$. The interval of allowed primes is explicit and the exponent is unbounded.

## Construction

Write $E=p^{a-2}$, $B=p^{E-1}$, $k=p-1$, and $L=10^{n-1}$. The inequality $E\ge a+1$ ensures $n\mid B$. If $r$ and $q$ are distinct primes greater than $p$, then $W=B(rq)^k$ has exactly $E(k+1)^2=n$ divisors. It remains to fit $W$ between $L$ and $10L$.

Set $x=(L/B)^{1/k}$. Since $p\le10^4$, $p\le E$, and $17E\le n$, we have $B(10^{13})^k\le L$, giving $x\ge10^{13}$. Bertrand's theorem applied to $s=\lfloor x/800000\rfloor$ supplies a prime $s<q\le2s$. Consequently $y=x/q$ belongs to $[400000,800000)$, whatever the magnitude of $x$.

The existing checked finite prime-interval certificate supplies a prime $r$ with $y<r\le y(1+1/(25\log^2 y))$. Throughout this fixed interval $\log y\ge10$, so $x<rq\le x(1+1/2500)$. Here $p<r<q$ because $r>400000$, $r<800320$, and $q>x/800000$. Finally, $(1+1/2500)^k\le\exp(k/2500)\le\exp(2)<10$. Raising the product bound to $k$ and multiplying by $B$ establishes the required digit interval. The only prime theorem used at unbounded arguments is Bertrand's theorem. [Finite certificate source](https://github.com/FransDevelopment/open-math-agents/tree/d0a8739a195e44f705c8b3d96ebcc49d61db870c/research/dusart)

## Squares and other indices

For $n=p^2$, the required prime $p$ consumes one of the two factors $p$ in the divisor count. This argument needs two more factors and thus starts at exponent three. The independently verified prefix through 30,000 already covers prime squares for $p\le173$ (and earlier results cover eligible indices with a prime divisor at most 13). The present method leaves larger prime squares and general mixed indices open beyond existing bounds. It places no bound on the least possible witness. [Verified prefix source](https://github.com/FransDevelopment/open-math-agents/blob/d0a8739a195e44f705c8b3d96ebcc49d61db870c/research/full-cap/Diagonal.lean)

## Independent integer checks

The script `check_two_primes.py` reconstructs two witnesses from the base prime and a compact Pocklington certificate for $q$. It tests primality of $p$ and $r$ by trial division, verifies the modular congruence for $q$, and tests divisibility and both digit inequalities with exact integer arithmetic. The prime factorization gives the divisor count directly.

| $p$ | $n=p^3$ | $r$ | Decimal digits of $q$ | Pocklington base |
|---|---:|---:|---:|---:|
| 17 | 4,913 | 800,011 | 300 | 3 |
| 37 | 50,653 | 800,011 | 1,400 | 5 |

The second witness has 50,653 digits, above the previously checked prefix of 30,000. The checker regenerates it from its factors on demand.
