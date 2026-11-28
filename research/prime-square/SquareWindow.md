# The first-prime test for the square diagonal of A182749

Let $p$ be an odd prime and let $q_0$ be the least prime distinct from $p$ for which $p q_0\ge 10^{p+1}$. Put $W_0=(p q_0)^{p-1}$. Then the OEIS minimum at $n=p^2$ is $W_0$ if $W_0<10^{p^2}$, and is zero otherwise. This reduces each such index to one next-prime computation. Proving positivity for every odd prime still requires an upper bound on that next prime. [OEIS A182749](https://oeis.org/A182749)

More precisely, every candidate at $n=p^2$ determines a unique prime $q\ne p$ with $W=(p q)^{p-1}$. The digit condition is exactly

$$10^{p+1}\le p q,\qquad (p q)^{p-1}<10^{p^2}.$$

The lower inequality is inclusive and the upper inequality strict. Taking positive real roots gives the interval

$$\frac{10^{p+1}}p\le q < \frac{10^{p+1}}p\,10^{1/(p-1)}.$$

The Lean statements use the equivalent integer inequalities.

## Why squares force this form

Write $W=p^a B$ with $p\nmid B$. Divisibility by $p^2$ gives $a>0$, and multiplicativity of the divisor count gives $(a+1)\tau(B)=p^2$. If $a+1=p^2$, then $\tau(B)=1$, so $W=p^{p^2-1}$. For $p<10$ this misses the lower digit bound. For $p\ge11$ the inequality $11^{25}\ge10^{26}$ and $p^2\ge26$ imply $p^{p^2-1}\ge10^{p^2}$, violating the strict upper digit bound. Thus $a+1=p$ and $\tau(B)=p$. Removing a full prime power from $B$ in turn shows that $B=q^{p-1}$ for one prime $q\ne p$. Conversely every prime in the displayed interval gives a candidate, since $p-1\ge2$. The identity $(p-1)(p+1)=p^2-1$ accounts for the simple lower endpoint.

For example, at $p=3$ the least qualifying prime is $3343$. The least witness is $(3\cdot3343)^2=100580841$, a nine-digit multiple of nine with nine divisors.

## Lean declarations

`SquareWindow.candidate_iff_unique` gives the normal form and uniqueness for each witness. `SquareWindow.first_exists` proves the least qualifying prime exists, `SquareWindow.first_prime_test` gives the single upper-bound test, and `SquareWindow.minimum_if_exists` identifies the least candidate whenever the test succeeds.
