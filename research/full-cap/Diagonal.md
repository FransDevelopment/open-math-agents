# A182749 through index 30,000

For each positive nonsquarefree integer $n\le30{,}000$ other than 4, the diagonal theorem asserts that some $n$-digit decimal multiple of $n$ has exactly $n$ positive divisors. There are 11,757 eligible indices in this interval. Increasing the prior bound from 10,000 adds 7,841 eligible indices to the prefix. Of these, 67 require new individual certificates. The theorem concerns existence of witnesses. It supplies no additional formula for their minima.

## Coverage

The existing Lean theorem covers all eligible indices through 10,000. A second checked result covers every eligible index whose least prime factor is at most 13. In the remaining interval, a repeated prime $p$ gives $n=p^2r$ with $p,r$ each free of prime factors below 17. Since $17^4>30{,}000$, $r$ is either 1 or prime. A separate square-divisor sieve found 15 prime squares, 3 prime cubes and 49 cases with two distinct prime factors. The smallest of the 67 exceptions is 10,051 and the largest is 29,963.

The Lean proof establishes exhaustiveness directly. It derives $p<174$ and $r<154$ from $14\le p$, $0<r$ and $p^2r\le30{,}000$. Each finite block is decided by the ordinary Lean kernel. The last truncated block includes two extra candidate values of $p$, which cause no extra admissible index. The proof checks the least prime factor of the product and both interval endpoints before using a listed certificate.

## Witnesses

Each row describes $W=Bq^{t-1}$. For $n=p^2$ use $B=p^{p-1}$ and $t=p$. For $n=p^3$ use $B=p^{p-1}$ and $t=p^2$. For $n=p^2r$ with $p\ne r$, take $t=\max(p,r)$ and delete one occurrence of $t$ from the list $(p,p,r)$. Give $p,r$ exponents one less than the two remaining factors. In each case $n\mid B$ and $\tau(B)t=n$.

The generator searches just above the integral $(t-1)$-th root of $10^{n-1}/B$ for primes $q$ of the form $a2^s+1$ with $2^{2s}>q$. It records a Pocklington certificate. Lean checks the prime certificate, coprimality, exact divisor count, divisibility by $n$, and both digit inequalities $10^{n-1}\le W<10^n$. The large witness is represented by a product of powers.

Run `python3 make_diagonal.py` to regenerate `Diagonal.lean`. The generator reuses the previous `make_ten_thousand.py` and reads the common Lean helpers from `TenThousand.lean`. The declaration for verification is `Diagonal.through_30000`.
