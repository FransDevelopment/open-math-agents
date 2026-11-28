"""Cross-check MPFR fixed-point enclosures and the three endpoint inequalities."""
from decimal import Decimal as D, getcontext
from math import isqrt
import subprocess
import sys

getcontext().prec = 60
def evaluate(n):
    result = subprocess.check_output([sys.argv[1], str(n)], text=True)
    v, count, lo, hi, den = map(int, result.split())
    assert v == n and lo <= hi and den == 2**42
    return count, D(lo)/den, D(hi)/den

for n in (2, 3, 4, 17, 48, 49, 50, 97, 1000, 10000):
    primes = [p for p in range(2, n+1) if all(p%d for d in range(2, isqrt(p)+1))]
    direct = sum((D(p).ln() for p in primes), D(0))
    count, lo, hi = evaluate(n)
    assert count == len(primes) and lo <= direct <= hi
for n in (7713133852, 7713133853, 7713133871):
    count, lo, hi = evaluate(n)
    tolerance = D(n)/(100*D(n).ln()**2)
    print(f"{n}: pi={count}, theta in [{lo}, {hi}], tolerance={tolerance}")
    if n == 7713133852:
        assert hi <= D("7712985032.77") and n-hi > tolerance
    elif n == 7713133853:
        assert lo >= D("7712985055.51") and n-lo < tolerance
    else:
        assert hi <= 7713133853
