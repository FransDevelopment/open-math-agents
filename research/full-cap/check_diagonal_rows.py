"""Verify emitted Lean witness parameters against the original exact diagonal."""
from math import gcd, isqrt, prod
from pathlib import Path
import re

source = Path(__file__).with_name("Diagonal.lean").read_text()
rows = re.split(r"(?m)^private theorem row_(\d+)\b", source)
expected = {
    n for n in range(10001, 30001)
    if gcd(n, 30030) == 1 and any(n % (j*j) == 0 for j in range(2, isqrt(n)+1))
}
found = set()
for raw_n, body in zip(rows[1::2], rows[2::2]):
    n = int(raw_n)
    assert n not in found
    found.add(n)
    q = int(re.search(r"let q : ℕ := (\d+)", body)[1])
    cq, g, a = map(int, re.search(r"pock \((\d+), (\d+), 2 \^ (\d+)\)", body).groups())
    assert q == cq and q > 2 and (q-1) % (1 << a) == 0 and (1 << (2*a)) > q
    assert pow(g, (q-1)//2, q) == q-1  # Pocklington with certified 2-adic factor.
    m = re.search(r"candidate_of_prime_power_window \(n:=(\d+)\) \(b:=([^)]*)\) \(m:=(\d+)\) \(p:=(\d+)\)", body)
    assert int(m[1]) == n
    factors = [tuple(map(int,pair.split('^'))) for pair in m[2].split(' * ')]
    assert len(factors) == len({p for p,e in factors})
    for p,e in factors:
        assert 2 <= p and e > 0 and all(p % i for i in range(2,isqrt(p)+1))
    b = prod(p**e for p,e in factors)
    t = int(m[4])
    assert gcd(b,q) == 1 and t > 1
    assert prod(e+1 for _,e in factors) == int(m[3]) and int(m[3])*t == n
    w = b*q**(t-1)
    assert w % n == 0 and 10**(n-1) <= w < 10**n
assert found == expected
print(f"{len(found)} exact n-digit certificates; minimum {min(found)}, maximum {max(found)}")
