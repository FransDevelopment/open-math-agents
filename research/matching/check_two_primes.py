"""Replay two exact, compact certificates for the prime-cube construction."""
from math import isqrt


def integer_root(value, degree):
    guess = 1 << ((value.bit_length() + degree - 1) // degree)
    while True:
        down = ((degree - 1)*guess + value//guess**(degree - 1))//degree
        if down >= guess:
            assert guess**degree <= value < (guess + 1)**degree
            return guess
        guess = down


def check(p, offset, generator, r):
    n = p**3
    k = p-1
    base = p**k
    lower = 10**(n-1)
    root = integer_root(lower//base, k)
    s = root//800000
    factor = 1 << ((s.bit_length()+1)//2 + 1)
    q = (s//factor + offset)*factor + 1
    assert all(t % d for t in (p, r) for d in range(2, isqrt(t)+1))
    # Pocklington with the known power-of-two factor of q-1.
    assert q % factor == 1 and factor**2 > q and q % 2 == 1
    assert pow(generator, (q-1)//2, q) == q-1
    assert 5000 < r < q and s < q <= 2*s
    witness = base*(r*q)**k
    assert witness % n == 0 and (k+1)**3 == n
    assert lower <= witness < 10*lower
    print(f"p={p}, n={n}, r={r}, q has {len(str(q))} digits: exact certificate passed")


if __name__ == "__main__":
    check(17, 15, 3, 800011)
    check(37, 2963, 5, 800011)
