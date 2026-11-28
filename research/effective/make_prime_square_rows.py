"""Generate elementary Pocklington witnesses for the remaining squares below 17^3."""
from math import isqrt


def pocklington_row(p):
    # (p*q)^(p-1) has the required digits when p*q is just above 10^(p+1).
    target = 10**(p+1)
    exponent = isqrt(target//p).bit_length() + 1
    f = 1 << exponent
    k = target//(p*f) + 1
    while True:
        q = k*f+1
        assert f*f > q and (p*q)**(p-1) < 10**(p*p)
        for g in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if pow(g, (q-1)//2, q) == q-1:
                assert 10**(p*p-1) <= (p*q)**(p-1)
                return q, g, exponent
        k += 1


def rows():
    for p in range(17, 71):
        if any(p%d == 0 for d in range(2, isqrt(p)+1)):
            continue
        q, g, e = pocklington_row(p)
        print(f"private theorem square_{p} : ∃ W, Candidate ({p}*{p}) W := by")
        print(f"  apply square_witness {p} {q} (by decide) (by decide)")
        print(f"    (prime_cert% [small {{2}}, pock ({q}, {g}, 2 ^ {e})]) (by decide) (by decide) (by decide)\n")


if __name__ == "__main__":
    rows()
