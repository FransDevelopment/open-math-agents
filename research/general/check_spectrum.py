"""Decide eventual digit coverage using the prime exponents of n and the divisors of k."""
from functools import cache
from math import isqrt, prod
from typing import NamedTuple


def factorization(n):
    if n < 1:
        raise ValueError("n must be positive")
    factors = []
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors.append((n, 1))
    return factors


class Allocation(NamedTuple):
    base_factors: tuple
    fresh_exponent: int


def allocation(n, k):
    """Return B as a factorization and the exponent of a freely chosen prime."""
    factors = sorted(factorization(n), key=lambda pe: -pe[1])
    if k < 1:
        return None
    minimum = [1] * (len(factors) + 1)
    for i in reversed(range(len(factors))):
        minimum[i] = (factors[i][1] + 1) * minimum[i+1]

    @cache
    def choose(i, remaining):
        if remaining < 2 * minimum[i]:
            return None
        if i == len(factors):
            return (), remaining - 1
        p, exponent = factors[i]
        for d in range(1, isqrt(remaining) + 1):
            if remaining % d:
                continue
            for bucket in sorted({d, remaining // d}):
                if bucket <= exponent:
                    continue
                tail = choose(i + 1, remaining // bucket)
                if tail is not None:
                    rest, fresh = tail
                    return ((p, bucket-1), *rest), fresh
        return None

    answer = choose(0, k)
    return Allocation(*answer) if answer is not None else None


if __name__ == "__main__":
    # Independently enumerate exponents; this test does not search multiplicative partitions.
    from itertools import product
    tests = positive = 0
    for n in range(1, 101):
        factors = factorization(n)
        for k in range(1, 41):
            result = allocation(n, k)
            possible = any(
                k % card == 0 and 2*card <= k
                for exps in product(*(range(e, k//2) for _, e in factors))
                if (card := prod(e+1 for e in exps)) <= k//2)
            assert (result is not None) == possible, (n, k)
            if result is not None:
                assert prod(e+1 for _, e in result.base_factors)*(result.fresh_exponent+1) == k
                assert all(dict(result.base_factors)[p] >= e for p, e in factors)
                assert result.fresh_exponent >= 1
                positive += 1
            tests += 1
    assert allocation(4, 4) is None
    print(f"{tests} independent classifications, {positive} positive; n=12,k=12 gives {allocation(12,12)}")
