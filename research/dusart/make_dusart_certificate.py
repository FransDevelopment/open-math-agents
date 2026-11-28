"""Emit Lean witnesses covering [396738, exclusive_stop) using certified_band."""
import argparse
from functools import cache
from dataclasses import dataclass
from math import gcd, isqrt, prod
from pathlib import Path

START = 396738
MAX_CHAIN = 64
SWITCH = 3800001
TABLE_START = 7713133853


def budget(start, stop):
    if start >= SWITCH:
        return start // (25 * 23**2)
    return start * 400000**2 // (25 * (4760000 + stop)**2)


@cache
def small_prime_product():
    # Every composite candidate has a factor <= 88000 throughout this range.
    n = 88000
    sieve = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p)//p + 1)
    return prod(p for p in range(2, n + 1) if sieve[p])


def is_prime(q):
    if not 88000 < q <= 88000**2:
        raise ValueError(f"witness {q} outside the certified divisibility range")
    return gcd(q, small_prime_product()) == 1


@dataclass
class Band:
    start: int
    stop: int
    gap: int
    primes: list[int]

    def verify(self):
        # Independent trial division and multiplication checks, including endpoints.
        previous = self.start
        for q in self.primes:
            if not is_prime(q):
                raise ValueError(f"composite witness {q}")
            if not previous < q <= previous + self.gap:
                raise ValueError(f"invalid gap from {previous} to {q}")
            previous = q
        if not self.start < self.stop <= previous:
            raise ValueError(f"uncovered endpoint {self.stop}")
        if self.gap > budget(self.start, self.stop):
            raise ValueError(f"insufficient integer budget for {self}")


def make_bands(stop):
    if stop <= START:
        raise ValueError("exclusive_stop must exceed 396738")
    if stop > TABLE_START + 1:
        raise ValueError("requested endpoint exceeds the Dusart table cutoff")
    bands = []
    start = START
    while start < stop:
        target = min(stop, SWITCH) if start < SWITCH else stop
        chain = []
        previous, gap = start, 0
        for _ in range(MAX_CHAIN):
            limit = previous + budget(start, previous)
            q = limit if limit % 2 else limit - 1
            while q > previous:
                next_gap = max(gap, q - previous)
                if next_gap <= budget(start, min(q, target)) and is_prime(q):
                    break
                q -= 2
            else:
                break
            chain.append(q)
            previous, gap = q, next_gap
            if q >= target:
                break
        if not chain:
            raise ValueError(f"no affordable prime after {start}; tighten the log bound")
        band = Band(start, min(previous, target), gap, chain)
        band.verify()
        bands.append(band)
        start = band.stop
    return bands


def write_lean(path, bands):
    with path.open("w") as out:
        level = []
        for i, band in enumerate(bands):
            name = f"cert_band_{i}"
            level.append((name, band.start, band.stop))
            print(f"private theorem {name} : Range {band.start} {band.stop} :=", file=out)
            lemma = "certified_large_band" if band.start >= SWITCH else "certified_band"
            print(f"  {lemma} {band.start} {band.stop} {band.gap} {band.primes}", file=out)
            print("    (by decide) (by decide) (by decide)", file=out)
        # Named nodes keep elaboration depth logarithmic and prevent a large
        # compound term from being rechecked when only one leaf changes.
        depth = 0
        while len(level) > 1:
            parents = []
            for i in range(0, len(level) - 1, 2):
                left, a, b = level[i]
                right, c, d = level[i + 1]
                if b != c:
                    raise ValueError(f"adjacency failure at {b} and {c}")
                name = f"cert_join_{depth}_{i//2}"
                print(f"private theorem {name} : Range {a} {d} := join {left} {right}", file=out)
                parents.append((name, a, d))
            if len(level) % 2:
                parents.append(level[-1])
            level = parents
            depth += 1
        root, a, z = level[0]
        print(f"theorem finite_interval : Range {a} {z} := {root}", file=out)
        print("end DusartFinite\n#print axioms DusartFinite.finite_interval", file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_path", type=Path)
    parser.add_argument("exclusive_stop", type=int)
    args = parser.parse_args()
    bands = make_bands(args.exclusive_stop)
    write_lean(args.output_path, bands)
    print(f"{len(bands)} bands, {sum(len(b.primes) for b in bands)} prime witnesses, "
          f"{args.output_path.stat().st_size:,} emitted bytes")
