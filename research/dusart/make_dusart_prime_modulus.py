"""Write a Lean suffix proving that the supplied literal covers every divisor <= B."""
import argparse
from math import isqrt
from pathlib import Path

def modulus(bound):
    # lcm(1..B) consists of the highest powers of the primes up to B.
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound - p*p) // p + 1)
    m = 1
    for p in range(2, bound + 1):
        if sieve[p]:
            power = p
            while power <= bound // p:
                power *= p
            m *= power
    return m

def write(path, bound, step):
    if bound < 1 or step < 1:
        raise ValueError("bound and block size must be positive")
    m = modulus(bound)
    if not all(m % k == 0 for k in range(1, bound + 1)):
        raise ValueError("failed common-multiple check")
    with path.open("w") as f:
        print(f"def modulus : ℕ := 0x{m:x}", file=f)
        level = []
        for a in range(0, bound, step):
            b = min(bound, a + step)
            name = f"div_{a}_{b}"
            print(f"private theorem {name} : Covers modulus {a} {b} := "
                  f"cover_of_check modulus {a} {b-a} (by decide)", file=f)
            level.append((name, a, b))
        while len(level) > 1:
            parents = []
            for i in range(0, len(level) - 1, 2):
                left, a, _ = level[i]
                right, _, b = level[i+1]
                name = f"div_{a}_{b}"
                print(f"private theorem {name} : Covers modulus {a} {b} := "
                      f"cover_join {left} {right}", file=f)
                parents.append((name, a, b))
            if len(level) % 2:
                parents.append(level[-1])
            level = parents
        print(f"theorem modulus_covers : Covers modulus 0 {bound} := {level[0][0]}", file=f)
        print(f"theorem prime_cert (q : ℕ) (h1 : 1 < q) (hb : q ≤ {bound}^2) "
              "(hc : q.Coprime modulus) : q.Prime :=", file=f)
        print("  prime_of_coprime h1 hb modulus_covers hc", file=f)
        print("end DusartPrimeCert\n#print axioms DusartPrimeCert.prime_cert", file=f)
    print(f"bound {bound}, {m.bit_length()} modulus bits, "
          f"{(bound + step - 1) // step} blocks, {path.stat().st_size:,} bytes")

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("bound", nargs="?", type=int, default=88000)
    cli.add_argument("--block", type=int, default=128)
    args = cli.parse_args()
    write(args.output, args.bound, args.block)
