"""Exact audit of the Schoenfield construction for 1 <= n <= 10000."""
from collections import Counter
from math import prod

def factor(n):
    out = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] += 1
    return out

def allocate(f):
    bases = sorted(f)
    p, largest = bases[0], bases[-1]
    pool = f.copy()
    pool[p] -= 1
    slots = dict(f)
    large = next((s for s in bases if f[s] >= 3), None)
    if large is not None:
        slots[large] -= 1
    groups = {s: [] for s in bases}
    def put(s, t):
        assert pool[t] > 0
        groups[s].append(t)
        pool[t] -= 1
        slots[s] -= 1
    put(p, largest)
    if sum(slots.values()) > sum(pool.values()):
        if f[p] == 2 and largest >= 3:
            slots[p] -= 1
        else:
            s = next(s for s in bases if s != p and f[s] == 2)
            put(s, s)
            slots[s] -= 1
    remaining = list(pool.elements())
    for s in bases:
        for _ in range(slots[s]):
            groups[s].append(remaining.pop())
    groups[p].extend(remaining)
    return {s: prod(group) for s, group in groups.items()}

def main():
    total = 0
    for n in range(2, 10001):
        f = factor(n)
        if n == 4 or max(f.values()) < 2:
            continue
        d = allocate(f)
        p = min(f)
        m = n // p
        assert prod(d.values()) == m and all(d[t] > e for t,e in f.items())
        B = prod(t**(d[t]-1) for t in f)
        assert B % n == 0 and B <= (2*p)**m
        assert B * 3**((p-1)*m) < 10**(n-1)
        total += 1
    assert not any(prod(e+1 for e in factor(w).values()) == 4 for w in range(1000,10000,4))
    example = 9*3343**2
    assert factor(3343) == Counter({3343:1})
    assert 10**8 <= example < 10**9 and example % 9 == 0
    assert prod(e+1 for e in factor(example).values()) == 9
    print(f"{total} eligible indices passed all exact baseline and budget checks; n=4 checked directly; n=9 witness {example}.")

if __name__ == "__main__":
    main()

