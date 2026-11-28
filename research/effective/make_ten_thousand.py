"""Emit the 15 kernel-checkable A182749 witness rows for the next finite interval."""
from math import isqrt, prod


def integer_root(x, degree):
    hi = 1 << ((x.bit_length()+degree-1)//degree)
    lo = hi//2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    return lo


def pocklington_witness(n, b, t, sieve):
    target = 10**(n-1)
    root = integer_root(target//b, t-1)
    exp = isqrt(root).bit_length()+1
    factor = 1 << exp
    k = root//factor+1
    while True:
        q = k*factor+1
        assert factor**2 > q
        if all(q % p for p in sieve) and pow(2,q-1,q) == 1:
            for g in range(2,100):
                if pow(g,(q-1)//2,q) == q-1:
                    assert target <= b*q**(t-1) < 10*target
                    return q, g, exp
        k += 1


def emit(n, p, r, sieve):
    if r == 1:
        t, bases = p, [(p,p-1)]
    elif r == p:
        t, bases = p**2, [(p,p-1)]
    else:
        t = max(p,r)
        factors = [p,p,r]
        factors.remove(t)
        bases = list(zip([p,r],[v-1 for v in factors]))
    b = prod(v**e for v,e in bases)
    assert b % n == 0 and t*prod(e+1 for _,e in bases) == n
    q, g, exp = pocklington_witness(n,b,t,sieve)
    base_expr = ' * '.join(f'{v}^{e}' for v,e in bases)
    print(f'private theorem row_{n} : ∃ W, Candidate {n} W := by')
    print(f'  let q : ℕ := {q}')
    print(f'  have hq : q.Prime := prime_cert% [small {{2}}, pock ({q}, {g}, 2 ^ {exp})]')
    print(f'  have hcard : ({base_expr} : ℕ).divisors.card = {n//t} := by')
    if len(bases) == 1:
        v,e=bases[0]
        print(f'    exact single_card {v} {e} (by decide)')
    else:
        (v,e),(w,f)=bases
        print(f'    exact pair_card {v} {w} {e} {f} (by decide) (by decide) (by decide)')
    print(f'  exact ⟨_, candidate_of_prime_power_window (n:={n}) (b:={base_expr}) (m:={n//t}) (p:={t}) (q:=q) (by decide) (by decide)')
    print('    (by decide) hcard hq (by dsimp only [q]; decide) (by dsimp only [q]; decide) (by dsimp only [q]; decide)⟩\n')


if __name__ == '__main__':
    sieve=[p for p in range(2,2001) if all(p%d for d in range(2,isqrt(p)+1))]
    primes=[p for p in sieve if 17 <= p <= 100]
    cases=sorted((p*p*r,p,r) for p in primes for r in [1]+primes if 4913<=p*p*r<=10000)
    for n,p,r in cases:
        emit(n,p,r,sieve)
