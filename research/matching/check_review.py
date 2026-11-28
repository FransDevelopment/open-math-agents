"""Adversarial checks for the Gaussian hypotheses and arithmetic scale interval."""
from fractions import Fraction
from math import isqrt, sqrt

# Exact sieve over the refocusing table including the prime just above its upper end.
limit = 801000
mask = bytearray(b'\x01')*(limit+1)
mask[:2] = b'\x00\x00'
for k in range(2, isqrt(limit)+1):
    if mask[k]:
        mask[k*k::k] = b'\0'*((limit-k*k)//k+1)
primes = [p for p in range(2,limit+1) if mask[p]]
around = [400000]+[p for p in primes if 400000 < p < 800000]
around.append(next(p for p in primes if p>=800000))
worst = max((Fraction(r,l), l, r) for l,r in zip(around,around[1:]))
assert worst[0] <= Fraction(2501,2500)
print(f"{len(around)-1} intervals, tightest ratio {worst[0]} at {worst[1:]}")

# The Gaussian floor needs uniformly bounded information in the indicated direction.
# Add scalar observation tX+Z, X,Z independently standard normal. Its conditional
# variance equals 1/(1+t²) and saturates the proposed bound exactly.
for t in (0,1,100,10000):
    info = t*t
    variance = Fraction(1,1+info)
    assert variance*(1+info) == 1
print('Scalar observation attains the floor; unbounded information removes it.')

# A normal thermal mode at occupation h has quadrature ratio 2h+1 and vacuum
# probability 1/(h+1). An incoherent vacuum / thermal mixture violates a
# variance-only version of the Gaussian suppression claim.
eps = Fraction(1,100)
h = 10**8
ratio = (1-eps) + eps*(2*h+1)
vacuum = 1-eps + eps*Fraction(1,h+1)
gaussian_ceiling = 2*sqrt(float(ratio))/(1+float(ratio))
assert vacuum > Fraction(99,100) and gaussian_ceiling < .002
print(f'Non-Gaussian mixture: ratio {float(ratio):g}, vacuum {float(vacuum):.10f}, Gaussian ceiling {gaussian_ceiling:.6g}')
