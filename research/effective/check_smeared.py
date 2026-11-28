"""Integrate exact normalized mode functions on the moving cut, from 0 to R/2."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, roots_legendre

zeros = jn_zeros(0, 1024)
radius = zeros[0] / 4
end = radius / 2
chiral_integral = 2 * (np.sqrt(radius) - np.sqrt(radius - end))
predicted = chiral_integral**2 / (4 * np.pi)


def mode_integrals(z, order):
    frequency = z / radius
    nodes, weights = quadratures[order]
    # Resolve the counter-propagating phase, whose frequency is twice omega.
    panels = max(1, int(np.ceil(2 * frequency * end / (2 * np.pi))))
    t = (np.arange(panels)[:, None] + (1 + nodes) / 2) * end / panels
    b = radius - t
    coeff = -np.exp(1j * frequency * t) * j0(frequency * b)
    coeff /= radius * np.sqrt(frequency) * abs(j1(z))
    quadrature = weights * end / (2 * panels)
    uniform = (coeff * quadrature).sum()
    # This weight has zero integral after division by sqrt(b).
    balanced = (coeff * np.sqrt(b) * (t / end - 0.5) * quadrature).sum()
    return uniform, balanced


quadratures = {order: roots_legendre(order) for order in [12, 18]}
values = np.array([mode_integrals(z, 12) for z in zeros])
for j in [0, 16, 127, 511, 1023]:
    assert np.max(np.abs(values[j] - mode_integrals(zeros[j], 18))) < 1e-12
squared = np.abs(values)**2
shells = []
for cutoff in [128, 256, 512, 1024]:
    slope, control = squared[cutoff // 2:cutoff].sum(axis=0) / np.log(2)
    shells.append((slope, control))
    print(f"N={cutoff} unweighted={slope:.10g} zero-mean={control:.5g}")
print(f"predicted log coefficient={predicted:.10g}")
assert abs(shells[-1][0] / predicted - 1) < .002
assert shells[-1][1] < shells[-2][1] * .26
