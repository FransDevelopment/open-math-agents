"""Test the half-cap overlap by quadrature and condition its Gaussian position marginal."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, roots_legendre

R = jn_zeros(0, 1)[0] / 4
T = R / 2
b = R - T
z = jn_zeros(0, 512)
omega = z / R
lam = z / b
sign = np.sign(j1(z))
h = np.sqrt(2) * j0(omega * b) / (R * abs(j1(z)))
overlap = np.sqrt(2) * sign[:, None] * h * lam[:, None] / (
    lam[:, None] ** 2 - omega**2)

nodes, weights = roots_legendre(160)
r = b * (nodes + 1) / 2
def modes(radius):
    return np.sqrt(2) * j0(r[:, None] * z[:24] / radius) / (radius * abs(j1(z[:24])))

numerical = modes(b).T @ ((r * weights * b / 2)[:, None] * modes(R))
assert np.max(abs(overlap[:24, :24] - numerical)) < 2e-12

# Observe the *whole* swept rim with a fixed positive white-noise spectral
# density. Input coordinates are the independent q,p Gaussians at time T.
# The side trace uses exact free phases and a positive Gauss weight.
nt = 72
x, w = roots_legendre(nt)
t = T * (x + 1) / 2
trace = j0((R - t[:, None]) * omega) / (R * abs(j1(z)) * np.sqrt(omega))
phase = (t[:, None] - T) * omega
L = np.sqrt(w * T / 2)[:, None] * np.hstack((trace * np.cos(phase), trace * np.sin(phase)))
info = np.dot(L[:, 0], L[:, 0])
system = np.eye(nt) + L @ L.T
print(f"half-radius overlap max error {abs(overlap[:24,:24]-numerical).max():.2g}; first-mode information {info:.8f}")
M = 8
for N in (16, 32, 64, 128, 256, 512):
    block = slice(M, N)
    S = sum(1 / lam[block])
    wq = sign[block] @ overlap[block] / np.sqrt(2 * omega)
    joint = np.concatenate((wq, np.zeros_like(wq)))
    cov = L @ joint
    V = joint @ joint - cov @ np.linalg.solve(system, cov)
    lower = (h[0] * S)**2 / (omega[0] * (1 + info))
    assert V >= lower * (1 - 2e-12)
    v0 = S / 2
    ratio = V / v0
    print(f"M={M} N={N} conditioned variance ratio={ratio:.5f} "
          f"lower={lower/v0:.5f} retained weight upper={2*np.sqrt(ratio)/(1+ratio):.6f}")
# An independent test of the conditioning inequality includes extreme noise.
rng = np.random.default_rng(831)
for scale in (0, .01, 1, 100):
    L = scale * rng.normal(size=(5, 12))
    w = rng.normal(size=12)
    e = rng.normal(size=12)
    e /= np.linalg.norm(e)
    V = w @ np.linalg.solve(np.eye(12) + L.T @ L, w)
    assert V * (1 + np.linalg.norm(L @ e)**2) >= (w @ e)**2 - 1e-10
print("Independent precision-matrix checks passed.")

# A finite direction in the kernel of four bounded corner responses, with
# nonzero rim trace. Arbitrary coefficients of the four responses drop out.
m = 12
L = rng.normal(size=(4, m)) / np.arange(1, m+1)
trace = h[:m] / np.sqrt(2 * omega[:m])
e = trace - L.T @ np.linalg.solve(L @ L.T, L @ trace)
e /= np.linalg.norm(e)
assert np.linalg.norm(L @ e) < 1e-12 and trace @ e > 0
A = overlap[:, :m] / np.sqrt(2 * omega[:m])
corrected = A - rng.normal(size=(len(lam), 4)) @ L
assert np.allclose(corrected @ e, A @ e, atol=1e-12)
window = slice(256, 512)
observed = sign[window] @ (corrected[window] @ e) / sum(1 / lam[window])
expected = np.sqrt(2) * (trace @ e)
assert abs(observed/expected-1) < .003
print(f"Four regular linear corner responses: measured tail slope {observed:.7f}, predicted {expected:.7f}.")
