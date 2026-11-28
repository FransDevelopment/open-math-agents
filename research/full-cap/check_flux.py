"""Compare the complete disk symplectic form with its null-rim flux in incoming labels."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, roots_legendre

z = jn_zeros(0, 3)
R = z[0] / 4
omega = z / R
G = R**2 * j1(z)**2 / 2
nodes, weights = roots_legendre(50)


def profiles(t, r):
    t = np.broadcast_to(t, np.broadcast(t, r).shape)[..., None]
    r = np.broadcast_to(r, t.shape[:-1])[..., None]
    c, s = np.cos(omega*t), np.sin(omega*t)
    radial = j0(omega*r) / np.sqrt(G)
    dradial = -omega*j1(omega*r) / np.sqrt(G)
    return (np.concatenate((radial*c, radial*s/omega), axis=-1),
            np.concatenate((-radial*omega*s, radial*c), axis=-1),
            np.concatenate((dradial*c, dradial*s/omega), axis=-1))


def wedge_integral(u, v, w):
    matrix = u.T @ (w[:, None] * v)
    return matrix - matrix.T


def disk(t):
    b = R-t
    r = b*(nodes+1)/2
    u, ut, _ = profiles(t, r)
    return wedge_integral(u, ut, weights*r*b/2)


full = disk(0.)
for fraction in (.15, .5, .82):
    T = fraction*R
    b = R-T
    s = T*(nodes+1)/2
    u, ut, ur = profiles(s, R-s)
    flux = wedge_integral(u, ut-ur, weights*(R-s)*T/2)
    sl = disk(T)
    expected = b*b*(j0(omega*b)**2+j1(omega*b)**2)/(2*G)
    assert np.allclose(sl.diagonal(3), expected, atol=1e-12)
    defect = np.max(abs(sl+flux-full))
    print(f"T/R={fraction:g}, first-mode disk weight={sl[0,3]:.10f}, "
          f"missing={flux[0,3]:.10f}, six-dimensional balance error={defect:.2g}")
    assert np.all((expected > 0) & (expected < 1))
    assert defect < 2e-12

# The energy identity tests injectivity on a full three-mode phase space.
def energy(t):
    b = R-t
    r = b*(nodes+1)/2
    _, ut, ur = profiles(t,r)
    w = weights*r*b/2
    return ut.T @ (w[:,None]*ut) + ur.T @ (w[:,None]*ur)

initial = energy(0.)
for fraction in (.15,.5,.82):
    T = fraction*R
    t = T*(nodes+1)/2
    _, ut, ur = profiles(t,R-t)
    L = ut-ur
    side = L.T @ ((weights*(R-t)*T/2)[:,None]*L)
    err = np.max(abs(energy(T)+side-initial))/np.max(abs(initial))
    print(f"T/R={fraction:g}, relative energy-matrix error={err:.2g}")
    assert err < 2e-12

# Smooth terminal Cauchy data in the discarded annulus: both restricted
# perturbations and all their boundary jets vanish for the limiting bump.
radial_nodes, radial_weights = roots_legendre(400)
r = (radial_nodes+1)*R/2
measure = radial_weights*r*R/2
xi = (r/R-.75)/.12
bump = np.zeros_like(r)
inside = np.abs(xi)<1
bump[inside] = np.exp(1-1/(1-xi[inside]**2))
eigen = jn_zeros(0,128)
profiles_R = j0(np.outer(r/R,eigen))/(R*np.abs(j1(eigen))/np.sqrt(2))
coeff = profiles_R.T @ (measure*bump)
disk_r = (radial_nodes+1)*R/4
disk_measure = radial_weights*disk_r*R/4
profiles_half = j0(np.outer(disk_r/R,eigen))/(R*np.abs(j1(eigen))/np.sqrt(2))
for count in [8,32,128]:
    projected = profiles_half[:,:count] @ coeff[:count]
    leakage = disk_measure @ (projected**2)/(coeff[:count] @ coeff[:count])
    print(f"annular pair N={count}, fraction of symplectic pairing on disk={leakage:.3g}")
assert leakage < 1e-7
