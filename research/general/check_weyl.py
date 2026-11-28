"""Exact-mode quadrature and an independent truncated Schrödinger evolution."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import j0, j1, jn_zeros, roots_legendre, factorial

roots = jn_zeros(0, 512)
R = roots[0]/4
T = 0.63*R
nodes, weights = roots_legendre(12)

def coeff(z,t):
    w = z/R
    return -np.exp(1j*w*t)*j0(w*(R-t))/(R*np.sqrt(w)*abs(j1(z)))

def amplitudes(z,end):
    panels = int(np.ceil((z/R)*end/np.pi))
    t = (np.arange(panels)[:,None] + (1+nodes)/2)*end/panels
    q = weights * end/(2*panels)
    base = -1j*coeff(z,t)*q
    balanced = np.sqrt(R-t)*(t/T-.5)
    return np.array([base.sum(), (base*balanced).sum(), (base*(balanced-1)).sum()])

def measure(label,end):
    disp = np.array([amplitudes(z,end) for z in roots])
    moment = np.array([2*(np.sqrt(R)-np.sqrt(R-end)),end**2/(2*T)-end/2])
    target = moment**2/(4*np.pi)
    tails = (np.abs(disp[256:,:2])**2).sum(axis=0)
    print(f"{label}: shell/log2 {tails/np.log(2)}, predicted {target}, overlap {np.exp(-tails/2)}")
    for j in range(2):
        if abs(moment[j]) > 1e-10:
            assert abs(tails[j]/(np.log(2)*target[j])-1) < .01
        else:
            assert tails[j] < 5e-8
    return disp

terminal = measure("endpoint",T)
intermediate = measure("intermediate",T/2)

# Drive the lowest mode with a scalar counterterm and compare phase-optimized
# coherent overlaps for the actual finite-dimensional Schrödinger equation.
dim = 28
a = np.diag(np.sqrt(np.arange(1,dim)),1)
v0 = np.eye(dim,dtype=complex)[:,0]
z = roots[0]
strength = 5
def rhs(t,v):
    c = strength*coeff(z,t)
    return -1j*(c*(a.T@v)+c.conjugate()*(a@v)+0.7*t*v)

solution = solve_ivp(rhs,(0,T),v0,atol=2e-13,rtol=2e-12)
assert solution.success
alpha = strength*terminal[0,0]
n = np.arange(dim)
coherent = np.exp(-abs(alpha)**2/2)*alpha**n/np.sqrt(factorial(n))
v = solution.y[:,-1]
phase = np.vdot(coherent,v)
error = np.linalg.norm(v-phase/abs(phase)*coherent)
print(f"driven oscillator phase-optimized vector error {error:.3g}")
assert error < 2e-10

# A second drive in the same complex mode basis cancels the first drive's
# stationary branch but preserves the nonzero, square-summable residual.
extra = terminal[:,2]
net = terminal[:,0]+extra
assert np.max(abs(net-terminal[:,1])) < 1e-15
print(f"matched-drive tail energy {np.vdot(net[256:],net[256:]).real:.4g}")

# Apply the mode-subspace projector directly to a four-mode coherent product.
# Keep all occupations of the first two modes, retain only the vacuum on 3,4.
alphas = 4*terminal[:4,0]
factors = [np.exp(-abs(h)**2/2)*h**n/np.sqrt(factorial(n)) for h in alphas]
coherent_product = np.einsum('i,j,k,l->ijkl', *factors)
coherent_product[:,:,0,0] = 0
observed = np.vdot(coherent_product,coherent_product).real
predicted = -np.expm1(-np.vdot(alphas[2:],alphas[2:]).real)
print(f"projected omitted probability {observed:.10f}, formula {predicted:.10f}")
assert abs(observed-predicted) < 1e-12
