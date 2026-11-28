"""Check the cap-to-cavity primitive and the completed charge on unrestricted mode variations."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, roots_legendre

z = jn_zeros(0, 6)
R = z[0]/4
freq = z/R
normal = np.sqrt(2)/(R*abs(j1(z)))
x, w = roots_legendre(90)

def fields(t, r):
    u = j0(r[:, None]*freq)*normal
    ur = -j1(r[:, None]*freq)*(normal*freq)
    c, s = np.cos(freq*t), np.sin(freq*t)
    return [np.hstack((u*c, u*s/freq)), np.hstack((-u*s*freq, u*c)),
            np.hstack((ur*c, ur*s/freq))]

def integrals(t, lo, hi):
    r = (lo+hi)/2 + (hi-lo)/2*x
    Q, V, D = fields(t, r)
    weights = (r*w*(hi-lo)/2)[:, None]
    return V.T @ (weights*V), D.T @ (weights*D), Q.T @ (weights*V)

full = np.diag(np.r_[freq**2, np.ones_like(freq)])
for T in (.17*R, .5*R, .87*R):
    action_diff = np.zeros_like(full)
    side_quadratic = np.zeros_like(full)
    cap_linear = np.zeros(len(full))
    hsum = np.zeros(len(full))
    flux = np.zeros_like(full)
    for tau, weight in zip((x+1)*T/2, w*T/2):
        b = R-tau
        Q, V, D = (v[0] for v in fields(tau, np.array([b])))
        L = V-D
        K, W, _ = integrals(tau, 0, b)
        Ke, We, _ = integrals(tau, b, R)
        # Direct constrained cap action minus full-cavity action, in ψ normalization.
        action_diff += weight*(4*(K+W)-2*full-2*(Ke-We))
        cap_linear -= weight*2*Q
        flux += weight*b*np.outer(L,L)
        side_quadratic += weight*(np.outer(Q,Q)-4*(T-tau)*b*np.outer(L,L))
        hsum += weight*Q
    b = R-T
    K, W, _ = integrals(T,0,b)
    _, _, C = integrals(T,b,R)
    Q = fields(T,np.array([b]))[0][0]
    endpoint = 2*T*full-(C+C.T)+b*np.outer(Q,Q)+side_quadratic
    scale = np.max(abs(full))
    balance = np.max(abs(K+W+flux-full))/scale
    error = np.max(abs(endpoint-action_diff))/scale
    assert balance < 3e-13 and error < 3e-13
    assert np.max(abs(cap_linear+2*hsum)) < 2e-15
    print(f"T/R={T/R:.2f}: charge matrix error {balance:.2g}, action matrix error {error:.2g}")

# Back-propagated unit terminal velocity of the first mode.
T=R/2
s=(x+1)*T/2
h=-normal[0]*j0(freq[0]*(R-s))*np.sin(freq[0]*(T-s))/freq[0]
assert (h<0).all()
print(f"First-mode derivative of the endpoint phase in the terminal velocity direction {-2*np.dot(w*T/2,h):.9f}")

# Verify a chain of energy projections on a superposition including a rejected high mode.
energy = np.array([0, freq[0], 2*freq[0], freq[2], freq[5]])
state = np.array([1, 2j, -1j, 3, 2-1j])
state /= np.linalg.norm(state)
P = energy <= 2*freq[0]
path = state.copy()
for dt in (.05,.09,.11):
    path *= np.exp(-1j*energy*dt)
    path *= P
expected = P*state*np.exp(-1j*energy*.25)
assert np.linalg.norm(path-expected) < 1e-14
lost = np.linalg.norm((1-P)*state)**2
assert lost <= np.dot(energy,abs(state)**2)/(2*freq[0])
print(f"Joint energy cuts: three cuts vs one residual {np.linalg.norm(path-expected):.2g}.")
