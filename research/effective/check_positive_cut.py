"""Check the half-radius rate projection on two truncated oscillators."""
import numpy as np
from scipy.special import j0, j1, jn_zeros

roots = jn_zeros(0, 8192)
R = roots[0]/4
T = R/2
omega = roots[:2]/R
D = 2*R**2*j1(roots[:2])**2
level = 4
identity = np.eye(level)
lower = np.diag(np.sqrt(np.arange(1, level)), 1)
lowers = [np.kron(lower,identity), np.kron(identity,lower)]
Q = [(a+a.T)/np.sqrt(2*w) for a,w in zip(lowers,omega)]
P = [1j*(a.T-a)*np.sqrt(w/2) for a,w in zip(lowers,omega)]
nodes, weights = np.polynomial.legendre.leggauss(24)

def derivatives(t, r):
    dt, dr = 0, 0
    for w, mass, q, p in zip(omega, D, Q, P):
        co, si = np.cos(w*t), np.sin(w*t)
        dt += j0(w*r)*(-w*si*q+co*p)/np.sqrt(mass)
        dr += -w*j1(w*r)*(co*q+si*p/w)/np.sqrt(mass)
    return dt, dr

eta, kinetic = 0, 0
for node, weight in zip(nodes, weights):
    t = T*(node+1)/2
    b = R-t
    dt, dr = derivatives(t,b)
    L = dt-dr
    eta += T*weight/2*(b*(L@L)+L)
    r = (R-T)*(node+1)/2
    dt, _ = derivatives(T,r)
    kinetic += (R-T)*weight/2*r*(dt@dt)

one = [level,1]
expected = -np.exp(1j*omega*T)*j0(omega*(R-T))/(R*np.sqrt(omega)*abs(j1(roots[:2])))
for name, operator in [('paired',np.eye(level**2)-2*eta), ('action rate',4*kinetic-2*eta)]:
    err = np.max(np.abs(operator[one,0]-expected))
    print(f"{name} maximum complex coefficient error {err:.3g}")
    assert err < 1e-12

variances = j0(roots/2)**2/(R*roots*j1(roots)**2)
slope = variances[4096:].sum()/np.log(2)
target = 1/(np.pi*R)
print(f"dyadic slope {slope:.10f}, target {target:.10f}")
assert abs(slope/target-1) < 3e-5
