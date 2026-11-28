"""Check the one-mode charge commutator directly on the displaced vacuum."""
import numpy as np
from scipy.special import j0, j1, jn_zeros

omega = 4.
R = jn_zeros(0, 1)[0] / omega
D = 2*R**2 * j1(omega*R)**2
a = np.diag(np.sqrt(np.arange(1, 8)), 1)
unit = np.eye(8)
P = 1j*np.sqrt(omega/2)*(a.T-a)

def charge(t, amplitude):
    b = R-t
    w, wr = j0(omega*b), -omega*j1(omega*b)
    cs, sn = np.cos(omega*t), np.sin(omega*t)
    Q = (a+a.T)/np.sqrt(2*omega) + np.sqrt(D)*amplitude*unit
    L = ((-omega*w*sn-wr*cs)*Q + (w*cs-wr*sn/omega)*P)/np.sqrt(D)
    return unit - 2*b*L - 2*b**2*(L@L)

for amplitude in (0., 1.):
    E0 = charge(0, amplitude)
    def moment(t):
        Et = charge(t, amplitude)
        return ((E0@Et - Et@E0)[0, 0]/1j).real
    m = omega*j1(omega*R)*amplitude
    expected = 4*omega**2*((1+2*R*m)**2+omega)
    h = 1.e-6
    measured = (4*moment(h)-moment(2*h))/(2*h)
    print(f"A={amplitude:g} expected={expected:.9f} measured={measured:.9f}")
    assert abs(measured-expected) < 1.e-5

# Positive Bessel zeros give the fifth-power growth of the short-time coefficient.
n = 4096
frequencies = jn_zeros(0, n)/R
scaled = 4*np.sum(frequencies**2)*(1+frequencies.sum())/n**5
limit = 2*np.pi**3/(3*R**3)
print(f"N={n}, scaled derivative={scaled:.9f}, limiting coefficient={limit:.9f}")
assert abs(scaled/limit-1) < .001
