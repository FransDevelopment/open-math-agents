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

# Integrate the joint-rate contribution directly. Work with P-I since the scalar
# commutes, then take vacuum matrix elements in the same eight-state basis.
nodes, weights = np.polynomial.legendre.leggauss(6)
nodes, weights = (nodes+1)/2, weights/2
def joint_minus_identity(t, amplitude):
    return t*sum(w*(charge(t*x, amplitude)-unit)/(R-t*x) for x,w in zip(nodes,weights))

def ordered_joint_scaled(t, amplitude):
    value = 0.
    for z, wz in zip(nodes,weights):
        u = z*t
        Pu = joint_minus_identity(u, amplitude)
        for y, wy in zip(nodes,weights):
            Pv = joint_minus_identity(y*u, amplitude)
            value -= wz*wy*t*u*((Pu@Pv-Pv@Pu)[0,0]/1j).real/2
    return value/t**5

for amplitude in (0., 1.):
    m = omega*j1(omega*R)*amplitude
    target = 4*omega**2*((1+2*R*m)**2+omega)/(120*R**2)
    a1, a2 = ordered_joint_scaled(2e-4, amplitude), ordered_joint_scaled(1e-4, amplitude)
    estimate = 2*a2 - a1
    print(f"A={amplitude:g} joint quintic={target:.9f} extrapolated={estimate:.9f}")
    assert abs(estimate/target-1) < 1e-5

# Resolve two independent modes in the common Fock vacuum, displacing the first.
modes = jn_zeros(0, 2)/R
for amplitude in (0., 1.):
    combined_L = 0
    for j, freq in enumerate(modes):
        rim = j1(freq*R)
        mass = 2*R**2*rim**2
        position = (a+a.T)/np.sqrt(2*freq)
        if j == 0:
            position = position + np.sqrt(mass)*amplitude*unit
        op = np.kron(position, unit) if j == 0 else np.kron(unit, position)
        combined_L = combined_L + freq*rim*op/np.sqrt(mass)
    U = np.eye(64) + 2*R*combined_L
    E = (3*np.eye(64)-U@U)/2
    variance = (E@E)[0,0]-E[0,0]**2
    mu = 1+2*R*omega*j1(omega*R)*amplitude
    S = modes.sum()
    expected = mu**2*S + S**2/2
    print(f"A={amplitude:g} two-mode variance={variance:.9f} formula={expected:.9f}")
    assert abs(variance-expected)<1.e-8
