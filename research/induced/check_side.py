"""Compare a physical annulus oscillator with its smeared swept-rim reconstruction."""
import numpy as np
from scipy.special import jn_zeros, j0, j1, roots_legendre

z = jn_zeros(0, 768)
R = z[0] / 4
T = b = R / 2
omega = z / R
normal = np.sqrt(2) / (R * abs(j1(z)))
def basis(rad):
    return j0(rad[:, None] * omega) * normal
def bump(x):
    return np.exp(-4 / (1-x*x))
nodes, weights = roots_legendre(256)
# Smooth, strictly positive inside its support and identically zero outside.
r = R * (.715 + .055 * nodes)
mass = r * weights * R * .055
chi = bump(nodes)
chi /= np.sqrt(mass @ chi**2)
coeff = (mass * chi) @ basis(r)
A = sum(coeff**2 / omega)
B = sum(coeff**2 * omega)
print(f"Captured unit L² norm defect {abs(np.dot(coeff, coeff)-1):.3g}")
assert abs(np.dot(coeff, coeff) - 1) < 2e-11
assert A*B > 1.1
print(f"Annulus 0.66R–0.77R: AB={A*B:.8f}, optimal Gaussian side-ray weight={2/(1+np.sqrt(A*B)):.8f}.")
t_nodes, t_weights = roots_legendre(900)
t = T * (1+t_nodes)/2
rad = R-t
u = basis(rad)
ur = -j1(rad[:, None]*omega)*omega*normal
phase = (t[:, None]-T)*omega
c, s = np.cos(phase), np.sin(phase)
# Terminal solutions v_Q=(0,χ), v_P=(-χ,0) at time T.
Qrim = (u*s/omega) @ coeff
QP = ((u*c) - ur*s/omega) @ coeff
Prim = -(u*c) @ coeff
PP = (u*s*omega + ur*c) @ coeff
Y = np.column_stack((2*rad*QP-Qrim, 2*rad*PP-Prim))
quad = T * t_weights/2
moments = (quad/np.sqrt(rad)) @ Y
tests = np.concatenate((u[:, :4]*c[:, :4], u[:, :4]*s[:, :4]/omega[:4]), axis=1)
direct = np.zeros((8,2))
direct[:4,0] = coeff[:4]
direct[4:,1] = coeff[:4]
error = max(abs((tests.T @ (quad[:,None]*Y) - direct).ravel()))
print(f"Swept side vs terminal annulus, eight modes: max error {error:.3g}; zero moment error {max(abs(moments)):.3g}.")
assert error < 3e-8 and max(abs(moments)) < 3e-8

# Independently integrate the complete quadratic action on the orthogonal
# two-particle states |2_j>. Includes all endpoint and swept-side terms.
modes = 256
zeros = z[:modes]
freq = omega[:modes]
denom = 2*R**2*j1(zeros)**2
arg = rad[:, None]*freq
v = j0(arg) / np.sqrt(denom)
deriv = -j1(arg)*freq / np.sqrt(denom)
I = rad[:, None]**2*(j0(arg)**2+j1(arg)**2)/(2*denom)
kernel = -2*freq*I + rad[:, None]*v*deriv/freq
coef = quad @ (np.exp(2j*t[:,None]*freq)*kernel)
model = 1j*((R-T)*np.exp(2j*freq*T)-(R+T))/(4*R)
assert max(abs(coef[-40:]-model[-40:])) < .001
slope = 2*np.mean(abs(coef)**2)
assert abs(slope - 5/16) < .005
print(f"At half radius, 256-mode same-mode pair weight/N={slope:.6f}; target 5/16={5/16:.6f}.")
