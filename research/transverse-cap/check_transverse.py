"""Replay the two local transverse responses using only Python and libm."""
from ctypes import CDLL, c_double
from ctypes.util import find_library
from cmath import exp as complex_exp
from math import cos, exp, log, pi, sin, sqrt


libm = CDLL(find_library("m"))
for name in ("j0", "j1"):
    fn = getattr(libm, name)
    fn.argtypes, fn.restype = [c_double], c_double


def integrate(f, a, b, intervals=2048):
    step = (b-a)/intervals
    odd = sum(f(a+i*step) for i in range(1, intervals, 2))
    even = sum(f(a+i*step) for i in range(2, intervals, 2))
    return (step/3)*(f(a)+4*odd+2*even+f(b))


def first_zero():
    lo, hi = 2.4, 2.42
    assert libm.j0(lo) > 0 > libm.j0(hi)
    for _ in range(48):
        x = (lo+hi)/2
        if libm.j0(x) > 0:
            lo = x
        else:
            hi = x
    return (lo+hi)/2


def free_slope(t):
    def integrand(s):
        x = 4*t*sqrt(1-s*s)
        return exp(2*libm.j0(x))*(-2*libm.j0(x)+4*libm.j1(x)**2)
    return 8*t*integrate(integrand, 0, 1)


def evolved_flat_vector(t, xcenter):
    # Two-dimensional Poisson velocity kernel applied to ∂_x exp(2 J0(4r)).
    # Angular averaging before radial integration differs from the closed Laplacian formula.
    def radial(s):
        radius = t*sqrt(1-s*s)
        def sample(theta):
            x, y = xcenter+radius*cos(theta), radius*sin(theta)
            r = sqrt(x*x+y*y)
            return -8*exp(2*libm.j0(4*r))*libm.j1(4*r)*x/r if r else 0
        return sum(sample(2*pi*k/96) for k in range(96))/96
    return t*integrate(radial, 0, 1, 128)


def exact_vector(t, r):
    return -2*exp(2*libm.j0(4*r)*cos(4*t))*libm.j1(4*r)*sin(4*t)


def moving_side_test(R):
    T = R/2
    def root(n):
        center = (n+0.25)*pi
        lo, hi = center-0.25, center+0.25
        sign = libm.j1(lo)
        assert sign*libm.j1(hi) < 0
        for _ in range(52):
            mid = (lo+hi)/2
            if sign*libm.j1(mid) > 0:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2
    def weight(t):
        b = R-t
        return b*(-4*libm.j1(4*b)*cos(4*t)+4*libm.j0(4*b)*sin(4*t))-0.5
    target = (-libm.j0(4*(R-T))*cos(4*T)-0.5*log(R/(R-T)))/(4*R)
    assert abs(target-integrate(lambda t: weight(t)/(R-t),0,T)/(4*R)) < 1e-12
    for i,j in [(18,31),(65,89),(144,197)]:
        ji, jj = root(i), root(j)
        def dephased(t):
            b = R-t
            mode_product = libm.j1(ji*b/R)*libm.j1(jj*b/R)/(R**2*abs(libm.j0(ji)*libm.j0(jj)))
            return weight(t)*mode_product*complex_exp(1j*((ji+jj)*(t/R-1)+1.5*pi))
        found = integrate(dephased,0,T,8192)
    assert abs(found-target) < 0.004
    print(f"Null-side pair limit {target:.9f}; last free-mode sample {found:.9f}")


if __name__ == "__main__":
    R = first_zero()/4
    T = R/2
    moving_side_test(R)
    exact = -4*exp(2*cos(4*T))*sin(4*T)
    free = free_slope(T)
    h = 1e-5
    free_fd = (evolved_flat_vector(T,h)-evolved_flat_vector(T,-h))/(2*h)
    exact_fd = exact_vector(T,h)/h
    assert -8 < exact < -7 and -11 < free < -10
    assert abs(exact-exact_fd) < 2e-8 and abs(free-free_fd) < 1e-6
    # Off-axis values test the metric equation without differentiating at the axis.
    for t, r in [(R/8,R/5),(R/3,R/4),(T,R/16)]:
        w = exact_vector(t,r)
        dt2 = (exact_vector(t+h,r)-2*w+exact_vector(t-h,r))/h**2
        dr2 = (exact_vector(t,r+h)-2*w+exact_vector(t,r-h))/h**2
        dr = (exact_vector(t,r+h)-exact_vector(t,r-h))/(2*h)
        psi_r = -4*libm.j1(4*r)*cos(4*t)
        psi_t = -4*libm.j0(4*r)*sin(4*t)
        potential = 4*(psi_t**2-psi_r**2)+4*psi_r/r
        assert abs(dt2-dr2-dr/r+w/r**2-potential*w) < 1e-4
    lo, hi = 3.8, 3.9
    for _ in range(48):
        mid = (lo+hi)/2
        if libm.j1(mid) > 0:
            lo = mid
        else:
            hi = mid
    omega = (lo+hi)/(2*R)
    def weight(r):
        return r*libm.j1(omega*r)**2
    def weighted_potential(r):
        if not r:
            return 0
        derivative = -4*libm.j1(4*r)
        return weight(r)*(-4*derivative**2+4*derivative/r)
    k11 = integrate(weighted_potential,0,R)/(omega*integrate(weight,0,R))
    assert k11 < 0
    print(f"First pair Hamiltonian element {-sqrt(2)*k11/4:.10f}")
    print(f"Jacobi slope {exact:.11f}; independent free slope {free:.11f}; "
          f"2D Poisson replay {free_fd:.11f}.")
