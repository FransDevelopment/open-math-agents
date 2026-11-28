"""Independent real-space quadrature and number-basis check of the cut probe."""

from cmath import exp
from ctypes import CDLL, c_double
from math import cos, exp as real_exp, log, pi, sin, sqrt


def evaluate():
    lib = CDLL(None)
    for name in ("j0", "j1"):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = [c_double], c_double
    lo, hi = 2.0, 3.0
    for _ in range(55):
        mid = (lo + hi) / 2
        if lib.j0(mid) > 0:
            lo = mid
        else:
            hi = mid
    z = (lo + hi) / 2
    r_wall, a = z / 4, z / 16
    n = 8192
    integral = sum(r * lib.j0(4 * r) for k in range(n)
                   for r in [(k + 0.5) * a / n]) * a / n
    overlap = 2 * integral / (a * r_wall * lib.j1(z))
    closed = 2 * lib.j1(z / 4) / (z * lib.j1(z))
    assert abs(overlap - closed) < 2e-10
    angle = z / 2
    assert 0 < angle < pi
    predicted = exp(closed / 8 * exp(-1j * angle))

    # Compute bra/ket Fock coefficients separately; the other outgoing
    # oscillators are in vacuum on the ket and cancel in the normalized ratio.
    alpha, beta = 1j / sqrt(8), 1j * overlap / sqrt(8)
    kin = exp(-abs(alpha)**2 / 2)
    kout = exp(-abs(beta)**2 / 2)
    direct = kin * kout.conjugate()
    vacuum_factors = direct
    for k in range(1, 25):
        kin *= alpha / sqrt(k)
        kout *= beta / sqrt(k)
        direct += kout.conjugate() * exp(-1j * angle * k) * kin
    measured = direct / vacuum_factors
    assert abs(measured - predicted) < 5e-11
    assert predicted.imag < 0 < predicted.conjugate().imag
    print(f"overlap={closed:.12f}  ratio={predicted:.12f}  "
          f"quadrature/Fock error={abs(measured-predicted):.3g}")


def clock_reading(amplitude, slices=4096):
    """Integrate the affine clock from metric and conformal shear separately."""
    lib = CDLL(None)
    for name in ("j0", "j1"):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = [c_double], c_double
    wall = 2.4048255576957728 / 4
    b = wall / 2
    dr = (wall - b) / slices

    def fields(r):
        x, t = 4 * r, 4 * (wall - r)
        j0, j1 = lib.j0(x), lib.j1(x)
        j2 = 2 * j1 / x - j0
        wave = amplitude * j0 * cos(t)
        derivative = 4 * amplitude * (j0 * sin(t) - j1 * cos(t))
        gamma = (8 * amplitude**2 * r**2 *
                 ((j1**2 - j0*j2)*cos(t)**2 + (j0**2+j1**2)*sin(t)**2))
        return wave, derivative, gamma

    wave0, _, gamma0 = fields(b)
    via_metric = via_shear = xi = 0.0
    for k in range(slices):
        r = b + (k + 0.5) * dr
        wave, derivative, gamma = fields(r)
        via_metric += real_exp(2 * (gamma - gamma0 - wave + wave0)) * dr
        dxi = (r/2) * (2*derivative - 1/r)**2 * dr
        via_shear += real_exp(xi + dxi/2) * dr / (2 * sqrt(wall*r))
        xi += dxi
    via_metric /= 2 * sqrt(wall*b)
    assert abs(log(via_metric/via_shear)) < 1e-6
    return via_metric, via_shear


if __name__ == "__main__":
    evaluate()
    for amplitude in (0, 1, -1, 2):
        metric, shear = clock_reading(amplitude)
        if amplitude == 0:
            assert abs(metric - 1/(2*sqrt(2))) < 1e-12
        print(f"A={amplitude}: clock/rho_R={metric:.10f}, "
              f"independent shear={shear:.10f}")
