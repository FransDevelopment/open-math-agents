"""Independent real-space quadrature and number-basis check of the cut probe."""

from cmath import exp
from ctypes import CDLL, c_double
from math import pi, sqrt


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


if __name__ == "__main__":
    evaluate()
