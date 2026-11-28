"""Replay the geometric shear test on the order-one Einstein–Rosen Jacobi field."""
import cmath
import ctypes
import ctypes.util
import math

lib = ctypes.CDLL(ctypes.util.find_library("m") or None)
for name in ("j0", "j1"):
    fn = getattr(lib, name)
    fn.argtypes, fn.restype = [ctypes.c_double], ctypes.c_double
j0, j1 = lib.j0, lib.j1
R = 2.404825557695773 / 4
windows = ((0.10*R, 0.23*R), (0.26*R, 0.40*R))


def bump(t, window):
    lo, hi = window
    x = (2*t-lo-hi)/(hi-lo)
    if abs(x) >= 1:
        return 0., 0.
    g = math.exp(1-1/(1-x*x))
    return g, -4*x*g/((hi-lo)*(1-x*x)**2)


def mode(n):
    z = (n+0.25)*math.pi
    for _ in range(4):
        z -= j1(z)/(j0(z)-j1(z)/z)
    return z/R, z-3*math.pi/4, math.sqrt(2)/(R*abs(j0(z)))


def potential(t, r):
    pr = -4*j1(4*r)*math.cos(4*t)
    pt = -4*j0(4*r)*math.sin(4*t)
    return 4*(pt*pt-pr*pr+pr/r)


def traces(n, cells, coupled):
    # x=R-r-t, z=R-r+t. On x=0 the sample times are z/2.
    k, phase, norm = mode(n)
    h = 2*windows[-1][1]/cells
    dt = h/2
    free_space = [math.sqrt(R-i*h/2)*norm*j1(k*(R-i*h/2))
                  for i in range(2*cells+1)]
    time_phase = [cmath.exp(1j*k*i*dt) for i in range(cells+1)]
    corrections = [0j]*(cells+1)
    if coupled:
        # The correction has zero Cauchy data. Integrate 4*y_xz=-Q*y
        # by a characteristic diamond for Q*correction + V*y_free.
        prev2 = [0j]*(cells+1)
        prev = [h*h/8*potential(0,R-(i+.5)*h)*free_space[2*i+1]
                for i in range(cells)]
        corrections[1] = prev[0]
        for d in range(2,cells+1):
            cur = []
            for i in range(cells+1-d):
                r = R-(2*i+d)*dt
                v = potential((d-1)*dt,r)
                forcing = (v-0.75/r**2)*(prev[i]+prev[i+1])/2
                forcing += v*free_space[2*i+d]*time_phase[d-1]
                cur.append(prev[i]+prev[i+1]-prev2[i+1]+h*h/4*forcing)
            corrections[d] = cur[0]
            prev2, prev = prev, cur
    output = []
    for window in windows:
        total = 0j
        moment = 0.
        for i, corr in enumerate(corrections):
            t, b = i*dt, R-i*dt
            g, dg = bump(t,window)
            w = (free_space[i]*time_phase[i]+corr)/math.sqrt(2*k*b)
            total -= dt*dg*w/2
            moment += dt*g/(8*math.sqrt(R)*b**1.5)
        output.append((math.sqrt(k)*cmath.exp(-1j*phase)*total,moment))
    return output


if __name__ == "__main__":
    last = None
    for n in (256,512,1024):
        out = traces(n,32*n,False)
        raw_error = max(abs(z/L-1) for z,L in out)
        compensated = abs(out[0][0]/out[0][1]-out[1][0]/out[1][1])
        print(f"free n={n} relative raw error={raw_error:.6g}, compensated={compensated:.6g}")
        if last is not None:
            assert raw_error < last
        assert raw_error < .04
        last = raw_error
    results = [traces(256,c,True) for c in (900,1800)]
    delta = max(abs(a[0]-b[0])/b[1] for a,b in zip(*results))
    raw = max(abs(z/L-1) for z,L in results[-1])
    print(f"coupled n=256 refinement={delta:.6g}, relative raw error={raw:.6g}")
    assert delta < .015 and raw < .4
