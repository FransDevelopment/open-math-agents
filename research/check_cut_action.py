"""Numerical checks for formulae in CutAction.md; use existing NumPy/SciPy."""
import numpy as np
from scipy.integrate import quad
from scipy.special import j0, j1, jn_zeros

R = jn_zeros(0,1)[0]/4
freq = jn_zeros(0, 2)/R
def integrate(fun, b):
    return quad(fun, 0, b, epsabs=2e-11)[0]

def fields(t,r,A,B):
    a=A*np.cos(freq*t)+(B/freq)*np.sin(freq*t)
    v=-freq*A*np.sin(freq*t)+B*np.cos(freq*t)
    return j0(freq*r)@a, j0(freq*r)@v, (-freq*j1(freq*r))@a

def sigma(t,b,A,B):
    def density(r):
        _, v, w=fields(t,r,A,B)
        return r*(v*v+w*w)
    return integrate(density,b)-fields(t,b,A,B)[0]

def cap(t,b,A,B):
    def dens(r):
        _, v, w=fields(t,r,A,B)
        return r*(2*r*v*w-v)
    return integrate(dens,b)

def action(t,A,B):
    b=R-t
    eta=sigma(0,R,A,B)-sigma(t,b,A,B)
    return -2*(cap(t,b,A,B)-cap(0,R,A,B))+2*b*eta

def volume_rate(t,A,B):
    b=R-t
    return 4*integrate(lambda r:r*fields(t,r,A,B)[1]**2,b)-2*(sigma(0,R,A,B)-sigma(t,b,A,B))

errors=[]
for A,B in [([1,0],[0,0]),([.7,-.3],[-.4,.2]),([-.8,.1],[.2,.5])]:
    A,B=np.array(A),np.array(B)
    for t in R*np.array([.15,.4,.7]):
        h=2e-6
        errors.append(abs((action(t+h,A,B)-action(t-h,A,B))/(2*h)-volume_rate(t,A,B)))
print("Maximum classical action-rate discrepancy across 9 geometries/cuts:",max(errors))
assert max(errors)<2e-7

b=.6*R
t=R-b
def cutoff(n):
    roots=jn_zeros(0,n)
    w=roots/R
    x=w*b
    F=b*b*(j0(x)**2+j1(x)**2)-b/w*j0(x)*j1(x)
    shift=(b*w/2*(1-F/(R*j1(roots))**2)).sum()
    one=(b*np.exp(1j*w*t)*(j0(x)+1j*j1(x))-1j*R*j1(roots))/(R*np.sqrt(w)*np.abs(j1(roots)))
    return shift,np.abs(one@np.conjugate(one))
asymptotic=np.pi*b*(R-b)/(4*R**2)
variance=(np.sqrt(R)-np.sqrt(b))**2/np.pi
values={n:cutoff(n) for n in [64,512,4096]}
for n,(mean,one) in values.items(): print(f"N={n:4d}: mean/N²={mean/n**2:.9f}, one-particle norm²={one:.9f}")
slope=(values[4096][1]-values[512][1])/np.log(8)
print("Predicted mean/N² and logarithmic coefficient:",asymptotic,variance,"measured logarithmic slope:",slope)
assert abs(values[4096][0]/4096**2/asymptotic-1)<.002
assert abs(slope/variance-1)<.004
