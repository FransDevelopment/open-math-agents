"""Compare coordinate Ricci + endpoint actions with the reduced history action."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, roots_legendre

nodes, weights = roots_legendre(10)
def integral(fun,length):
    return length/2 * sum(q*fun(length*(1+x)/2) for x,q in zip(nodes,weights))

def fields(t,r):
    p = .17*np.cos(1.2*t)*(1+.1*r*r)
    pt = -.204*np.sin(1.2*t)*(1+.1*r*r)
    pr = .034*r*np.cos(1.2*t)
    g = r*r*(.2+.03*t+.01*r*r)
    gt = .03*r*r
    gr = 2*r*(.2+.03*t+.02*r*r)
    return p,pt,pr,g,gt,gr

def christoffel(t,r):
    p,pt,pr,g,gt,gr = fields(t,r)
    metric = np.array([-np.exp(2*(g-p)),np.exp(2*(g-p)),np.exp(2*p),r*r*np.exp(-2*p)])
    dg = np.zeros((4,4,4),dtype=metric.dtype)
    dg[0] = np.diag(metric*np.array([2*(gt-pt),2*(gt-pt),2*pt,-2*pt]))
    dg[1] = np.diag(metric*np.array([2*(gr-pr),2*(gr-pr),2*pr,2/r-2*pr]))
    # dg[i,j,k] denotes partial_i g_jk; connection indices are (upper,lower,lower).
    gamma = (dg.transpose(2,0,1)+dg.transpose(2,1,0)-dg)/(2*metric[:,None,None])
    return metric,gamma

def density(t,r):
    metric,G = christoffel(t,r)
    dG = np.zeros((4,4,4,4))
    step = 1e-22j
    dG[0] = christoffel(t+step,r)[1].imag/step.imag
    dG[1] = christoffel(t,r+step)[1].imag/step.imag
    ricci = (np.einsum('kkab->ab',dG)-np.einsum('bkak->ab',dG)
             +np.einsum('kkl,lab->ab',G,G)-np.einsum('kbl,lak->ab',G,G))
    return np.sqrt(-metric.prod())*(ricci.diagonal()/metric).sum()

R,T = 1.,.56
p0,_,_,g0,_,_ = fields(0,R)
def eta(t):
    p,_,_,g,_,_ = fields(t,R-t)
    return g0-p0-(g-p)
def cap(t):
    def integrand(r):
        _,pt,_,_,gt,_ = fields(t,r)
        return r*(gt-pt)
    return integral(integrand,R-t)
def reduced(t):
    def wave(r):
        _,pt,pr,_,_,_ = fields(t,r)
        return 2*r*(pt**2-pr**2)
    return integral(wave,R-t)+2*(fields(t,R-t)[3]-eta(t))
action = integral(lambda t: integral(lambda r: density(t,r),R-t),T)
action += -2*(cap(T)-cap(0))+2*(R-T)*eta(T)
reduced_action = integral(reduced,T)
print(f"off-shell EH+GHY+joint={action:.12f}, wave+rim={reduced_action:.12f}")
assert abs(action-reduced_action) < 1e-10

# At first order about flat space this standing wave vanishes on the final
# slice and at the initial Dirichlet rim but has nonzero null-side work.
w = jn_zeros(0,1)[0]/R
def trace(t):
    return j0(w*(R-t))*np.sin(w*(T-t))
history = -2*integral(trace,T)
def p_t(t,r):
    return -w*j0(w*r)*np.cos(w*(T-t))
def direct_linear(t):
    return -integral(lambda r: r*p_t(t,r),R-t)
joint = 2*(R-T)*(trace(T)-trace(0))
direct = -2*(direct_linear(T)-direct_linear(0))+joint
print(f"endpoint rim fields {trace(0):.3g}, {trace(T):.3g}; joint={joint:.3g}, cap={direct:.10f}, history={history:.10f}")
assert abs(direct-history) < 1e-12 and history < -.001
