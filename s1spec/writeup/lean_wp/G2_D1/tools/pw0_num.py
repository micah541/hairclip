# Sampling sanity check of the Lean statement PW0 (NOT a proof; label [est]).  float64, trapezoid on a fine s-grid.
import numpy as np, sympy as sp, math, resource
L2 = math.log(2.0); lo, l28, l350, hi = math.log(14), math.log(28), math.log(350), math.log(700)
cU, pE, al1 = 1.3056, 1.0246, 1.5e-4
abar = 2.140390000000001e-7; e28 = 28.0**-4; Gh00 = 4.3476556357949e3; ac = (1+0.11**2)**-2; r0 = 1.249
kap = [5.84251056371e-9, 1.70282351654e-9, 1e-20]
aminR = (1+0.05**2)**-2; Ky = 1/(4*aminR*0.3034); cbar = 0.25+abar+abar/14
s = sp.Symbol('s'); Vs, Us = sp.symbols('V U')
a_ = lambda p: (1+p**2)**-2
b_ = lambda p: -3*p*(1+p**2)**-3
dqa = sp.cancel(sp.together((a_(Vs)-a_(Us))/(Vs-Us))); dqb = sp.cancel(sp.together((b_(Vs)-b_(Us))/(Vs-Us)))
def build(alpha, uexpr):
    U = cU*alpha*sp.exp(pE*s); V = U + uexpr
    A2 = a_(V); A1 = -a_(V) + b_(V)*(sp.diff(V, s) + sp.diff(U, s))
    A0 = dqa.subs({Vs: V, Us: U})*(sp.diff(U, s, 2) - sp.diff(U, s)) + dqb.subs({Vs: V, Us: U})*sp.diff(U, s)**2
    fs = dict(z=[sp.diff(uexpr, s, k) for k in range(3)], a=[[sp.diff(A, s, r) for r in range(3)] for A in (A0, A1, A2)], V=[V, sp.diff(V, s)], U=[U])
    return fs
def ev(e, x):
    f = sp.lambdify(s, e, 'numpy'); v = f(x)
    return np.full_like(x, float(v)) if np.isscalar(v) or np.ndim(v) == 0 else v
def S_(t): return t**3*(10-15*t+6*t*t)
def polys():
    t = sp.Symbol('t'); g = (t**3*(10-15*t+6*t*t))**2; go = (1-t**3*(10-15*t+6*t*t))**2
    return [sp.lambdify(t, sp.diff(g, t, k), 'numpy') for k in range(4)], [sp.lambdify(t, sp.diff(go, t, k), 'numpy') for k in range(4)]
PG, PO = polys()
def gjets(x):
    """eta^2 and its first three s-derivatives"""
    g = [np.ones_like(x), np.zeros_like(x), np.zeros_like(x), np.zeros_like(x)]
    m = x < l28; t = (x[m]-lo)/L2
    for k in range(4): g[k][m] = PG[k](t)/L2**k
    m = x > l350; t = (x[m]-l350)/L2
    for k in range(4): g[k][m] = PO[k](t)/L2**k
    return g
def integ(f, x): return float(np.sum((f[1:]+f[:-1])*np.diff(x))/2)
def CZ(e, X, a, z):
    a0, a1, a2 = a
    c0 = -12*X[0]*a0[0]*e*z[0]**2 + 2*X[0]*a0[0]*e*z[0]*z[1] + 2*X[0]*a0[0]*e*z[1]**2 + 10*X[0]*a0[1]*e*z[0]**2 - 2*X[0]*a0[1]*e*z[0]*z[1] - 2*X[0]*a0[2]*e*z[0]**2 + 2*X[1]*a0[0]*e*z[0]*z[1]
    c1 = -4*X[0]*a1[0]*e*z[0]*z[1] + 2*X[0]*a1[0]*e*z[1]**2 + X[0]*a1[1]*e*z[1]**2 + 6*X[1]*a1[0]*e*z[0]*z[1] - 3*X[1]*a1[0]*e*z[1]**2 - 2*X[2]*a1[0]*e*z[0]*z[1]
    c2 = (-16*X[0]*a2[0]*e*z[0]*z[1] + 16*X[0]*a2[0]*e*z[1]**2 - 2*X[0]*a2[0]*e*z[2]**2 + 4*X[0]*a2[1]*e*z[0]*z[1] - 3*X[0]*a2[1]*e*z[1]**2 + 28*X[1]*a2[0]*e*z[0]*z[1]
          - 17*X[1]*a2[0]*e*z[1]**2 - 6*X[1]*a2[1]*e*z[0]*z[1] + 2*X[1]*a2[1]*e*z[1]**2 - 14*X[2]*a2[0]*e*z[0]*z[1] + 4*X[2]*a2[0]*e*z[1]**2 + 2*X[2]*a2[1]*e*z[0]*z[1] + 2*X[3]*a2[0]*e*z[0]*z[1])
    return c0 + c1 + c2
# ramp weights (Lean Asm0Src)
def dS2(t): return 600*t**5-2100*t**6+2760*t**7-1620*t**8+360*t**9
def d2(t): return 3000*t**4-12600*t**5+19320*t**6-12960*t**7+3240*t**8
def d3(t): return 12000*t**3-63000*t**4+115920*t**5-90720*t**6+25920*t**7
D10 = lambda t: dS2(t)/L2; D11 = lambda t: -dS2(t)/L2+d2(t)/L2**2; D20 = lambda t: -2*dS2(t)/L2+d2(t)/L2**2
D21 = lambda t: 2*dS2(t)/L2-3*d2(t)/L2**2+d3(t)/L2**3; D30 = lambda t: 3*dS2(t)/L2-3*d2(t)/L2**2+d3(t)/L2**3
rhoR = lambda t: d2(t)/L2**2-10*dS2(t)/L2
D3_10 = lambda t: (600*t**2-2100*t**3+2760*t**4-1620*t**5+360*t**6)/L2
D3_20 = lambda t: -2*D3_10(t)+(3000*t-12600*t**2+19320*t**3-12960*t**4+3240*t**5)/L2**2
def run(name, alpha, uexpr, N=120001):
    x = np.linspace(lo, hi, N); y = np.exp(x); fs = build(alpha, uexpr)
    z = [ev(e, x) for e in fs['z']]; a = [[ev(e, x) for e in row] for row in fs['a']]; V = [ev(e, x) for e in fs['V']]; U = ev(fs['U'][0], x)
    om = 28/y; e = y**-4; g = gjets(x)
    X = [om*g[0], om*(g[1]-g[0]), om*(g[2]-2*g[1]+g[0]), om*(g[3]-3*g[2]+3*g[1]-g[0])]
    R = x <= l28; C = (x >= l28) & (x <= math.log(60)); Sg = (x > math.log(60)) & (x <= l350); O = x > l350
    box = dict(ramp=(np.abs(V[0][R]).max(), np.abs(V[1][R]).max(), np.abs(z[0][R]).max(), np.abs(z[1][R]).max()),
               core=(np.abs(V[0][C]).max(), np.abs(V[1][C]).max(), np.abs(z[0][C]).max(), np.abs(z[1][C]).max()),
               seg=(np.abs(V[0][Sg]).max(), np.abs(V[1][Sg]).max(), np.abs(z[0][Sg]).max(), np.abs(z[1][Sg]).max()),
               O=(np.abs(V[0][O]).max(), np.abs(V[1][O]).max(), np.abs(z[0][O]).max(), np.abs(z[1][O]).max()))
    lim = dict(ramp=(.05, .52, .02, .52), core=(.11, .52, .02, .52), seg=(.15, .52, .161, .61), O=(.5, 1, .662, 1.166))
    okbox = all(all(b <= l for b, l in zip(box[k], lim[k])) for k in box)
    xr = x[R]; tr = (xr-lo)/L2; yr = y[R]; eo = yr**-4*28/yr; z0r, z1r = z[0][R], z[1][R]
    infl_lhs = cbar*integ(om[R]*g[1][R]*z0r**2, xr)
    lhs = infl_lhs + integ(CZ(e, X, a, z), x)
    Finf = np.abs(dS2(tr)/L2*28/yr)
    Fq = (92.443638484606*np.abs(D10(tr))+17.96900133333*np.abs(D11(tr))+40.544867712298*np.abs(D20(tr))+8.3202926016671*np.abs(D21(tr)))*eo + 2258.9502367863*eo*S_(tr)**2 + 83.704656982539*eo*np.abs(rhoR(tr))/2
    Ftop = (20.782212067559*np.abs(D10(tr))+4.0000001111142*np.abs(D20(tr)))*eo
    F01 = 2.0000000555571*np.abs(D30(tr))*eo
    Fy = ((2.0844323071653e-2*np.abs(D3_10(tr))+6.9481076905511e-3*np.abs(D3_20(tr)))/(10-15*tr+6*tr*tr))**2*eo
    src = cbar*integ(Finf*z0r**2, xr)+integ(Fq*z0r**2, xr)+integ(Ftop*z1r**2, xr)+integ(F01*np.abs(z0r*z1r), xr)+Ky*integ(Fy*z0r**2, xr)
    EA = integ(X[0]*z[0]**2, x); M = (x >= l28) & (x <= l350); XA = integ((e*om*z[2]**2)[M], x[M])
    N2 = [integ((z[k][O])**2, x[O]) for k in range(3)]; oh = sum(k_*n for k_, n in zip(kap, N2))
    rhs = e28*Gh00*EA - r0*ac*XA + src + oh
    print('%-28s box_ok=%s lhs=% .4e rhs=% .4e rhs-lhs=% .4e  [rate=%.3e diss=%.3e src=%.3e oh=%.3e] %s' % (name, okbox, lhs, rhs, rhs-lhs, e28*Gh00*EA, r0*ac*XA, src, oh, 'OK' if lhs <= rhs else '**VIOLATION**'))
    return lhs <= rhs, okbox
def bump(amp, s0, w, k, ph=0.0): return amp*sp.exp(-((s-s0)/w)**2)*sp.cos(k*(s-s0)+ph)
tests = []
for al in (al1, 0.0, -al1):
    tag = 'a=%+.1e ' % al
    tests += [(tag+'const 0.018', al, sp.Float(0.018)+0*s),
              (tag+'ramp k=2', al, bump(0.018, math.log(20), 0.25, 2)), (tag+'ramp k=6', al, bump(0.018, math.log(20), 0.25, 6)), (tag+'ramp k=15', al, bump(0.018, math.log(21), 0.2, 15, 1.0)),
              (tag+'ramp edge 14', al, bump(0.018, math.log(15), 0.08, 3)), (tag+'iface 28 k=4', al, bump(0.018, math.log(28), 0.15, 4, 0.7)),
              (tag+'core k=2', al, bump(0.018, math.log(40), 0.3, 2)), (tag+'core k=8', al, bump(0.018, math.log(45), 0.2, 8, 0.5)),
              (tag+'seg k=1', al, bump(0.05, math.log(150), 0.4, 1)), (tag+'seg k=4', al, bump(0.05, math.log(200), 0.3, 4)),
              (tag+'350 iface', al, bump(0.05, math.log(350), 0.15, 3)), (tag+'O k=1', al, bump(0.15, math.log(520), 0.12, 1)), (tag+'O k=5', al, bump(0.1, math.log(500), 0.12, 5, 1.0)),
              (tag+'wide slow', al, 0.015*sp.cos(1.3*s))]
allok = True
for nm, al, ue in tests:
    ok, bx = run(nm, al, ue); allok = allok and ok
print('ALL OK' if allok else 'SOME VIOLATION'); print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
