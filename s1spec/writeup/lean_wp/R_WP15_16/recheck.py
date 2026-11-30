"""Independent recheck for the R_WP15_16 statement review (Nov 25, 2026).  Read-only on inputs.
Parses the coefficient defs from the Lean source text (not from the pickle), derives F_curv again from the geometry
of the normal graph with a derivation that does not use graph_struct.py, and checks:
 A  Lean c000..c300  ==  my (J/al)(-kappa_ss) coefficients          (exact, modulo Ji^2 (al^2+u1^2) = 1)
 B  Lean c000..c300  ==  graph_struct.pkl                           (exact, structural)
 C  Lean d100,d010,d200,d110,d300,cq,d000 == coefficients of F(u0+w)-F(u0)-Lw with the FULL Lop (exact)
 D  d/d eps Fgr(eps*W)|_0 == Lop(W) for free k,m,p,q                (exact)
 E  (J/al)<V,N> with V = -kss N + (1/4-a) Gamma + b e1  ==  Fgr + Gmod(a, -b)   (exact)
 F  F(0)=0;  (Lw)' = L1 g + c0' w  (I9)"""
import re, sys, pickle, hashlib, sympy as sp
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/GraphOpDefs.lean'
PKL = '/home/claude/s1spec/step3nl_v4c/graph_struct.pkl'
src = open(LEAN, encoding='utf-8').read()
print('GraphOpDefs.lean sha256', hashlib.sha256(src.encode('utf-8')).hexdigest())
Ji, al, k, m, p, q, u0, u1, u2, u3, u4 = sp.symbols('Ji al k m p q u0 u1 u2 u3 u4')
ns = dict(Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u0, u1=u1)
LC = {}
for name in ('c000', 'c001', 'c010', 'c100', 'c110', 'c200', 'c300'):
    mm = re.search(r'def %s \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*)\n' % name, src)
    body = mm.group(1).strip().replace('^', '**')
    LC[tuple(int(c) for c in name[1:])] = sp.sympify(body, locals=ns, rational=True)
print('parsed Lean coefficients:', sorted(LC))

# ---- my derivation: frame components.  g' = A T + B nu, A = al = 1-k u, B = u';  T' = k nu, nu' = -k T, i T = nu.
s = sp.Symbol('s')
kf, mf, pf, qf, uf = [sp.Function(n)(s) for n in ('k', 'm', 'p', 'q', 'u')]
Jf = sp.Function('J')(s)
def Dd(e):
    e = sp.diff(e, s)
    e = e.subs(sp.Derivative(Jf, s), ((1 - kf*uf) * sp.diff(1 - kf*uf, s) + sp.diff(uf, s) * sp.diff(uf, s, 2)) / Jf)
    e = e.subs({sp.Derivative(pf, s): -kf*qf, sp.Derivative(qf, s): 1 + kf*pf, sp.Derivative(mf, s): pf/4})
    e = e.subs(sp.Derivative(kf, s), mf)
    return e
A = 1 - kf*uf; B = sp.diff(uf, s)
g2T = Dd(A) - kf*B; g2n = Dd(B) + kf*A          # g'' = g2T T + g2n nu
kap = (A*g2n - B*g2T) / Jf**3                    # <g'', i g'>/|g'|^3, i g' = A nu - B T
ks = Dd(kap) / Jf
kss = Dd(ks) / Jf
Fc = sp.together((Jf / A) * (-kss))
jets = {sp.Derivative(uf, (s, 4)): u4, sp.Derivative(uf, (s, 3)): u3, sp.Derivative(uf, (s, 2)): u2, sp.Derivative(uf, s): u1}
def tosym(e):
    e = e.subs(jets).subs(uf, u0).subs({kf: k, mf: m, pf: p, qf: q})
    return e
Fc = tosym(Fc)
assert not Fc.has(sp.Derivative), 'underived term left'
Jsym = sp.Symbol('Jsym')
Fc = Fc.subs(Jf, Jsym)
FL = sum(c * u2**i * u3**j * u4**l for (i, j, l), c in LC.items())
def zero_mod_J(e):
    """e rational in Jsym, Ji, al, ...; True iff e == 0 when Ji = 1/Jsym, Jsym^2 = al0^2+u1^2, al = 1-k u0."""
    e = e.subs({Ji: 1/Jsym, al: 1 - k*u0})
    num, den = sp.fraction(sp.together(e))
    num = sp.expand(num)
    P = sp.Poly(num, Jsym)
    R2 = sp.expand((1 - k*u0)**2 + u1**2)
    ev = 0; od = 0
    for (d,), c in P.terms():
        if d % 2 == 0: ev += c * R2**(d//2)
        else: od += c * R2**((d-1)//2)
    return sp.expand(ev) == 0 and sp.expand(od) == 0
okA = zero_mod_J(Fc - FL)
print('A  Lean F_curv == independent (J/al)(-kss):', okA)
# sanity that the test can fail
print('   (negative control, c300 perturbed):', zero_mod_J(Fc - FL - Ji**8 * u2**3))

GS = pickle.load(open(PKL, 'rb'))
okB = set(GS) == set(LC) and all(sp.expand(sp.together(GS[mon] - LC[mon]).as_numer_denom()[0]) == 0 for mon in GS)
print('B  Lean coefficients == graph_struct.pkl:', okB, ' pkl sha256', hashlib.sha256(open(PKL, 'rb').read()).hexdigest()[:16])

# ---- C: the d's as typed in GraphOpDefs.lean:133-153 (transcribed by hand here), against N = F(u0+w)-F(u0)-L w
U0, U1, a0, a1, a2, a3, a4, w0, w1, w2, w3, w4 = sp.symbols('U0 U1 a0 a1 a2 a3 a4 w0 w1 w2 w3 w4')
def Cof(mon, V0, V1): return LC[mon].subs({Ji: Jsym, al: 1 - k*V0, u0: V0, u1: V1}, simultaneous=True)   # Jsym here stands for Ji at (V0,V1)
def Fgr(V0, V1, V2, V3, V4, Js):
    return sum(Cof(mon, V0, V1).subs(Jsym, Js) * V2**mon[0] * V3**mon[1] * V4**mon[2] for mon in LC) + (p + V0 - V1*q/(1 - k*V0))/4
c0 = sp.Rational(1, 4) - 3*m**2 - k*p; l1 = 5*k*m + q/4
Lop = lambda W0, W1, W2, W3, W4: -W4 - k**2*W2 - l1*W1 + c0*W0
JU, Ja = sp.symbols('JU Ja')       # Ji at (U0,U1) = (a0+w0, a1+w1) and at (a0,a1); opaque (no relation used)
Nop = Fgr(U0, U1, a2+w2, a3+w3, a4+w4, JU) - Fgr(a0, a1, a2, a3, a4, Ja) - Lop(w0, w1, w2, w3, w4)
C = lambda mon: Cof(mon, U0, U1).subs(Jsym, JU)
d100 = C((1,0,0)) + 2*C((2,0,0))*a2 + C((1,1,0))*a3 + 3*C((3,0,0))*a2**2 + k**2
d010 = C((0,1,0)) + C((1,1,0))*a2
d200 = C((2,0,0)) + 3*C((3,0,0))*a2
d110 = C((1,1,0)); d300 = C((3,0,0)); cq = 1 - JU**4
d000 = Fgr(U0, U1, a2, a3, a4, JU) - Fgr(a0, a1, a2, a3, a4, Ja) - c0*w0 + l1*w1
Nlow = d010*w3 + d100*w2 + d200*w2**2 + d110*w2*w3 + d300*w2**3 + d000
diff = sp.together(Nop - cq*w4 - Nlow)
okC = sp.expand(sp.fraction(diff)[0]) == 0
print('C  N = c w4 + N_low with the Lean d-formulas and the full Lop:', okC)
# verifier form (pb_nlin.py:13-27): Poly coefficients + dU0, dU1 pieces
Pw = sp.Poly(sp.expand(sp.together(Fgr(U0, U1, a2+w2, a3+w3, a4+w4, JU) - (-w4 - k**2*w2) - Fgr(U0, U1, a2, a3, a4, JU)).as_numer_denom()[0]), w2, w3, w4)
den = sp.together(Fgr(U0, U1, a2+w2, a3+w3, a4+w4, JU) - (-w4 - k**2*w2) - Fgr(U0, U1, a2, a3, a4, JU)).as_numer_denom()[1]
mine = {(1,0,0): d100, (0,1,0): d010, (2,0,0): d200, (1,1,0): d110, (3,0,0): d300, (0,0,1): cq}
okC2 = set(Pw.monoms()) == set(mine)
for mon, c in zip(Pw.monoms(), Pw.coeffs()):
    okC2 = okC2 and sp.expand(sp.together(c/den - mine[mon]).as_numer_denom()[0]) == 0
print('C2 verifier Poly(w2,w3,w4) coefficients == Lean cq, d100, d010, d200, d110, d300:', okC2, sorted(Pw.monoms()))
okC3 = sp.simplify(d110 - 10*JU**6*U1) == 0 and sp.simplify(d300 - 3*JU**6*(1 - 6*JU**2*U1**2)) == 0
print('C3 closed forms d110 = 10 J^-6 U1, d300 = 3 J^-6 (1 - 6 J^-2 U1^2):', okC3)

# ---- D: linearisation of Fgr at the zero jet, Ji = ((1-k u0)^2+u1^2)^(-1/2) explicit
eps = sp.Symbol('eps'); W = sp.symbols('W0:5')
Jexp = 1/sp.sqrt((1 - k*eps*W[0])**2 + (eps*W[1])**2)
Feps = Fgr(eps*W[0], eps*W[1], eps*W[2], eps*W[3], eps*W[4], Jexp)
lin = sp.diff(Feps, eps).subs(eps, 0)
okD = sp.simplify(lin - Lop(*W)) == 0
print('D  d/d eps Fgr(eps W)|_0 == Lop(W) (free k, m, p, q):', okD)
print('   F(0) =', sp.simplify(Feps.subs(eps, 0)))
quad4 = sp.simplify(sp.diff(Feps, eps, 2).subs(eps, 0)/2).expand().coeff(W[4])
print('   quadratic part, coefficient of W4 (c = 1 - J^-4 to first order = -4 k W0):', sp.factor(quad4))

# ---- E: sign of b.  V = -kss N + (1/4-a) Gamma + b e1 (U1:139, frame b, xi' = -lam b); N = (al nu - u' T)/J;
# Gamma = Gamma1 + u nu, <Gamma1,nu> = p, <Gamma1,T> = q, <e1,T> = cos th, <e1,nu> = -sin th (nu = iT, T = e^{i th}).
a_, b_, cs, sn = sp.symbols('a b cs sn')
alg = 1 - k*u0
ipGN = (alg*(p + u0) - u1*q)/Jsym               # <Gamma, N>
ipeN = (alg*(-sn) - u1*cs)/Jsym                 # <e1, N>
FLs = FL.subs({Ji: 1/Jsym, al: alg})
kss_s = -(alg/Jsym)*FLs                         # graphGeom: kss = -(al/J) F_curv
ut = (Jsym/alg)*(-kss_s + (sp.Rational(1,4) - a_)*ipGN + b_*ipeN)
Gmod = lambda a, b: -a*(p + u0 - u1*q/alg) + b*(sn + u1*cs/alg)
rhs_graph = FLs + (p + u0 - u1*q/alg)/4
okE = sp.simplify(ut - (rhs_graph + Gmod(a_, -b_))) == 0
okEbad = sp.simplify(ut - (rhs_graph + Gmod(a_, b_))) == 0
print('E  (J/al)<V,N> == F + Gmod(a, -b_frame):', okE, '   with +b_frame:', okEbad)
# M consistency: M = -beta psi3 - 2 alpha beta h2 - a psi1 - b psi2 + a A1 + b B1, psi1 = p, psi2 = <1,nu> = -sn
bg = sp.Symbol('bg')
Mmod = -a_*p - bg*(-sn) + a_*(-u0 + u1*q/alg) + bg*(u1*cs/alg)
print('   M (a,b part) == Gmod(a, b_graph):', sp.simplify(Mmod - Gmod(a_, bg)) == 0)

# ---- F: I9
wf = sp.Function('w')(s)
def D1(e): return sp.diff(e, s).subs({sp.Derivative(pf, s): -kf*qf, sp.Derivative(qf, s): 1 + kf*pf, sp.Derivative(mf, s): pf/4}).subs(sp.Derivative(kf, s), mf)
c0f = sp.Rational(1,4) - 3*mf**2 - kf*pf; l1f = 5*kf*mf + qf/4
Lw = -sp.diff(wf, s, 4) - kf**2*sp.diff(wf, s, 2) - l1f*sp.diff(wf, s) + c0f*wf
gf = sp.diff(wf, s)
L1g = -sp.diff(gf, s, 4) - kf**2*sp.diff(gf, s, 2) - (7*kf*mf + qf/4)*sp.diff(gf, s) + (-8*mf**2 - sp.Rational(5,2)*kf*pf)*gf
print('F  (Lw)\' == L1 g + c0\' w:', sp.simplify(D1(Lw) - L1g - D1(c0f)*wf) == 0)
ok = okA and okB and okC and okC2 and okC3 and okD and okE and not okEbad
print('ALL OK' if ok else 'FAIL')
import resource; print('peak RSS MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
