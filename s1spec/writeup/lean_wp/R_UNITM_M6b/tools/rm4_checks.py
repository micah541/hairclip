"""RM4 independent checks (read-only on the Lean tree).
(1) Fgr reflection with Ji, al EXPLICIT (Ji = (al^2+u1^2)^(-1/2), al = 1-k*u0), exact via Ji^2 substitution,
    plus exact-rational spot values;  (2) parity (-1)^i of d_{u_i}F;  (3) flux at 0 pieces: D3(0;s,0,t)=0,
    B = Th(1)-Th(0) coefficient vanishes at U1=0;  (4) ModHyp vs ModHyp2 fields (text compare)."""
import re, sys, json, random, sympy as sp
from fractions import Fraction
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
src = open(LEAN + '/GraphOpDefs.lean', encoding='utf-8').read()
Ji, al, k, m, p, q, u0, u1, u2, u3, u4 = sp.symbols('Ji al k m p q u0 u1 u2 u3 u4')
loc = dict(Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u0, u1=u1)
C = {}
for name in ['c000', 'c001', 'c010', 'c100', 'c110', 'c200', 'c300']:
    mt = re.search(r'def %s \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\s*\n(.*)\n' % name, src)
    C[name] = sp.sympify(mt.group(1).strip().replace('^', '**'), locals=loc)
# Lean defs, re-read from source text to be sure of the shape
assert 'def alG (k u0 : ℝ) : ℝ := 1 - k * u0' in src
assert 'def Jg (k u0 u1 : ℝ) : ℝ := Real.sqrt (alG k u0 ^ 2 + u1 ^ 2)' in src
assert 'def Fquar (k p q u0 u1 : ℝ) : ℝ := (p + u0 - u1 * q / alG k u0) / 4' in src
assert 'def Fgr (k m p q u0 u1 u2 u3 u4 : ℝ) : ℝ := Fcurv k m p q u0 u1 u2 u3 u4 + Fquar k p q u0 u1' in src
Fcore = (C['c000'] + C['c100']*u2 + C['c010']*u3 + C['c001']*u4 + C['c110']*u2*u3 + C['c200']*u2**2 + C['c300']*u2**3)
alE = 1 - k*u0
Fq = (p + u0 - u1*q/alE)/4
F = Fcore.subs(al, alE) + Fq          # Ji still a symbol; Ji is even in u1 and independent of m,q,u3
res = {}
sub = {m: -m, q: -q, u1: -u1, u3: -u3}
res['Fgr_reflect_sym'] = str(sp.simplify(sp.together(F.subs(sub, simultaneous=True) - F)))
# parity of d_{u_i}F, including the u1-dependence of Ji: dJi/du1 = -u1*Ji^3, dJi/du0 = k*al*Ji^3
def D(expr, v):
    d = sp.diff(expr, v)
    if v == u1: d += sp.diff(expr, Ji)*(-u1*Ji**3)
    if v == u0: d += sp.diff(expr, Ji)*(k*alE*Ji**3)
    return d
U = [u0, u1, u2, u3, u4]
for i, v in enumerate(U):
    dFi = D(F, v)
    res['dF%d_parity' % i] = str(sp.simplify(sp.together(dFi.subs(sub, simultaneous=True) - (-1)**i*dFi)))
# d3F = c010 + c110*u2 vanishes at m = 0, u1 = 0
d3 = D(F, u3)
res['d3F_at_m0_u10'] = str(sp.simplify(d3.subs({m: 0, u1: 0})))
# d4F = -Ji^4 even in u1 (HJ); B-coefficient d(d3F)/du2 - d/du1(d4F) ~ u1 : vanishes at u1=0
Bc = D(d3, u2) - D(D(F, u4), u1)
res['Bcoef_at_u10'] = str(sp.simplify(Bc.subs(u1, 0)))
# exact rational spot check with Ji^2 = 1/(al^2+u1^2): only even powers of Ji occur?
odd = [n for n in C if any(sp.Poly(C[n], Ji).monoms()[j][0] % 2 for j in range(len(sp.Poly(C[n], Ji).monoms())))]
res['coeffs_with_odd_Ji_power'] = odd
J2 = sp.Symbol('J2')
Fj = sp.expand(F).subs(Ji, sp.sqrt(J2))
random.seed(20261129); worst = 0
for _ in range(40):
    vals = {s: sp.Rational(random.randint(-9, 9), random.randint(1, 7)) for s in [k, m, p, q, u0, u1, u2, u3, u4]}
    if 1 - vals[k]*vals[u0] == 0: continue
    j2 = 1/((1 - vals[k]*vals[u0])**2 + vals[u1]**2)
    a = Fj.subs(J2, j2).subs(vals)
    v2 = dict(vals); v2[m] = -vals[m]; v2[q] = -vals[q]; v2[u1] = -vals[u1]; v2[u3] = -vals[u3]
    b = Fj.subs(J2, j2).subs(v2)
    worst = max(worst, abs(sp.nsimplify(a - b)))
res['rational_spot_max_diff'] = str(worst)
ok = (res['Fgr_reflect_sym'] == '0' and all(res['dF%d_parity' % i] == '0' for i in range(5))
      and res['d3F_at_m0_u10'] == '0' and res['Bcoef_at_u10'] == '0' and not odd and worst == 0)
# (4) ModHyp vs ModHyp2
st = open(LEAN + '/ModM/Statement.lean', encoding='utf-8').read()
gm = open(LEAN + '/ModM/NlPairGam.lean', encoding='utf-8').read()
def fields(txt, name):
    body = txt.split('structure %s ' % name, 1)[1].split('\n\n', 1)[0]
    out = {}
    for ln in body.split('\n')[1:]:
        ln = ln.strip()
        mm = re.match(r'^(\w+) : (.*)$', ln)
        if mm: out[mm.group(1)] = ' '.join(mm.group(2).split())
    return out
A, B = fields(st, 'ModHyp'), fields(gm, 'ModHyp2')
res['ModHyp_fields'] = list(A); res['ModHyp2_fields'] = list(B)
res['only_ModHyp'] = sorted(set(A) - set(B)); res['only_ModHyp2'] = sorted(set(B) - set(A))
res['type_diffs'] = {f: [A[f], B[f]] for f in A if f in B and A[f].replace('(0.02 : ℝ)', '0.02') != B[f].replace('(0.02 : ℝ)', '0.02')}
ok = ok and res['only_ModHyp'] == ['nl'] and res['only_ModHyp2'] == ['f3r', 'nl0'] and not res['type_diffs']
res['all_ok'] = bool(ok)
print(json.dumps(res, indent=1, ensure_ascii=False))
