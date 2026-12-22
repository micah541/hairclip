"""Compare quad_out.json with the Lean literals (working tree). All comparisons by arb upper/lower bounds from the enclosures."""
import json, re, itertools
from flint import arb, arb_mat, ctx
ctx.prec = 100
from fractions import Fraction as Fr
L = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
strip = lambda s: re.sub(r'--[^\n]*', ' ', re.sub(r'/-.*?-/', ' ', s, flags=re.S))
def lits(f, d):
    t = strip(open(f'{L}/{f}', encoding='utf-8').read()); t = t[t.index(d):]
    return {m[1]: m[2] for m in re.finditer(r'(\w+) := (-?[\d.]+(?:e-?\d+)?)', t)}
C2 = lits('E02S/Const.lean', 'def e02C'); CM = lits('ModM/Const.lean', 'def modC')
A = lambda q: arb(Fr(q).numerator) / arb(Fr(q).denominator)
q = json.load(open('quad_out.json')); b = lambda p: arb(p[0]).union(arb(p[1]))
nm = q['names']; ix = {n: i for i, n in enumerate(nm)}; G = [[b(q['G'][i][j]) for j in range(8)] for i in range(8)]; PF = [b(x) for x in q['PF']]; F2 = b(q['F2'])
g = lambda x, y: G[ix[x]][ix[y]]
nf = 0
def up(name, val, lit):
    global nf; v = arb(val.upper()); l = A(lit); ok = v <= l; nf += not ok
    print(f"{'PASS' if ok else 'FAIL'} {name:10s} <= {lit:22s} own [{float(val.lower()):.12g}, {float(v):.12g}] room {float((l - v) / abs(l)):.3g}")
def dn(name, val, lit):
    global nf; v = arb(val.lower()); l = A(lit); ok = l <= v; nf += not ok
    print(f"{'PASS' if ok else 'FAIL'} {name:10s} >= {lit:22s} own [{float(v):.12g}, {float(val.upper()):.12g}] room {float((v - l) / abs(l)):.3g}")
aa, bb, abx = g('gA', 'gA'), g('gB', 'gB'), g('gA', 'gB')
up('GABN', ((aa + bb) / 2 + (((aa - bb) / 2) ** 2 + abx ** 2).sqrt()).sqrt(), C2['GABN'])
up('NH2R', g('h2c', 'h2c').sqrt(), C2['NH2R'])
up('RA2', b(q['box']['RA2']).sqrt(), C2['RA2']); up('RB2', b(q['box']['RB2']).sqrt(), C2['RB2'])
dn('AG_MIN', b(q['AGmin']), C2['AG_MIN'])
for k in ('CD1', 'CD0', 'CA1', 'CA0', 'CB0'): up(k, b(q['sup'][k]), C2[k])
for a in ('e1', 'e2'):
    for j in range(3): up(f'{a}_{j}', b(q['box'][f'{a}_{j}']), CM[f'{a}_{j}'])
for n, (x, y) in dict(r0=('g0', 'f1'), r1=('g0', 'f2')).items(): dn(n + 'lo', g(x, y), CM[n + 'lo']); up(n + 'hi', g(x, y), CM[n + 'hi'])
for n, x in dict(g33L='g0', gA='gA', gB='gB').items(): dn(n + 'lo', PF[ix[x]], CM[n + 'lo']); up(n + 'hi', PF[ix[x]], CM[n + 'hi'])
up('h2chi', abs(PF[ix['h2c']]), CM['h2chi']); up('N3E2', g('g0', 'g0').sqrt(), C2['N3E2'])
# --- projections off f1, f2, f3
V = ['Lf1', 'Lf2', 'gA', 'gB', 'g0']
n = 9; H = [[(G[i][j] if i < 8 and j < 8 else (F2 if i == j else PF[min(i, j)])) for j in range(9)] for i in range(9)]
def proj(c):
    M = [r[:] for r in H]
    for k in c: M = [[M[i][j] - M[i][k] * M[k][j] / M[k][k] if i != k and j != k else arb(0) for j in range(9)] for i in range(9)]
    return M
P = proj([8, ix['f1'], ix['f2']])
up('N3P', P[4][4].sqrt(), C2['N3P']); up('N3Pi', P[4][4].sqrt(), CM['N3Pi'])
# Qfull: y = Gram(f1,f2)^-1 (<v,Lf1>, <v,Lf2>); form -(y1 <gA,v>) + y2 <gB,v> + c13 y1 <g0,v> + c23 y2 <g0,v>, v perp f1,f2,f3
a11, a12, a22 = g('f1', 'f1'), g('f1', 'f2'), g('f2', 'f2'); dt = a11 * a22 - a12 ** 2; Mi = [[a22 / dt, -a12 / dt], [-a12 / dt, a11 / dt]]
P = proj([ix['f1'], ix['f2']])   # dropping v perp f3 enlarges the class: a bound here implies the Lean field
Q = A(CM['Qfull']); allok = True; P5 = [[P[i][j] for j in range(5)] for i in range(5)]
def eigmax_ok(c13, c23, sgn, Q):
    """Q - sgn*form >= 0 on span: with C (5x5 sym form matrix), eigenvalues of sgn*C*P5 <= Q.  Positive definiteness of Q*I - sgn R^T C R, P5 = R R^T (arb Cholesky)."""
    # rows: y1 = Mi[0]·(z0,z1), y2 = Mi[1]·(z0,z1); lin1 = -z2 + c13 z4, lin2 = z3 + c23 z4
    y = [[Mi[0][0], Mi[0][1], 0, 0, 0], [Mi[1][0], Mi[1][1], 0, 0, 0]]; l = [[0, 0, arb(-1), 0, c13], [0, 0, 0, arb(1), c23]]
    C = [[sum((y[t][i] * l[t][j] + y[t][j] * l[t][i] for t in range(2)), arb(0)) / 2 * sgn for j in range(5)] for i in range(5)]
    R = chol(P5)
    M = R.transpose() * arb_mat(C) * R; T = [[(Q if i == j else arb(0)) - (M[i, j] + M[j, i]) / 2 for j in range(5)] for i in range(5)]
    chol(T); return True
def chol(M):
    m = len(M); R = [[arb(0)] * m for _ in range(m)]
    for j in range(m):
        d = M[j][j] - sum((R[j][k] ** 2 for k in range(j)), arb(0)); assert d > 0, ('not PD', j, d); R[j][j] = d.sqrt()
        for i in range(j + 1, m): R[i][j] = (M[i][j] - sum((R[i][k] * R[j][k] for k in range(j)), arb(0))) / R[j][j]
    return arb_mat(R)
def ok(Qv):
    try:
        for c13 in (CM['c13lo'], CM['c13hi']):
            for c23 in (CM['c23lo'], CM['c23hi']):
                for s in (1, -1): eigmax_ok(A(c13), A(c23), s, Qv)
        return True
    except AssertionError as e: ok.e = e; return False
r = ok(Q); nf += not r; print('PASS' if r else 'FAIL', 'Qfull at the LEAN boxes of c13, c23 (4 vertices, both signs), Q =', CM['Qfull'], '' if r else ok.e)
lo, hi = 0.0, 40.0
for _ in range(40):
    m = (lo + hi) / 2
    if ok(arb(m)): hi = m
    else: lo = m
print('   own certified bound for Qfull at the Lean boxes:', hi)
print('failures', nf)
