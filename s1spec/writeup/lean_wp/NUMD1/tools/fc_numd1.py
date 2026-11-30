#!/usr/bin/env python3
"""fc_numd1.py (NUMD1): fidelity checks of the generated Lean Num files (read-only).

FC-A  parse back every basis polynomial from NumD1Basis.lean (Lean text -> sympy, `Real.log 2` -> Ls) and compare with the
      chain's formula (ramp_rep.build_D / outer_L2.build re-derived as in gen_numd1.py): exact symbolic equality.
FC-B  parse back every coefficient list from NumD1Comps.lean and the F3 coefficients from NumD1.lean: equal to the export
      comps (exact decimal strings), and the canonical {function, comps} sha256 equals the export's comps_sha256.
FC-C  every field literal in NumD1.lean equals the export lit (string), the line carries the export's cert_tag verbatim.
FC-D  numeric sanity (not a certificate): the Lean field functions, evaluated in arb (prec 120, exact ln 2, pi) at the
      centres of 4000 equal t-cells (F1: 4000 points of the p-box), have max <= raw and >= raw*(1 - 5e-2).
      F5, F6 are not evaluated (other domains / integrals); F6 I_int and F7 are compared in closed form (rel 1e-12).
Run: (ulimit -v 800000; nice -n 19 python3 -B tools/fc_numd1.py)
"""
import json, re, hashlib, sys
import sympy as sp
from flint import arb, ctx
EXP = '/home/claude/s1spec/step3nl_v4c_d1export/out/d1_export.json'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1'
E = json.load(open(EXP)); F = E['fields']
TB = open(LEAN + '/NumD1Basis.lean', encoding='utf-8').read()
TC = open(LEAN + '/NumD1Comps.lean', encoding='utf-8').read()
TN = open(LEAN + '/NumD1.lean', encoding='utf-8').read()
t, Ls = sp.symbols('t Ls')
S = t**3*(10 - 15*t + 6*t**2); e2s = sp.expand(S**2); e2d = sp.expand((1 - S)**2)
def remD(e2, m, q):
    f = sp.expand(sum(sp.binomial(m, l)*sp.diff(e2, t, l)/Ls**l*(-1)**(m - l) for l in range(1, m + 1)))
    for _ in range(q): f = sp.expand(sp.diff(f, t)/Ls - f)
    return f
REF = {}
for m, q in [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0)]: REF['DR_%d_%d' % (m, q)] = remD(e2s, m, q)
for m, q in [(1, 0), (2, 0)]: REF['D3R_%d_%d' % (m, q)] = sp.cancel(remD(e2s, m, q)/t**3)
for m, q in [(1, 0), (2, 0), (3, 0)]: REF['DO_%d_%d' % (m, q)] = remD(e2d, m, q)
REF['DO3_1_0'] = sp.cancel(remD(e2d, 1, 0)/(1 - t)**3)
REF['rhoR'] = sp.diff(e2s, t, 2)/Ls**2 - 10*sp.diff(e2s, t)/Ls
REF['rhoO'] = sp.diff(e2d, t, 2)/Ls**2 - 10*sp.diff(e2d, t)/Ls
REF['dS2'] = sp.diff(e2s, t)
out = []
def ok(c, msg):
    assert c, msg
    out.append('PASS ' + msg)
# ---- FC-A
P = {}
for nm in REF:
    m = re.search(r'def %s \(t : ℝ\) : ℝ :=\n(.*?)\n\n' % re.escape(nm), TB, re.S); assert m, nm
    txt = m.group(1).replace('Real.log 2', 'Ls').replace('^', '**')
    P[nm] = sp.sympify(txt, locals=dict(t=t, Ls=Ls))
    ok(sp.expand(P[nm] - REF[nm]) == 0, 'FC-A %s: Lean text == chain formula (exact)' % nm)
# ---- FC-B
def canon(o): return json.dumps(o, sort_keys=True, separators=(',', ':'))
LC = {}
for m in re.finditer(r'/-- `([^`]*)` \(`([^`]*)`\), comps_sha256 `([0-9a-f]+)`\. -/\ndef (\w+) : Comps := \[(.*?)\]\n', TC):
    k = m.group(1); ents = re.findall(r'\((\d+), (\d+), ([^)]*)\)', m.group(5))
    comps = [[int(a), int(b), c] for a, b, c in ents]; LC[k] = (m.group(4), comps)
    ok(comps == F[k]['comps'], 'FC-B %s: Lean list == export comps' % k)
    ok(hashlib.sha256(canon(dict(function=F[k]['function'], comps=comps)).encode()).hexdigest() == F[k]['comps_sha256'] == m.group(3),
       'FC-B %s: sha256(function, Lean list) == comps_sha256' % k)
ok(set(LC) == {k for k, v in F.items() if v['comps'] and not k.startswith('F3')}, 'FC-B all %d lists present' % len(LC))
c3 = F['F3/zone_250_350/1/Ycoef_sup']['comps']
mY = re.search(r'def Yz \(t : ℝ\) : ℝ :=\n(.*?)\n\n', TN, re.S).group(1)
nums = re.findall(r'[-+]?\d+\.\d+e[-+]?\d+|(?<![\w.])0(?![\w.])', mY)
ok(nums == [c3[0][1], c3[0][2], c3[0][3], c3[0][4], c3[1][1], c3[1][2], c3[1][3], c3[1][4]], 'FC-B F3 coefficients in Yz == export comps')
ok(hashlib.sha256(canon(dict(function=F['F3/zone_250_350/1/Ycoef_sup']['function'], comps=c3)).encode()).hexdigest()
   == F['F3/zone_250_350/1/Ycoef_sup']['comps_sha256'], 'FC-B F3 sha256')
# ---- FC-C
for k, v in F.items():
    st, fld = v['lean_field'].split('.')
    m = re.search(re.escape(v['cert_tag']) + r' -/\n  (\w+) : (.*)\n', TN); assert m, k
    ok(m.group(1) == fld and m.group(2).rstrip().endswith(v['lit']), 'FC-C %s: field %s carries tag and literal %s' % (k, fld, v['lit']))
    blk = TN[:m.start()].rsplit('structure ', 1)[1].split(' ', 1)[0]
    ok(blk == st, 'FC-C %s: in structure %s' % (k, st))
# ---- FC-D
ctx.prec = 120; LN2 = arb(2).log(); PI = arb.pi()
NC = 4000
lam = {nm: sp.lambdify((t, Ls), e, modules=[{}]) for nm, e in P.items()}
Sx = sp.lambdify(t, S, modules=[{}]); S1 = sp.lambdify(t, sp.diff(S, t), modules=[{}])
X0 = arb(22490776515)/10**10
def eo(y): return y**-4*28/y
def cy(y, M): return y**(2*M - 1)*(1 + (y + X0)**2)**2
def profv(fam, comps, tv): return sum((arb(c[2])*abs(lam['%s_%d_%d' % (fam, c[0], c[1])](tv, LN2)) for c in comps), arb(0))
def ffun(k, v):
    p = k.split('/')
    if p[0] == 'F2' and p[1] == 'frm_tab': M = int(p[2]); return lambda tv: eo(14*(tv*LN2).exp())*cy(14*(tv*LN2).exp(), M)
    if p[0] == 'F2' and p[1] == 'infl_tab':
        M = int(p[3]); return lambda tv: abs(lam['dS2'](tv, LN2)/LN2*(28/(14*(tv*LN2).exp())))*cy(14*(tv*LN2).exp(), M)
    if p[0] == 'F2':
        M = int(p[-1]); comps = v['comps']
        if p[3] == 'q':
            G, Y = arb(v['extra_coefs']['Ghat']), arb(v['extra_coefs']['YC'])
            def f(tv):
                y = 14*(tv*LN2).exp()
                return (profv('DR', comps, tv)*eo(y) + G*eo(y)*Sx(tv)**2 + Y*eo(y)*abs(lam['rhoR'](tv, LN2))/2)*cy(y, M)
            return f
        if 'young' in p:
            return lambda tv: (profv('D3R', comps, tv)/(10 - 15*tv + 6*tv**2))**2*eo(14*(tv*LN2).exp())*cy(14*(tv*LN2).exp(), M)
        return lambda tv: profv('DR', comps, tv)*eo(14*(tv*LN2).exp())*cy(14*(tv*LN2).exp(), M)
    if p[0] == 'F3':
        def f(tv):
            s = Sx(tv); q = PI*abs(S1(tv))/(arb(7)/5).log(); r = arb(0)
            for side, A_, Af, B_, C_ in c3:
                ch = ((PI/2*s).cos()**2) if side == 'a' else ((PI/2*s).sin()**2)
                r += (arb(A_) + arb(Af)/LN2)*ch + arb(B_)*ch.sqrt()*q + arb(C_)*q*q
            return r
        return f
    if k == 'F4/HF': return lambda tv: 4*eo(350*(tv*LN2).exp())*(S1(tv)/LN2)**2
    if k == 'F4/outer/sup_rho': return lambda tv: eo(350*(tv*LN2).exp())*abs(lam['rhoO'](tv, LN2))/2
    if p[0] == 'F4':
        comps = v['comps']
        if 'Theta' in k: return lambda tv: (profv('DO3', comps, tv)/(1 + 3*tv + 6*tv**2))**2*eo(350*(tv*LN2).exp())
        return lambda tv: profv('DO', comps, tv)*eo(350*(tv*LN2).exp())
    return None
FA = {'a': [lambda p: (1 + p*p)**-2, lambda p: -4*p*(1 + p*p)**-3, lambda p: -4*(1 - 5*p*p)*(1 + p*p)**-4, lambda p: -24*p*(5*p*p - 3)*(1 + p*p)**-5],
      'b': [lambda p: -3*p*(1 + p*p)**-3, lambda p: -3*(1 - 5*p*p)*(1 + p*p)**-4, lambda p: -18*p*(5*p*p - 3)*(1 + p*p)**-5,
            lambda p: 18*(35*p**4 - 42*p*p + 3)*(1 + p*p)**-6]}
BOX = {'core': arb(11)/100, 'seg': arb(3)/20, 'O': arb(1)/2, 'ramp': arb(1)/20}
for k, v in F.items():
    p = k.split('/'); raw = arb(repr(v['raw']))
    if p[0] == 'F1':
        fn = FA[p[2][0]][int(p[2][1])]; M0 = BOX[p[1]]
        mx = max((abs(fn(M0*(2*arb(i) + 1 - NC)/NC))) for i in range(NC)).upper() if False else None
        best = arb(0)
        for i in range(NC + 1):
            u = abs(fn(M0*(2*arb(i) - NC)/NC)).upper()
            if u > best: best = u
    else:
        f = ffun(k, v)
        if f is None: continue
        best = arb(0)
        for i in range(NC):
            u = f((2*arb(i) + 1)/(2*NC)).upper()
            if u > best: best = u
    r = float(best)/float(v['raw'])
    ok(best <= raw.upper() and r >= 1 - 5e-2, 'FC-D %s: point max / raw = %.6f' % (k, r))
# F6 I_int, F7 closed form
pE = arb(5123)/5000
Iint = 28*((arb(700)**(2*pE - 1) - arb(14)**(2*pE - 1))/(2*pE - 1))
ok(abs(float(Iint)/F['F6/I_int']['raw'] - 1) < 1e-12, 'FC-D F6/I_int closed form == raw (rel 1e-12)')
for y in (60, 350, 700):
    u = arb(816)/625*arb(3)/20000*arb(y)**pE; k = 'F7/U(alpha1,%d)' % y
    ok(abs(float(u)/F[k]['raw'] - 1) < 1e-12, 'FC-D %s: cU alpha1 y^pExp == raw (rel 1e-12)' % k)
print('\n'.join(out)); print('SUMMARY: %d checks PASS, 0 FAIL' % len(out))
