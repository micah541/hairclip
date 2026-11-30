#!/usr/bin/env python3
"""R_PW0: independent recheck of the level-0 numbers of the Lean PW0 proof.
Exact rationals (flint.fmpq) for the algebraic tree, arb (outward) for sups.  Literals are PARSED from the Lean
sources (read-only).  Formulas are retyped here from PW0Coef.lean:362-379 / PW0Base.lean:50-58 / PW0Num.lean, and
compared with the chain's own dump (D1_PW0/out/lvl0_dump.json, produced by the chain code) and d1_tree_v3.json.
Writes R_PW0/out/recheck_pw0.json."""
import re, json, sys, hashlib
from flint import fmpq, arb, ctx
ctx.prec = 200
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
X = '/home/claude/s1spec/step3nl_v4c_d1export/out/'
OUT = '/home/claude/s1spec/writeup/lean_wp/R_PW0/out/recheck_pw0.json'
def Q(s):
    s = str(s).strip()
    m = re.fullmatch(r'(-?)(\d+)(?:\.(\d*))?(?:e(-?\d+))?', s)
    assert m, s
    sg, a, b, e = m.groups(); b = b or ''; e = int(e or 0)
    v = fmpq(int(a + b), 10 ** len(b)) * (fmpq(10) ** e)
    return -v if sg else v
src = {n: open(H + n).read() for n in ['SAD1/PW0Num.lean', 'SAD1/NumD1.lean', 'SAD1/NumD1Comps.lean', 'SA/Consts.lean',
                                       'SAD1/Asm0Main.lean', 'SAD1/Asm0Src.lean']}
res = {'sha': {n: hashlib.sha256(s.encode()).hexdigest() for n, s in src.items()}, 'checks': []}
ok_all = True
def chk(name, lhs, rhs, note=''):
    """lhs <= rhs, exact (fmpq) or arb-certified."""
    global ok_all
    if isinstance(lhs, fmpq) and isinstance(rhs, fmpq):
        ok = lhs <= rhs; room = float((rhs - lhs) / rhs) if rhs != 0 else 0.0; kind = 'exact'
    else:
        d = arb(rhs.p) / arb(rhs.q) - lhs if isinstance(rhs, fmpq) else rhs - lhs
        ok = bool(d >= 0); kind = 'arb'
        r = arb(rhs.p) / arb(rhs.q) if isinstance(rhs, fmpq) else rhs
        room = float((d / r).mid())
    ok_all &= ok
    res['checks'].append(dict(name=name, ok=ok, kind=kind, rel_room=room, note=note))
    print(('OK  ' if ok else 'FAIL'), f'{name:42s} rel room {room: .3e}  [{kind}] {note}')
# ---------------- literals from Lean
def fab(tag):
    m = re.search(r'def %s : ℕ → ℝ\n((?:  \| \d => [0-9.e-]+\n){4})' % tag, src['SAD1/PW0Num.lean'])
    return [Q(x) for x in re.findall(r'=> ([0-9.e-]+)', m.group(1))]
Fa = {r: fab('Fa' + r) for r in 'CSOR'}; Fb = {r: fab('Fb' + r) for r in 'CSOR'}
# PW0Num literals == NumD1 field literals == export lit; lit >= raw
exp = json.load(open(X + 'd1_export.json'))['fields']
reg = {'C': ('core', fmpq(11, 100)), 'S': ('seg', fmpq(3, 20)), 'O': ('O', fmpq(1, 2)), 'R': ('ramp', fmpq(1, 20))}
nd = src['SAD1/NumD1.lean']
for r, (nm, M0) in reg.items():
    for k in range(4):
        for ab_, F in (('a', Fa), ('b', Fb)):
            e = exp[f'F1/{nm}/{ab_}{k}']
            assert Q(e['lit']) == F[r][k], (r, k, ab_)
            m = re.search(r'  %s_%s%d : ∀ p : ℝ, \|p\| ≤ ([0-9 /]+) → \|[A-Za-z0-9.]+ p\| ≤ ([0-9.e-]+)' % (nm, ab_, k), nd)
            assert m and Q(m.group(2)) == F[r][k]
            num, den = [int(x) for x in m.group(1).split('/')]; assert fmpq(num, den) == M0
print('F1 literals: PW0Num == NumD1 fields == export lit (32/32), domains match')
# ---------------- independent certification of NumFab (Lean's closed forms LemmaO/Defs.lean:30-46, Coef.lean:37-39)
def fa(k, p):
    s = 1 + p * p
    return [1 / s ** 2, -4 * p / s ** 3, -4 * (1 - 5 * p * p) / s ** 4, -24 * p * (5 * p * p - 3) / s ** 5][k]
def fb(k, p):
    s = 1 + p * p
    return [-3 * p / s ** 3, -3 * (1 - 5 * p * p) / s ** 4, -18 * p * (5 * p * p - 3) / s ** 5,
            18 * (35 * p ** 4 - 42 * p * p + 3) / s ** 6][k]
def supabs(f, M0, lit, depth=60):
    """certify sup_{|p|<=M0} |f| <= lit by bisection (arb, outward); returns (ok, max upper seen)"""
    L = arb(lit.p) / arb(lit.q); M = arb(M0.p) / arb(M0.q)
    stack = [(arb(0), arb(1), 0)]; worst = arb(0)   # p = M*(2u-1), u in [lo,hi]
    while stack:
        lo, hi, d = stack.pop()
        u = (lo + hi) / 2 + arb(0, float(((hi - lo) / 2).upper()))
        v = abs(f(M * (2 * u - 1)))
        if v.upper() <= L.lower():
            if v.upper() > worst.upper(): worst = v.upper()
            continue
        if d >= depth: return False, v.upper()
        mid = (lo + hi) / 2
        stack.append((lo, mid, d + 1)); stack.append((mid, hi, d + 1))
    return True, worst
nfab = 0
for r, (nm, M0) in reg.items():
    for k in range(4):
        for ab_, F, fn in (('a', Fa, fa), ('b', Fb, fb)):
            ok, w = supabs(lambda p, k=k, fn=fn: fn(k, p), M0, F[r][k])
            if not ok: ok_all = False; print('FAIL NumFab', nm, ab_, k, w)
            nfab += ok
print(f'NumFab re-certified from Lean closed forms: {nfab}/32 (arb bisection)')
res['numfab_recert'] = nfab
# ---------------- Lean formulas (retyped)
p = fmpq(5123, 5000)
def Ab20(a): return a[0]
def Ab21(a, M1): return a[1] * M1
def Ab22(a, M1, U): return a[2] * M1 ** 2 + a[1] * p ** 2 * U
def At22(a): return a[1]
def Ab10(a, b, M1, U): return a[0] + b[0] * (M1 + p * U)
def Ab11(a, b, M1, U): return a[1] * M1 + b[0] * (2 * p ** 2 * U) + b[1] * M1 * (M1 + p * U)
def At11(b): return b[0]
def Ab00(a, b, U): return a[1] * (p ** 2 - p) * U + b[1] * p ** 2 * U ** 2
def Ab01(a, b, M1, U): return (a[1] * (p ** 2 - p) * p * U + b[1] * (2 * p) * p ** 2 * U ** 2
                               + a[2] * M1 * (p ** 2 - p) * U + b[2] * M1 * p ** 2 * U ** 2)
def Ab02(a, b, M1, U): return (a[1] * (p ** 2 - p) * p ** 2 * U + b[1] * (2 * p) ** 2 * p ** 2 * U ** 2
                               + 2 * (a[2] * M1 * (p ** 2 - p) * p * U + b[2] * M1 * (2 * p) * p ** 2 * U ** 2)
                               + (a[3] * M1 ** 2 + a[2] * p ** 2 * U) * (p ** 2 - p) * U
                               + (b[3] * M1 ** 2 + b[2] * p ** 2 * U) * p ** 2 * U ** 2)
def At02(a, b, U): return a[2] * (p ** 2 - p) * U + b[2] * p ** 2 * U ** 2
def g01(a00, a01, a10, a20, a21): return 4 * a00 + 2 * a01 + 12 * a10 + 60 * a20 + 12 * a21
def g11(a00, a10, a11, a20, a21): return 2 * a00 + 5 * a10 + a11 + 37 * a20 + 5 * a21
def YC(r, M1, U, Z0, Z1, d):
    a, b = Fa[r], Fb[r]
    G = g01(Ab00(a, b, U), Ab01(a, b, M1, U), Ab10(a, b, M1, U), Ab20(a), Ab21(a, M1))
    y0 = 12 * Ab00(a, b, U) + 10 * Ab01(a, b, M1, U) + 2 * Ab02(a, b, M1, U) + G / 2 + (2 * At02(a, b, U) * Z0) ** 2 / (4 * d)
    y1 = G / 2 + g11(Ab00(a, b, U), Ab10(a, b, M1, U), Ab11(a, b, M1, U), Ab20(a), Ab21(a, M1)) + (At11(b) * Z1) ** 2 / (4 * d)
    return y0, y1
amin = lambda M0: 1 / (1 + M0 ** 2) ** 2
ac, aS, aO, aR = amin(fmpq(11, 100)), amin(fmpq(3, 20)), amin(fmpq(1, 2)), amin(fmpq(1, 20))
F = lambda a, b: fmpq(a, b)
YC0C, YC1C = YC('C', F(13, 25), F(1, 20), F(1, 50), F(13, 25), ac / 10)
YC0S, YC1S = YC('S', F(13, 25), F(2, 25), F(161, 1000), F(61, 100), aS / 10)
YC0O, YC1O = YC('O', F(1, 1), F(81, 500), F(331, 500), F(583, 500), aO / 10)
res['YC'] = {k: float(v) for k, v in dict(YC0C=YC0C, YC1C=YC1C, YC0S=YC0S, YC1S=YC1S, YC0O=YC0O, YC1O=YC1O).items()}
print('Lean-formula YC:', res['YC'])
# compare with the chain's own values (arb balls of the chain dump)
dump = json.load(open('/home/claude/s1spec/writeup/lean_wp/D1_PW0/out/lvl0_dump.json'))
for nm, v in (('YCc/0', YC0C), ('YCc/1', YC1C), ('YCs/0', YC0S), ('YCs/1', YC1S), ('YCo/0', YC0O), ('YCo/1', YC1O)):
    k1, k2 = nm.split('/'); ball = arb(dump[k1][k2])
    rel = float(((arb(v.p) / arb(v.q) - ball) / ball).mid())
    print(f'  chain {nm} = {dump[k1][k2]}   Lean-chain rel {rel:.2e}  overlaps-or-above: {bool((arb(v.p)/arb(v.q)) >= ball.lower()) }')
    res['checks'].append(dict(name='YC vs chain ' + nm, rel_diff=rel))
# ---------------- constants parsed from Lean
def lean_def(file, name):
    m = re.search(r'def %s : ℝ := ([^\n]+)' % re.escape(name), src[file]); assert m, name
    return m.group(1).strip()
Ya, Y1, Y2 = (Q(lean_def('SAD1/PW0Num.lean', n)) for n in ('Ya', 'Y1', 'Y2'))
Gh00 = Q(lean_def('SAD1/Asm0Main.lean', 'Gh00')); delta = Q(lean_def('SAD1/Asm0Src.lean', 'delta02'))
kap00 = Q(lean_def('SA/Consts.lean', 'kap00')); kap01 = Q(lean_def('SA/Consts.lean', 'kap01'))
assert lean_def('SAD1/PW0Num.lean', 'bcS') == '262089 / 500000' and lean_def('SAD1/PW0Num.lean', 'bcO') == '774999 / 500000'
assert lean_def('SAD1/PW0Num.lean', 'muO') == '6369051672525773 / 4503599627370496'
bcS, bcO, mu = F(262089, 500000), F(774999, 500000), F(6369051672525773, 2 ** 52)
# q_0_0 field literals (Ghat ramp, YC) as in NumD1 and Asm0Src.Fq
m = re.search(r'q_0_0 : RampQ c_F2_ramp_0_q_0_0 ([0-9.e-]+) ([0-9.e-]+) 0 ([0-9.e-]+)', nd)
GhR, YCq = Q(m.group(1)), Q(m.group(2))
assert YCq == Ya and '2.2589502367863e3 *' in src['SAD1/Asm0Src.lean'] and '8.3704656982539e1 *' in src['SAD1/Asm0Src.lean']
ee = json.load(open(X + 'd1_export.json'))['fields']['F2/ramp/0/q/0/0']['extra_coefs']
assert Q(ee['Ghat']) == GhR and Q(ee['YC']) == YCq
Ghat = lambda Y0, Y, c, Yp=fmpq(0), Ypp=fmpq(0): Y0 + Y * (Y / (4 * c) + F(25, 2)) + 5 * Yp + Ypp / 2
e28 = 1 / fmpq(28) ** 4; r0 = F(1249, 1000)
chk('F-2  YC_core[1] <= Ya (Ytilde on [14,40])', YC1C, Ya)
chk('     YC_seg[1] <= Y1', YC1S, Y1); chk('     YC_O[1] <= Y2', YC1O, Y2)
chk('Ghat_ramp(Ya) <= q_0_0 Ghat literal', Ghat(YC0C, Ya, F(3, 2) * aR), GhR)
chk('Ghat_core(Ya) <= Gh00', Ghat(YC0C, Ya, F(11, 20) * ac), Gh00)
chk('ramp budget (3/2+delta)a_r + 2a_c/10 <= 2a_r', (F(3, 2) + delta) * aR + 2 * ac / 10, 2 * aR)
slack = (2 * aR - F(3, 2) * aR - 2 * ac / 10) / aR
print('   ramp slack in units a_r (Lean form):', float(slack), ' delta =', float(delta), ' chain node 0.30377609758002')
res['ramp_slack'] = float(slack)
chk('ret core: r0 a_c <= (2 - 1/5 - 11/20) a_c', r0 * ac, 2 * ac - 2 * ac / 10 - F(11, 20) * ac)
chk('ret seg:  r0 a_c <= (2 - 1/5 - bcS) a_s', r0 * ac, 2 * aS - 2 * aS / 10 - bcS * aS)
chk('ret O:    0 <= (2 - 1/5 - bcO) a_o', fmpq(0), 2 * aO - 2 * aO / 10 - bcO * aO)
z = lambda ya, G: G / fmpq(ya) ** 4
tgt = e28 * Gh00
chk('zone [28,40]', z(28, Ghat(YC0C, Ya, F(11, 20) * ac)), tgt)
chk('zone [40,50] rise', z(40, Ghat(YC0C, Y1, F(11, 20) * ac, (Y1 - Ya) * F(15, 8) / (1 - F(40, 50)), (Y1 - Ya) * 6 / (1 - F(40, 50)) ** 2)), tgt)
chk('zone [50,60]', z(50, Ghat(YC0C, Y1, F(11, 20) * ac)), tgt)
chk('zone [60,175]', z(60, Ghat(YC0S, Y1, bcS * aS)), tgt)
chk('zone [175,250] rise', z(175, Ghat(YC0S, Y2, bcS * aS, (Y2 - Y1) * F(15, 8) / (1 - F(175, 250)), (Y2 - Y1) * 6 / (1 - F(175, 250)) ** 2)), tgt)
chk('zone [250,350]', z(250, Ghat(YC0S, Y2, bcS * aS)), tgt)
chk('zone O [350,700]', z(350, Ghat(YC0O, Y2, bcO * aO)), tgt)
# crude rise constants: |S'|<=15/8, |S''|<=10/sqrt3<=6 on [0,1]
chk("max|S''| = 10/sqrt(3) <= 6", arb(10) / arb(3).sqrt(), fmpq(6))
# ---------------- comps literals
comps = {m.group(1): [(int(a), int(b), Q(c)) for a, b, c in re.findall(r'\((\d), (\d), ([0-9.e-]+)\)', m.group(2))]
         for m in re.finditer(r'def (c_F\w+) : Comps := \[(.*)\]', src['SAD1/NumD1Comps.lean'])}
ex = json.load(open(X + 'd1_export.json'))['fields']
for k, e in ex.items():
    if e.get('comps') and len(e['comps'][0]) == 3:
        nm = 'c_' + k.replace('/', '_')
        assert [(a, b, Q(c)) for a, b, c in e['comps']] == comps[nm], k
print('comps lists: NumD1Comps == export comps (all', sum(1 for e in ex.values() if e.get('comps') and len(e['comps'][0]) == 3), 'lists)')
a, b = Fa['R'], Fb['R']; M1R, UR = F(9, 10), F(1, 20)
p1R = 2 * Ab00(a, b, UR) + 6 * Ab10(a, b, M1R, UR) + 28 * Ab20(a) + 6 * Ab21(a, M1R)
p2R = 2 * Ab10(a, b, M1R, UR) + 14 * Ab20(a) + 2 * Ab21(a, M1R)
p1Rp = 2 * Ab01(a, b, M1R, UR) + 6 * Ab11(a, b, M1R, UR) + 28 * Ab21(a, M1R) + 6 * Ab22(a, M1R, UR)
p2Rp = 2 * Ab11(a, b, M1R, UR) + 14 * Ab21(a, M1R) + 2 * Ab22(a, M1R, UR)
jR1 = 6 * At11(b) + 6 * At22(a); jR2 = 2 * At11(b) + 2 * At22(a)
topR1 = 3 * Ab10(a, b, M1R, UR) + 17 * Ab20(a) + 2 * Ab21(a, M1R); topR2 = 4 * Ab20(a)
cq = dict(((m_, q_), c) for m_, q_, c in comps['c_F2_ramp_0_q_0_0'])
chk('comps q(1,0)', (4 * p1R + p1Rp) / 2, cq[(1, 0)]); chk('comps q(1,1)', p1R / 2, cq[(1, 1)])
chk('comps q(2,0)', (4 * p2R + p2Rp) / 2, cq[(2, 0)]); chk('comps q(2,1)', p2R / 2, cq[(2, 1)])
cy = dict(((m_, q_), c) for m_, q_, c in comps['c_F2_ramp_0_cls02_young_0'])
chk('comps young(1,0)', jR1 / 2 / 50, cy[(1, 0)]); chk('comps young(2,0)', jR2 / 2 / 50, cy[(2, 0)])
ct = dict(((m_, q_), c) for m_, q_, c in comps['c_F2_ramp_0_topJ_1'])
chk('comps topJ(1,0)', topR1, ct[(1, 0)]); chk('comps topJ(2,0)', topR2, ct[(2, 0)])
chk('comps cls01(3,0)', 2 * Ab20(a), comps['c_F2_ramp_0_cls01_data_0_0'][0][2])
a, b = Fa['O'], Fb['O']; UO = F(81, 500)
o = dict(((m_, q_), c) for m_, q_, c in comps['c_F4_outer_0_cls01_sup_w'])
chk('comps outer01(1,0)', 2 * Ab00(a, b, UO) + 6 * Ab10(a, b, F(1, 1), UO) + 28 * Ab20(a) + 6 * Ab21(a, F(1, 1)), o[(1, 0)])
chk('comps outer01(2,0)', 2 * Ab10(a, b, F(1, 1), UO) + 14 * Ab20(a) + 2 * Ab21(a, F(1, 1)), o[(2, 0)])
chk('comps outer01(3,0)', 2 * Ab20(a), o[(3, 0)])
o = dict(((m_, q_), c) for m_, q_, c in comps['c_F4_outer_0_cls11_sup_w'])
chk('comps outer11(1,0)', 3 * Ab10(a, b, F(1, 1), UO) + 17 * Ab20(a) + 2 * Ab21(a, F(1, 1)), o[(1, 0)])
chk('comps outer11(2,0)', 4 * Ab20(a), o[(2, 0)])
# ---------------- kappa
m = re.search(r'cls01_sup_w : OuterT2 c_F4_outer_0_cls01_sup_w ([0-9.e-]+)', nd); sw01 = Q(m.group(1))
m = re.search(r'cls11_sup_w : OuterT2 c_F4_outer_0_cls11_sup_w ([0-9.e-]+)', nd); sw11 = Q(m.group(1))
m = re.search(r'sup_rho : .* ≤ ([0-9.e-]+)', nd); srho = Q(m.group(1))
assert f'{float(sw01):.13e}'[:8] == '3.864026' and '3.8640262692296e-9 * muO / 2 + Y2 * 2.5701748939521e-11 ≤ kap00' in src['SAD1/PW0Num.lean']
assert Q('3.8640262692296e-9') == sw01 and Q('2.5701748939521e-11') == srho and Q('3.3668392600047e-10') == sw11
chk('kappa00 = sw01 mu/2 + Y2 sup_rho <= SAlit.kap00', sw01 * mu / 2 + Y2 * srho, kap00)
chk('kappa01 = sw01/(2mu) + sw11 <= SAlit.kap01', sw01 / (2 * mu) + sw11, kap01)
print('   kappa00, kappa01 (Lean form):', float(sw01 * mu / 2 + Y2 * srho), float(sw01 / (2 * mu) + sw11),
      ' chain nodes 5.8425105578662e-9, 1.7028235148283e-9')
chk('mu^2 vs 2 (AM-GM point ~ sqrt2), |mu^2-2| small', abs(mu * mu - 2), F(1, 10 ** 15))
# ---------------- re-certify the outer fields and U fields used by PW0, from Lean's formulas (NumD1Basis.lean)
L2 = arb(2).log()
def DO10(t): return (-60*t**2 + 120*t**3 - 60*t**4 + 600*t**5 - 2100*t**6 + 2760*t**7 - 1620*t**8 + 360*t**9) / L2
def DO20(t): return ((120*t**2 - 240*t**3 + 120*t**4 - 1200*t**5 + 4200*t**6 - 5520*t**7 + 3240*t**8 - 720*t**9) / L2
                     + (-120*t + 360*t**2 - 240*t**3 + 3000*t**4 - 12600*t**5 + 19320*t**6 - 12960*t**7 + 3240*t**8) / L2**2)
def DO30(t): return ((-180*t**2 + 360*t**3 - 180*t**4 + 1800*t**5 - 6300*t**6 + 8280*t**7 - 4860*t**8 + 1080*t**9) / L2
                     + (360*t - 1080*t**2 + 720*t**3 - 9000*t**4 + 37800*t**5 - 57960*t**6 + 38880*t**7 - 9720*t**8) / L2**2
                     + (-120 + 720*t - 720*t**2 + 12000*t**3 - 63000*t**4 + 115920*t**5 - 90720*t**6 + 25920*t**7) / L2**3)
def rhoO(t): return ((600*t**2 - 1200*t**3 + 600*t**4 - 6000*t**5 + 21000*t**6 - 27600*t**7 + 16200*t**8 - 3600*t**9) / L2
                     + (-120*t + 360*t**2 - 240*t**3 + 3000*t**4 - 12600*t**5 + 19320*t**6 - 12960*t**7 + 3240*t**8) / L2**2)
DOf = {(1, 0): DO10, (2, 0): DO20, (3, 0): DO30}
def epsOmO(t): y = 350 * (t * L2).exp(); return 28 / y ** 5
A = lambda q: arb(q.p) / arb(q.q)
def profO(l): return lambda t: sum(A(c) * abs(DOf[(m_, q_)](t)) for m_, q_, c in l) * epsOmO(t)
def sup01(f, N):
    """rigorous upper bound of sup_[0,1] f by N uniform cells, plus max of midpoint samples"""
    up = arb(0); mid = arb(0)
    for i in range(N):
        t = arb(2 * i + 1) / (2 * N); T = t + arb(0, 1.0 / (2 * N) * (1 + 1e-12))
        v = f(T).upper(); up = v if v > up else up
        w = f(t).mid(); mid = w if w > mid else mid
    return up, mid
for nm, f, lit in (('NumOuter0.cls01_sup_w', profO(comps['c_F4_outer_0_cls01_sup_w']), sw01),
                   ('NumOuter0.cls11_sup_w', profO(comps['c_F4_outer_0_cls11_sup_w']), sw11),
                   ('NumOuter.sup_rho', lambda t: epsOmO(t) * abs(rhoO(t)) / 2, srho)):
    up, mid = sup01(f, 1 << 12)
    r_up = float((up / A(lit)).mid()); r_mid = float((mid / A(lit)).mid())
    # adaptive bisection: certify f <= lit on [0,1]
    stack = [(fmpq(0), fmpq(1))]; cert = True; ncell = 0
    while stack:
        lo, hi = stack.pop(); ncell += 1
        T = A((lo + hi) / 2) + arb(0, float(hi - lo) / 2 * (1 + 1e-12))
        if f(T).upper() <= A(lit).lower(): continue
        if hi - lo < fmpq(1, 2 ** 40): cert = False; break
        md = (lo + hi) / 2; stack.append((lo, md)); stack.append((md, hi))
    okp = bool(mid <= A(lit)) and cert; ok_all &= okp
    print(f'{"OK  " if okp else "FAIL"} {nm}: sample max/lit = {r_mid:.12f}; uniform 2^12-cell upper/lit = {r_up:.8f}; '
          f'adaptive certificate f <= lit on [0,1]: {cert} ({ncell} cells)')
    res['checks'].append(dict(name='field ' + nm, sample_over_lit=r_mid, cell_upper_over_lit=r_up, certified=cert, ok=okp))
cU, al1, pe = arb(816) / 625, arb(3) / 20000, arb(5123) / 5000
for y in (60, 350, 700):
    m = re.search(r'U_%d : Uprof alpha1 %d ≤ ([0-9.e-]+)' % (y, y), nd)
    chk(f'NumUprof.U_{y}', cU * al1 * (pe * arb(y).log()).exp(), Q(m.group(1)))
for y, bx in ((60, F(1, 20)), (350, F(2, 25)), (700, F(81, 500))):
    m = re.search(r'U_%d : Uprof alpha1 %d ≤ ([0-9.e-]+)' % (y, y), nd)
    chk(f'U_{y} literal <= region box U_m (PW0Pt U_le)', Q(m.group(1)), bx)
res['ok_all'] = bool(ok_all)
json.dump(res, open(OUT, 'w'), indent=1)
print('ALL OK' if ok_all else 'SOME FAILED')
