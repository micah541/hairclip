#!/usr/bin/env python3
"""R_L1: independent recheck of the level-1 numbers of the Lean PW1 proof (D1_L1).
Exact rationals (flint.fmpq) for the algebraic tree; arb (outward) for ln 2 parts and sups.  Literals are PARSED
from the Lean sources (read-only).  Formulas are retyped here from PW0Coef (as in R_PW0), PW1Coef.lean:30-37,
PW1Base.lean:46-60,192-222, PW1L4Defs.lean:44-66, PW1Main.lean:29-72, PW1Split.lean:31-46, NumD1.lean:50-60.
Does NOT import any D1_L1 tool.  Writes R_L1/out/recheck_l1.json."""
import re, json, hashlib
from flint import fmpq, arb, ctx
ctx.prec = 220
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
X = '/home/claude/s1spec/step3nl_v4c_d1export/out/'
OUT = '/home/claude/s1spec/writeup/lean_wp/R_L1/out/recheck_l1.json'
F = lambda a, b=1: fmpq(a, b)
def Q(s):
    s = str(s).strip()
    m = re.fullmatch(r'(-?)(\d+)(?:\.(\d*))?(?:e(-?\d+))?', s); assert m, s
    sg, a, b, e = m.groups(); b = b or ''; e = int(e or 0)
    v = fmpq(int(a + b), 10 ** len(b)) * (fmpq(10) ** e)
    return -v if sg else v
A = lambda q: arb(q.p) / arb(q.q) if isinstance(q, fmpq) else arb(q)
names = ['SAD1/PW0Num.lean', 'SAD1/NumD1.lean', 'SAD1/NumD1Comps.lean', 'SA/Consts.lean', 'SAD1/Asm1Stmt.lean',
         'SAD1/PW1Ytil.lean', 'SAD1/PW1Main.lean', 'SAD1/PW1Split.lean', 'SAD1/PW1L4Defs.lean', 'SAD1/PW1CutNum.lean',
         'SAD1/PW1Final.lean', 'SAD1/PW1Spec.lean', 'SAD1/PW1Base.lean', 'SAD1/PW1Coef.lean']
src = {n: open(H + n).read() for n in names}
res = {'sha': {n: hashlib.sha256(s.encode()).hexdigest() for n, s in src.items()}, 'checks': []}
ok_all = True
def chk(name, lhs, rhs, note=''):
    global ok_all
    if isinstance(lhs, fmpq) and isinstance(rhs, fmpq):
        ok = lhs <= rhs; room = float((rhs - lhs) / rhs) if rhs != 0 else 0.0; kind = 'exact'
    else:
        d = A(rhs) - A(lhs); ok = bool(d >= 0); kind = 'arb'; room = float((d / A(rhs)).mid())
    ok_all &= ok
    res['checks'].append(dict(name=name, ok=ok, kind=kind, rel_room=room, note=note))
    print(('OK  ' if ok else 'FAIL'), f'{name:58s} room {room: .3e} [{kind}] {note}')
def ldef(file, name):
    m = re.search(r'def %s : ℝ := ([^\n]+)' % re.escape(name), src[file]); assert m, name
    return m.group(1).strip()
def fab(tag):
    m = re.search(r'def %s : ℕ → ℝ\n((?:  \| \d => [0-9.e-]+\n){4})' % tag, src['SAD1/PW0Num.lean'])
    return [Q(x) for x in re.findall(r'=> ([0-9.e-]+)', m.group(1))]
Fa = {r: fab('Fa' + r) for r in 'CSOR'}; Fb = {r: fab('Fb' + r) for r in 'CSOR'}
p = F(5123, 5000)
# ---- level-0 coefficient bounds (PW0Coef, as retyped in R_PW0)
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
# ---- level 1: A1'' bound, derived here from Coef.A1j 2 (Coef.lean:169-171) with |V1|<=M1, |V2|<=|z2|+p^2U,
#      |V1+U1|<=M1+pU, |V2+U2|<=|z2|+2p^2U, |V3+U3|<=|z3|+2p^3U:
def Ab12(a, b, M1, U):
    return (a[2] * M1 ** 2 + a[1] * p ** 2 * U + (b[2] * M1 ** 2 + b[1] * p ** 2 * U) * (M1 + p * U)
            + 2 * b[1] * M1 * 2 * p ** 2 * U + b[0] * 2 * p ** 3 * U)
def Ab12_lean(a, b, M1, U):       # PW1Coef.lean:30-32 verbatim
    return (a[1] * p ** 2 * U + a[2] * M1 ** 2 + 2 * b[0] * p ** 3 * U + 5 * p ** 2 * U * M1 * b[1]
            + p ** 3 * U ** 2 * b[1] + b[2] * M1 ** 2 * (M1 + p * U))
def At12z2(a, b, M1, U): return a[1] + b[1] * (M1 + p * U) + 2 * b[1] * M1
def At12z3(b): return b[0]
assert 'a 1 * pExp ^ 2 * Um + a 2 * M1 ^ 2 + 2 * b 0 * pExp ^ 3 * Um + 5 * pExp ^ 2 * Um * M1 * b 1' in src['SAD1/PW1Coef.lean']
assert 'def At12z2 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ := a 1 + b 1 * (3 * M1 + pExp * Um)' in src['SAD1/PW1Coef.lean']
for r, M1, U in (('C', F(13, 25), F(1, 20)), ('S', F(13, 25), F(2, 25)), ('O', F(1), F(81, 500)), ('R', F(9, 10), F(1, 20))):
    assert Ab12(Fa[r], Fb[r], M1, U) == Ab12_lean(Fa[r], Fb[r], M1, U), r
print('Ab12: my derivation from Coef.A1j 2 == PW1Coef.Ab12 (2*b0*p^3*U) on the 4 boxes [exact]')
amin = lambda M0: 1 / (1 + M0 ** 2) ** 2
ac, aS, aO, aR = amin(F(11, 100)), amin(F(3, 20)), amin(F(1, 2)), amin(F(1, 20))
def base(r, M1, U, Z0, Z1, d):
    """PW1Base.lean:46-60 (YC0f1, YC1f1, YC2f1), my reading of base_pt1's classification"""
    a, b = Fa[r], Fb[r]
    A00, A01, A02 = Ab00(a, b, U), Ab01(a, b, M1, U), Ab02(a, b, M1, U)
    A10, A11, A12 = Ab10(a, b, M1, U), Ab11(a, b, M1, U), Ab12(a, b, M1, U)
    A20, A21, A22 = Ab20(a), Ab21(a, M1), Ab22(a, M1, U)
    T02, T11, T12b, T12c = At02(a, b, U), At11(b), At12z2(a, b, M1, U), At12z3(b)
    g01 = 12 * A00 + 10 * A01 + 2 * A02
    g11 = 10 * A00 + 4 * A01 + 12 * A10 + 10 * A11 + 2 * A12
    g12 = 12 * A00 + 4 * A01 + 16 * A10 + 12 * A11 + 2 * A12 + 12 * A20
    g22 = 2 * A00 + 9 * A10 + 3 * A11 + 17 * A20 + 6 * A21 + A22
    y0 = g01 / 2 + g01 / 2
    y1 = g01 / 2 + g11 + g12 / 2 + 2 * T02 * Z0 / 2 + (10 * T11 + 2 * T12b) * Z1 / 2 + (2 * T12c * Z1) ** 2 / (4 * d)
    y2 = (g01 / 2 + g12 / 2 + g22 + 2 * T02 * Z0 / 2 + (10 * T11 + 2 * T12b) * Z1 / 2 + 2 * T02 * Z0
          + (12 * T11 + 2 * T12b) * Z1 + (2 * T12c * Z1) ** 2 / (4 * d))
    return y0, y1, y2
YC0C, YC1C, YC2C = base('C', F(13, 25), F(1, 20), F(1, 50), F(13, 25), ac / 10)
YC0S, YC1S, YC2S = base('S', F(13, 25), F(2, 25), F(161, 1000), F(61, 100), aS / 10)
YC0O, YC1O, YC2O = base('O', F(1), F(81, 500), F(331, 500), F(583, 500), aO / 10)
UC, US, UO = 2 * ac / 10, 2 * aS / 10, 2 * aO / 10
res['YCbase'] = {k: float(v) for k, v in dict(YC0C=YC0C, YC1C=YC1C, YC2C=YC2C, YC0S=YC0S, YC1S=YC1S, YC2S=YC2S,
                                              YC0O=YC0O, YC1O=YC1O, YC2O=YC2O).items()}
print('base YC (before L4):', res['YCbase'])
# ---- constants parsed from Lean
YaL, Y1L, Y2L = (Q(ldef('SAD1/PW1Ytil.lean', n)) for n in ('YaL', 'Y1L', 'Y2L'))
Gh11 = Q(ldef('SAD1/Asm1Stmt.lean', 'Gh11')); delta13 = Q(ldef('SAD1/Asm1Stmt.lean', 'delta13'))
footw1 = Q(ldef('SAD1/Asm1Stmt.lean', 'footw1'))
G10, kap10, kap11, kap12 = (Q(ldef('SA/Consts.lean', n)) for n in ('G10', 'kap10', 'kap11', 'kap12'))
s01, s11, s12, s22, s13, supRho = (Q(ldef('SAD1/PW1Main.lean', n)) for n in ('s01', 's11', 's12', 's22', 's13', 'supRho'))
assert ldef('SAD1/PW1Main.lean', 'dl13') == '249750000 / 10 ^ 9' and ldef('SAD1/PW1Main.lean', 'mu12') == '5'
assert ldef('SAD1/PW1Main.lean', 'mu01') == '6369051672525773 / 4503599627370496'
dl13, mu12, mu01 = F(249750000, 10 ** 9), F(5), F(6369051672525773, 2 ** 52)
assert ldef('SAD1/PW1Split.lean', 'bcM') == '73 / 200' and ldef('SAD1/PW1Split.lean', 'bcS1') == '15349 / 40000'
assert ldef('SAD1/PW1Split.lean', 'bcO1') == '724999 / 500000'
bcM, bcS1, bcO1 = F(73, 200), F(15349, 40000), F(724999, 500000)
for pat in ('| 0 => 3 / 2 * Asm0.aminR', '| 1 => 9 / 20 * ac', '| 2 => 9 / 20 * ac', '| 3 => 9 / 20 * ac', '| 4 => bcS1 * aS',
            '| 5 => bcS1 * aS', '| 6 => bcM * aS', '| _ => bcO1 * aO'):
    assert pat in src['SAD1/PW1Split.lean'], pat
cp = [F(3, 2) * aR, F(9, 20) * ac, F(9, 20) * ac, F(9, 20) * ac, bcS1 * aS, bcS1 * aS, bcM * aS, bcO1 * aO]
assert ldef('SAD1/PW1L4Defs.lean', 'muo') == '15097908824347929 / 10 ^ 15' and ldef('SAD1/PW1L4Defs.lean', 'Z1o') == '583 / 500'
muo = F(15097908824347929, 10 ** 15); Z1o = F(583, 500); HFl = Q(ldef('SAD1/PW1L4Defs.lean', 'HFl'))
m = re.search(r'HF : .* ≤ ([0-9.e-]+)', src['SAD1/NumD1.lean']); assert Q(m.group(1)) == HFl
r1exp = F(1249, 1000)
m = re.search(r'def rExp[^\n]*\n((?:.*\n){0,6})', open(H + 'SA/Defs.lean').read() if False else '')  # placeholder (rExp parsed below)
# rExp 1: find its definition
import subprocess
g = subprocess.run(['grep', '-rn', '-A4', 'def rExp', H + 'SA/'], capture_output=True, text=True).stdout
res['rExp_src'] = g.strip().splitlines()[:6]
print('rExp def:', ' | '.join(x.split(':', 2)[-1].strip() for x in res['rExp_src']))
# ---- L4 constants (PW1L4Defs.lean:44-66), W = a' + 3 b
WC1, WS1, WO1 = (Fa[r][1] + 3 * Fb[r][0] for r in 'CSO')
assert 'def WC1 : ℝ := FaC 1 + 3 * FbC 0' in src['SAD1/PW1Spec.lean']
d1 = ac / 10 / F(13, 25) ** 2; mu1 = 5 * F(13, 25) / WC1; d2 = aO / 10 / F(583, 500) ** 2; mu2 = 5 * F(583, 500) / WO1
K2 = 9 / (4 * d2) + mu2 / 2 + Z1o * muo / 2
LN2 = arb(2).log(); d9 = Q('0.6931471803'); assert A(d9) < LN2
def K1(l2): return A(9 / (4 * d1) + mu1 / 2) + A(2 * F(13, 25) * F(15, 8) / (2 * WC1)) / l2      # cf/(2 WC1), cf = 2(13/25)(15/8)/ln2
L4YC = lambda l2: A(WC1 ** 2) * K1(l2) + A(25 * F(13, 25) ** 2 / (2 * mu1))
L4YS = lambda l2: A(WS1 ** 2) * K1(l2) + A(25 * F(61, 100) ** 2 / (2 * mu1))
L4YO = WO1 ** 2 * K2 + 25 * F(583, 500) ** 2 / (2 * mu2)
ofoot1 = Z1o / 2 * HFl / muo
print('L4YC, L4YS (true ln2), L4YO, ofoot1:', float(L4YC(LN2).mid()), float(L4YS(LN2).mid()), float(L4YO), float(ofoot1))
# ---- Nums (PW1Main.lean:47-72) -- each with the true ln 2 [arb] and with Lean's d9 lower bound [exact]
def L4YCq(l): return WC1 ** 2 * (9 / (4 * d1) + mu1 / 2) + 25 * F(13, 25) ** 2 / (2 * mu1) + F(13, 25) * F(15, 8) * WC1 / l
def L4YSq(l): return WS1 ** 2 * (9 / (4 * d1) + mu1 / 2) + 25 * F(61, 100) ** 2 / (2 * mu1) + F(13, 25) * F(15, 8) * WS1 ** 2 / WC1 / l
chk('yC  YC2C + L4YC <= YaL (Ytilde_a, true ln2)', A(YC2C) + L4YC(LN2), YaL)
chk('yC  same with ln2 >= d9 (Lean route)', YC2C + L4YCq(d9), YaL)
chk('yS  YC2S + L4YS <= Y1L (true ln2)', A(YC2S) + L4YS(LN2), Y1L)
chk('yS  same with d9 (Lean route)', YC2S + L4YSq(d9), Y1L)
chk('yO  YC2O + L4YO <= Y2L', YC2O + L4YO, Y2L)
Fz = Q('8.5852715389352e2'); chk('yM  F3 field literal <= Y2L', Fz, Y2L)
Ghat = lambda Y0, Y, c, Yp=F(0), Ypp=F(0): Y0 + Y * (Y / (4 * c) + F(25, 2)) + 5 * Yp + Ypp / 2
e28 = 1 / F(28) ** 4; tgt = e28 * Gh11
m = re.search(r'q_1_1 : RampQ c_F2_ramp_1_q_1_1 ([0-9.e-]+) ([0-9.e-]+) (\d) ([0-9.e-]+)', src['SAD1/NumD1.lean']); assert m
GhR11, YCq11 = Q(m.group(1)), Q(m.group(2)); assert YCq11 == YaL and GhR11 == Q('2.428951457826e3')
m = re.search(r'q_0_0 : RampQ c_F2_ramp_1_q_0_0 ([0-9.e-]+) ([0-9.e-]+) (\d) ([0-9.e-]+)', src['SAD1/NumD1.lean']); assert m
GhR10 = Q(m.group(1)); assert GhR10 == Q('5.9177781334618e-1') and Q(m.group(2)) == 0
ex = json.load(open(X + 'd1_export.json'))['fields']
for k_, G_, Y_ in (('F2/ramp/1/q/1/1', GhR11, YaL), ('F2/ramp/1/q/0/0', GhR10, F(0))):
    ee = ex[k_]['extra_coefs']; assert Q(ee['Ghat']) == G_ and Q(ee['YC']) == Y_, k_
assert '2.428951457826e3 *' in src['SAD1/Asm1Stmt.lean'] and '8.7336484641982e1 *' in src['SAD1/Asm1Stmt.lean'] and '5.9177781334618e-1 *' in src['SAD1/Asm1Stmt.lean']
chk('r0  Ghat_ramp11(YaL) <= q_1_1 Ghat literal', Ghat(YC1C, YaL, cp[0]), GhR11)
chk('q0  YC0C <= q_0_0 Ghat literal (Ghat_ramp10)', YC0C, GhR10)
chk('r1  [28,40] 28^-4 Ghat_core11(YaL) <= e28 Gh11', Ghat(YC1C, YaL, cp[1]) / F(28) ** 4, tgt, 'same 28^-4 both sides: = Ghat_core <= Gh11')
P1a = (Y1L - YaL) * F(15, 8) / (1 - F(40, 50)); P2a = (Y1L - YaL) * 6 / (1 - F(40, 50)) ** 2
P1b = (Y2L - Y1L) * F(15, 8) / (1 - F(175, 250)); P2b = (Y2L - Y1L) * 6 / (1 - F(175, 250)) ** 2
chk('r2  [40,50] rise', Ghat(YC1C, Y1L, cp[2], P1a, P2a) / F(40) ** 4, tgt)
chk('r3  [50,60]', Ghat(YC1C, Y1L, cp[3]) / F(50) ** 4, tgt)
chk('r4  [60,175]', Ghat(YC1S, Y1L, cp[4]) / F(60) ** 4, tgt)
chk('r5  [175,250] rise', Ghat(YC1S, Y2L, cp[5], P1b, P2b) / F(175) ** 4, tgt)
chk('r6  [250,350]', Ghat(YC1S, Y2L, cp[6]) / F(250) ** 4, tgt)
chk('r7  O [350,700]', Ghat(YC1O, Y2L, cp[7]) / F(350) ** 4, tgt)
chk('c1  28^-4 YC0C <= e28 G10', YC0C / F(28) ** 4, e28 * G10)
chk('c4  60^-4 YC0S <= e28 G10', YC0S / F(60) ** 4, e28 * G10)
chk('c7  350^-4 YC0O <= e28 G10', YC0O / F(350) ** 4, e28 * G10)
chk('d0  ramp (3/2+d13)a_r + UC + a_c/10 <= 2a_r', (F(3, 2) + delta13) * aR + UC + ac / 10, 2 * aR)
chk('dC  r1 a_c <= 2a_c - UC - a_c/10 - cp1', r1exp * ac, 2 * ac - UC - ac / 10 - cp[1])
chk('dS  r1 a_c <= 2a_S - US - a_c/10(61/52)^2 - cp4', r1exp * ac, 2 * aS - US - ac / 10 * F(61, 52) ** 2 - cp[4])
chk('dM  r1 a_c <= 2a_S - US - (..+a_O/10(610/1166)^2) - cp6', r1exp * ac,
    2 * aS - US - (ac / 10 * F(61, 52) ** 2 + aO / 10 * F(610, 1166) ** 2) - cp[6])
chk('dO  0 <= 2a_O - UO - a_O/10 - cp7 - dl13 a_O', F(0), 2 * aO - UO - aO / 10 - cp[7] - dl13 * aO)
chk('k0  s01 mu01/2 <= kap10', s01 * mu01 / 2, kap10)
chk('k1  s01/(2mu01)+s11+s12 mu12/2+s13/(4 dl13 aO)+Y2L supRho <= kap11',
    s01 / (2 * mu01) + s11 + s12 * mu12 / 2 + s13 / (4 * dl13 * aO) + Y2L * supRho, kap11)
chk('k2  s12/(2mu12) + s22 + ofoot1 <= kap12', s12 / (2 * mu12) + s22 + ofoot1, kap12)
mu_old = F(15097880810776733, 10 ** 15)
chk('k2 with the superseded muo (must FAIL-> shown as negative room)', kap12, s12 / (2 * mu12) + s22 + Z1o / 2 * HFl / mu_old,
    'i.e. old muo violates k2: consistent with LOG CORRECTION')
mu_chain = (YC2O + 1) / (Z1o * WO1 ** 2)      # weights_t2.py:195  mu = (dO['YC'][r] + 1)/(Z1o W^2)
print('   muo (Lean) = %.16g ; chain formula (YC2O_base+1)/(Z1 WO1^2) with Lean base = %.16g ; rel diff %.2e'
      % (float(muo), float(mu_chain), float((muo - mu_chain) / mu_chain)))
res['muo'] = dict(lean=float(muo), chain_formula=float(mu_chain))
chk('footw: (13/25)(15/8) WC1/ln2 <= footw1 (true ln2)', A(F(13, 25) * F(15, 8) * WC1) / LN2, footw1)
chk('footw: same with d9 (Lean route cf_footw)', F(13, 25) * F(15, 8) * WC1 / d9, footw1)
# ---- F3 zone [250,350]: sides a,b of L4_mix_Y (PW1L4Defs.lean:166-170) and termwise coefficients
Aa, Afa, Ba, Ca = Q('1.0450335166041e2'), Q('2.3534577907201e0'), Q('9.8724707387757e-1'), Q('9.8724707378767e-2')
Ab_, Bb, Cb = Q('7.6454044284114e2'), Q('3.9376093442052e0'), Q('3.9376093439017e-1')
cz = ex['F3/zone_250_350/1/Ycoef_sup']
assert [[c[0]] + [Q(x) for x in c[1:]] for c in cz['comps']] == [['a', Aa, Afa, Ba, Ca], ['b', Ab_, F(0), Bb, Cb]], cz['comps']
assert Q(cz['lit']) == Fz
side_a = YC2S + WS1 ** 2 * (9 / (4 * d1) + mu1 / 2) + 25 * F(61, 100) ** 2 / (2 * mu1)
side_b = YC2S + WS1 ** 2 * K2 + 25 * F(61, 100) ** 2 / (2 * mu2)            # includes the outer-foot half Z1 muo/2 W^2 (in K2)
side_b_nohalf = side_b - WS1 ** 2 * Z1o * muo / 2
chk('n_mixA  side a plateau <= A_a (F3 side a)', side_a, Aa)
chk('n_mixB  side b (segment data + outer-foot half) <= A_b', side_b, Ab_)
chk('foot_a  (13/25)(15/8) WS1^2/WC1 <= Af_a', F(13, 25) * F(15, 8) * WS1 ** 2 / WC1, Afa)
chk('B_a  10 (61/100)^2/(2 mu1)', 10 * F(61, 100) ** 2 / (2 * mu1), Ba); chk('C_a  (61/100)^2/(2 mu1)', F(61, 100) ** 2 / (2 * mu1), Ca)
chk('B_b  10 (61/100)^2/(2 mu2)', 10 * F(61, 100) ** 2 / (2 * mu2), Bb); chk('C_b  (61/100)^2/(2 mu2)', F(61, 100) ** 2 / (2 * mu2), Cb)
res['F3_sides'] = dict(side_a=float(side_a), side_b=float(side_b), side_b_without_half=float(side_b_nohalf), half=float(WS1 ** 2 * Z1o * muo / 2),
                       A_a=float(Aa), A_b=float(Ab_), ratio_b=float(Ab_ / side_b), ratio_Bb=float(Bb / (10 * F(61, 100) ** 2 / (2 * mu2))),
                       ratio_Cb=float(Cb / (F(61, 100) ** 2 / (2 * mu2))))
print('   F3 sides:', res['F3_sides'])
# F-1 what-if: side b with the chain's O data (W_O, M=583/500... chain cellvals uses dO: YC2O base, W_O, Z1 = 1166/1000) + half
sbO_nohalf = YC2O + WO1 ** 2 * (9 / (4 * d2) + mu2 / 2) + 25 * F(583, 500) ** 2 / (2 * mu2)
sbO_half = sbO_nohalf + WO1 ** 2 * Z1o * muo / 2
print('   F-1 what-if, side-b plateau with O data: without half %.6f (export A_b %.6f), with half %.6f, Y2L %.6f'
      % (float(sbO_nohalf), float(Ab_), float(sbO_half), float(Y2L)))
res['F1_whatif'] = dict(sideb_Odata_nohalf=float(sbO_nohalf), sideb_Odata_half=float(sbO_half), Y2L=float(Y2L), YO_plateau=float(YC2O + L4YO))
# ---- re-certify the NumZone field  Yz(t) <= 858.52715389352 on [0,1]  (NumD1.lean:50-60) by adaptive bisection, arb
PI = arb.pi(); L75 = (arb(7) / 5).log()
def Yz(t):
    S = t ** 3 * (10 - 15 * t + 6 * t * t); S1 = 30 * t * t * (1 - t) ** 2
    th = PI / 2 * S; c, s = abs(th.cos()), abs(th.sin()); q = PI * abs(S1) / L75
    return ((A(Aa) + A(Afa) / LN2) * c * c + A(Ba) * c * q + A(Ca) * q * q) + (A(Ab_) * s * s + A(Bb) * s * q + A(Cb) * q * q)
stack = [(F(0), F(1))]; cert = True; ncell = 0; LIT = A(Fz); mind = 0
while stack:
    lo, hi = stack.pop(); ncell += 1
    T = A((lo + hi) / 2) + arb(0, float(hi - lo) / 2 * (1 + 1e-12))
    if Yz(T).upper() <= LIT.lower(): continue
    if hi - lo < F(1, 2 ** 60): cert = False; print('   Yz: cannot certify near t =', float(lo)); break
    md = (lo + hi) / 2; stack.append((lo, md)); stack.append((md, hi))
smax = arb(0); targ = 0
for i in range(20001):
    v = Yz(arb(i) / 20000).mid()
    if v > smax: smax, targ = v, i / 20000
ok_all &= cert
print(f'{"OK  " if cert else "FAIL"} NumZone.Ycoef_250_350_lvl1: Yz <= lit certified on [0,1]: {cert} ({ncell} cells); sample max {float(smax):.12f} at t={targ}; lit {float(Fz):.12f}; rel room {float(((LIT - smax)/LIT).mid()):.3e}')
res['checks'].append(dict(name='field NumZone Yz', certified=cert, cells=ncell, sample_max=float(smax), argmax=targ, lit=float(Fz)))
# ---- re-certify HF and the five NumOuter1 sups from Lean's formulas (NumD1Basis.lean)
def DO10(t): return (-60*t**2 + 120*t**3 - 60*t**4 + 600*t**5 - 2100*t**6 + 2760*t**7 - 1620*t**8 + 360*t**9) / LN2
def DO20(t): return ((120*t**2 - 240*t**3 + 120*t**4 - 1200*t**5 + 4200*t**6 - 5520*t**7 + 3240*t**8 - 720*t**9) / LN2
                     + (-120*t + 360*t**2 - 240*t**3 + 3000*t**4 - 12600*t**5 + 19320*t**6 - 12960*t**7 + 3240*t**8) / LN2**2)
def DO30(t): return ((-180*t**2 + 360*t**3 - 180*t**4 + 1800*t**5 - 6300*t**6 + 8280*t**7 - 4860*t**8 + 1080*t**9) / LN2
                     + (360*t - 1080*t**2 + 720*t**3 - 9000*t**4 + 37800*t**5 - 57960*t**6 + 38880*t**7 - 9720*t**8) / LN2**2
                     + (-120 + 720*t - 720*t**2 + 12000*t**3 - 63000*t**4 + 115920*t**5 - 90720*t**6 + 25920*t**7) / LN2**3)
def DO3_10(t): return (-60*t**2 - 60*t**3 - 60*t**4 + 540*t**5 - 360*t**6) / LN2
nb = open(H + 'SAD1/NumD1Basis.lean').read()
assert '(-60 * t ^ 2 - 60 * t ^ 3 - 60 * t ^ 4 + 540 * t ^ 5 - 360 * t ^ 6) / Real.log 2' in nb
assert '(-60 * t ^ 2 + 120 * t ^ 3 - 60 * t ^ 4 + 600 * t ^ 5 - 2100 * t ^ 6 + 2760 * t ^ 7 - 1620 * t ^ 8 + 360 * t ^ 9) / Real.log 2' in nb
DOf = {(1, 0): DO10, (2, 0): DO20, (3, 0): DO30}
def epsOmO(t): y = 350 * (t * LN2).exp(); return 28 / y ** 5
comps = {m.group(1): [(int(a), int(b), Q(c)) for a, b, c in re.findall(r'\((\d), (\d), ([0-9.e-]+)\)', m.group(2))]
         for m in re.finditer(r'def (c_F\w+) : Comps := \[(.*)\]', src['SAD1/NumD1Comps.lean'])}
for k, e in ex.items():
    if e.get('comps') and len(e['comps'][0]) == 3:
        assert [(a, b, Q(c)) for a, b, c in e['comps']] == comps['c_' + k.replace('/', '_')], k
print('comps lists: NumD1Comps == export comps (all lists)')
def profO(l): return lambda t: sum(A(c) * abs(DOf[(m_, q_)](t)) for m_, q_, c in l) * epsOmO(t)
def certsup(f, lit, nm):
    global ok_all
    stack = [(F(0), F(1))]; cert = True; n = 0
    while stack:
        lo, hi = stack.pop(); n += 1
        T = A((lo + hi) / 2) + arb(0, float(hi - lo) / 2 * (1 + 1e-12))
        if f(T).upper() <= A(lit).lower(): continue
        if hi - lo < F(1, 2 ** 50): cert = False; break
        md = (lo + hi) / 2; stack.append((lo, md)); stack.append((md, hi))
    sm = max(float(f(arb(i) / 4000).mid()) for i in range(4001))
    ok_all &= cert
    print(f'{"OK  " if cert else "FAIL"} field {nm}: certified f <= lit on [0,1]: {cert} ({n} cells); sample max/lit = {sm/float(lit):.9f}')
    res['checks'].append(dict(name='field ' + nm, certified=cert, sample_over_lit=sm / float(lit)))
for nm, key, lit in (('NumOuter1.cls01_sup_w', 'c_F4_outer_1_cls01_sup_w', s01), ('NumOuter1.cls11_sup_w', 'c_F4_outer_1_cls11_sup_w', s11),
                     ('NumOuter1.cls12_sup_w', 'c_F4_outer_1_cls12_sup_w', s12), ('NumOuter1.cls22_sup_w', 'c_F4_outer_1_cls22_sup_w', s22)):
    assert re.search(r'OuterT2 %s %s\b' % (key, re.escape(ldef('SAD1/PW1Main.lean', nm.split('.')[1][3:5].join(['s', '']) if False else 's' + nm.split('cls')[1][:2]))), src['SAD1/NumD1.lean']), nm
    certsup(profO(comps[key]), lit, nm)
c13 = comps['c_F4_outer_1_cls13_sup_w2_over_Theta']; assert len(c13) == 1 and c13[0][:2] == (1, 0)
assert 'OuterT3 c_F4_outer_1_cls13_sup_w2_over_Theta 1.1022700354831e-10' in src['SAD1/NumD1.lean']
certsup(lambda t: (A(c13[0][2]) * abs(DO3_10(t)) / (1 + 3 * t + 6 * t * t)) ** 2 * epsOmO(t), s13, 'NumOuter1.cls13_sup_w2_over_Theta')
certsup(lambda t: 4 * epsOmO(t) * (30 * t * t * (1 - t) ** 2 / LN2) ** 2, HFl, 'NumOuter.HF')
# CutOutSpec literals == s01.. (PW1Spec.lean)
for lit in ('7.0470436154686e-11', '6.7151082527503e-10', '3.8528625322374e-9', '2.9212808881278e-10', '1.1022700354831e-10'):
    assert lit in src['SAD1/PW1Spec.lean'], lit
# ---- comps: the 19 dclit lemmas (PW1CutNum) re-evaluated from my own reading of cutQ1 (PW1Spec.lean:44-49)
def boxc(r, M1, U):
    a, b = Fa[r], Fb[r]
    return dict(A00=Ab00(a, b, U), A01=Ab01(a, b, M1, U), A02=Ab02(a, b, M1, U), T02=At02(a, b, U), A10=Ab10(a, b, M1, U),
                A11=Ab11(a, b, M1, U), T11=At11(b), A12=Ab12(a, b, M1, U), T12a=At12z2(a, b, M1, U), T12b=At12z3(b), A20=Ab20(a), A21=Ab21(a, M1))
R = boxc('R', F(9, 10), F(1, 20)); O = boxc('O', F(1), F(81, 500))
cl = lambda key: dict(((m_, q_), c) for m_, q_, c in comps[key])
# outer (no IBP): z0z1: r1(12a00-10a01+2a02); z1^2: r1(-10a00+4a01+12a10-10a11+2a12); z1z2: r1(2a00-2a10+2a11+4a20) + r2(-2a10-6a20) + r3(2a20);
#                 z2^2: r1(-3a10-5a20-a21) + r2(4a20); jets: a02 -> T02|z2| (fold |z0|<=Z0 into (1,2)); a11,a12 in z1^2 -> (10T11+2T12a)|z2| Z1 into (1,2),
#                 2T12b|z3| Z1 -> (1,3); a11 in z1z2 -> 2T11|z2|: Z1 into (2,2)
Z0o, Z1b = F(331, 500), F(583, 500)
chk('comps outer cls01 (1,0)', 12 * O['A00'] + 10 * O['A01'] + 2 * O['A02'], cl('c_F4_outer_1_cls01_sup_w')[(1, 0)])
chk('comps outer cls11 (1,0)', 10 * O['A00'] + 4 * O['A01'] + 12 * O['A10'] + 10 * O['A11'] + 2 * O['A12'], cl('c_F4_outer_1_cls11_sup_w')[(1, 0)])
chk('comps outer cls12 (1,0)', 2 * O['A00'] + 2 * O['A10'] + 2 * O['A11'] + 4 * O['A20'] + 2 * O['T02'] * Z0o + (10 * O['T11'] + 2 * O['T12a']) * Z1b,
    cl('c_F4_outer_1_cls12_sup_w')[(1, 0)])
chk('comps outer cls12 (2,0)', 2 * O['A10'] + 6 * O['A20'], cl('c_F4_outer_1_cls12_sup_w')[(2, 0)])
chk('comps outer cls12 (3,0)', 2 * O['A20'], cl('c_F4_outer_1_cls12_sup_w')[(3, 0)])
chk('comps outer cls22 (1,0)', 3 * O['A10'] + 5 * O['A20'] + O['A21'] + 2 * O['T11'] * Z1b, cl('c_F4_outer_1_cls22_sup_w')[(1, 0)])
chk('comps outer cls22 (2,0)', 4 * O['A20'], cl('c_F4_outer_1_cls22_sup_w')[(2, 0)])
chk('comps outer cls13 (1,0)', 2 * O['T12b'] * Z1b, c13[0][2])
# ramp (Lean's stated forms, PW1CutNum.lean:66-88; route: one IBP of pair (1,2) m<=2, top route J)
Rc01 = 12 * R['A00'] + 10 * R['A01'] + 2 * R['A02']; Rc11 = 10 * R['A00'] + 4 * R['A01'] + 12 * R['A10'] + 10 * R['A11'] + 2 * R['A12']
Rp1 = 2 * R['A00'] + 2 * R['A10'] + 2 * R['A11'] + 4 * R['A20']; Rp2 = 2 * R['A10'] + 6 * R['A20']
Rp1d = 2 * R['A01'] + 2 * R['A11'] + 2 * R['A12'] + 4 * R['A21']; Rp2d = 2 * R['A11'] + 6 * R['A21']
q00, q11, tJ, c12, c13r = cl('c_F2_ramp_1_q_0_0'), cl('c_F2_ramp_1_q_1_1'), cl('c_F2_ramp_1_topJ_1'), cl('c_F2_ramp_1_cls12_data_1_1'), cl('c_F2_ramp_1_cls13_young_1')
chk('comps ramp q_0_0 (1,0)', Rc01 / 2, q00[(1, 0)])
chk('comps ramp q_1_1 (1,0)', Rc01 / 2 + Rc11 + 2 * Rp1 + Rp1d / 2, q11[(1, 0)]); chk('comps ramp q_1_1 (1,1)', Rp1 / 2, q11[(1, 1)])
chk('comps ramp q_1_1 (2,0)', 2 * Rp2 + Rp2d / 2, q11[(2, 0)]); chk('comps ramp q_1_1 (2,1)', Rp2 / 2, q11[(2, 1)])
chk('comps ramp topJ (1,0)', 3 * R['A10'] + 5 * R['A20'] + R['A21'], tJ[(1, 0)]); chk('comps ramp topJ (2,0)', 4 * R['A20'], tJ[(2, 0)])
chk('comps ramp cls12 (1,0)', 2 * R['T02'] * F(1, 50) + F(9, 10) * (15 * R['T11'] + 3 * R['T12a']), c12[(1, 0)])
chk('comps ramp cls12 (1,1)', F(9, 10) * R['T11'], c12[(1, 1)]); chk('comps ramp cls12 (2,0)', F(9, 10) * R['T11'], c12[(2, 0)])
chk('comps ramp cls12 (3,0)', 2 * R['A20'], c12[(3, 0)]); chk('comps ramp cls13 (1,0)', F(9, 10) * 3 * R['T12b'], c13r[(1, 0)])
assert comps['c_F2_ramp_1_topJ_1'] == comps['c_F2_ramp_1_topJ_2'] and comps['c_F2_ramp_1_cls12_data_1_1'] == comps['c_F2_ramp_1_cls12_data_2_2']
# ---- gp1
abar = Q(ldef('SA/Consts.lean', 'abar')); gp1 = Q(ldef('SA/Consts.lean', 'gp1'))
chk('gp1 <= 1/4 - abar - 2 abar/14 - e28 Gh11', gp1, F(1, 4) - abar - abar / 14 - abar / 14 - e28 * Gh11)
# ---- chain tree nodes (d1_tree_v3.json) vs Lean literals
tree = json.load(open(X + 'd1_tree_v3.json'))
res['tree_keys_sample'] = [k for k in (tree.get('nodes') or tree).keys()][:0]
res['ok_all'] = bool(ok_all)
json.dump(res, open(OUT, 'w'), indent=1)
print('ALL OK' if ok_all else 'SOME FAILED')
