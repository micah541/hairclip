#!/usr/bin/env python3
"""Gate PF (DESIGN1 sec. 4.4, PF1-PF4): Lean-shaped replay of the flux lemma v2 certificate and re-choice of the
Flux2/ConstsR literals.

Lean shape = every input the Lean proof will hold as a literal is rounded OUTWARD to 6 significant decimal digits
(FluxShellNum / ChartNum convention of DESIGN1), the K0 bootstrap constants are taken as the Lean literals
(C0_2 <= 116.3593, C1_2 <= 0.2605999 of SAProof/LeafBox.lean:127-146) or above, W(57) is the committed literal
1.3403048e-18, and the Cauchy-Schwarz weights theta_i are the exact rationals stored in flux2_data.json.
The replay follows flux2_data.py (stage X4) and flux2_assemble.py (stage X5) line by line, in arb (200 bits),
and is then checked against
  (a) the certified values (ratio; the replay must sit above them, inputs were moved up),
  (b) the committed literals of Flux2/Consts.lean (room = literal/replay - 1; < 0 = the literal is FALSE in Lean shape),
  (c) a proposed literal set flux2Consts_hairR whose Flux2Arith is checked in EXACT rational arithmetic, conjunct by conjunct.
No pinned file is written.  Output: GATES/out/flux_gate.json."""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcommon as G
from flint import arb, ctx
ctx.prec = 200

FX = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out'
F_DATA, F_COEF, F_C4, F_CERT = (os.path.join(FX, n) for n in ('flux2_data.json', 'flux2_coef.json', 'chart4_shell.json', 'flux2_cert.json'))
F_ASM = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/runs/prod2/t2_A/asm_design_N2ref4.json'
L_CONSTS = os.path.join(G.LEAN, 'Flux2/Consts.lean'); L_TABLE = os.path.join(G.LEAN, 'Cells/Table.lean')
L_LEAFBOX = os.path.join(G.LEAN, 'SAProof/LeafBox.lean'); L_STMT = os.path.join(G.LEAN, 'SA/Statement.lean'); L_EICONST = os.path.join(G.LEAN, 'EIS/Const.lean')
CHK = {}


def ok(name, val):
    CHK[name] = bool(val)
    print('%-96s %s' % (name, bool(val)), flush=True)
    assert val, name


D = json.load(open(F_DATA))['res']; X2 = json.load(open(F_COEF))['res']; X3 = json.load(open(F_C4))['res']; CE = json.load(open(F_CERT))['res']
up = lambda r: Fr(r['up'])               # stored doubles are already outward upper bounds
r6 = lambda x: G.rup(x, 6)
A = G.farb

# ------------------------------------------------------------- Lean-side fixed numbers (read from the Lean sources)
LH = G.lean_defs(L_CONSTS)
ok('Flux2/Consts.lean HairLit has the 23 literals', all(k in LH for k in ('N0bar', 'N1bar', 'N2bar', 'W57', 'd110', 'x3', 'a3', 'n3c', 'n3s', 'n4c', 'n4s',
                                                                         'sig2c', 'sig2s', 'K0bar', 'Dpt', 'Xpt', 'K2pt', 'Cpp', 'Spp', 'slackS', 'Cp', 'Sp')))
SPP_STRUCT = Fr('4.395953e-23')          # flux2Consts_hair.Spp (structure field, not HairLit)
ok('Flux2/Consts.lean: flux2Consts_hair.Spp literal 4.395953e-23 present', '4.395953e-23' in open(L_CONSTS, encoding='utf-8').read())
tab = open(L_TABLE, encoding='utf-8').read(); ok('Cells/Table.lean: twoC = 5.304e-26', 'def twoC : ℚ := 5.304e-26' in tab)
TWOC = Fr('5.304e-26')
eic = open(L_EICONST, encoding='utf-8').read(); ok('EIS/Const.lean: FLUX0 = 1.64e-20, FLUX2 = 8e-20', 'FLUX0 := 1.64e-20' in eic and 'FLUX2 := 8e-20' in eic)
FLUX0, FLUX2 = Fr('1.64e-20'), Fr('8e-20'); MU, EPSI = Fr(2, 25), Fr(3, 100000)     # muL = 0.08, epsI = 3e-5 (Flux2.lean simp set)
lb = open(L_LEAFBOX, encoding='utf-8').read()
ok('LeafBox.lean: C0_2 <= 116.3593, C1_2 <= 0.2605999 (4 N2ref box)', '≤ 116.3593' in lb and '≤ 0.2605999' in lb)

# ------------------------------------------------------------- inputs in Lean shape
# K0 bootstrap constants: the certificate used the 4 N2ref values; the Lean/K0 literals are used where they are larger, and
# for the level-1 export and the Ehat the larger of {certificate value, every literal seen in the tree} (BSMembers.lean:65 comment
# C0_1 <= 1.6635e-4, C1_1 <= 7.6840e-8; SA/Statement Ehdisp; DESIGN1 hairK).  So the replay holds for ANY K0 with
#   Eh <= EH_L, C0_1 <= 1.6635e-4, C1_1 <= 7.6840e-8, C0_2 <= 116.3593, C1_2 <= 0.2605999.
Ecert = [up(e) for e in D['E_hat']]
K0VAR = os.environ.get('GATE_K0', 'wide')
assert K0VAR in ('hairK', 'cert6', 'wide'), K0VAR
# hairK = DESIGN1 sec. 5.4 instantiation (re-tune bhat101); cert6 = the certificate's own 4 N2ref inputs, 6 digits up (covers hairK and every
# committed SA literal: Ehdisp, C0_1 <= 1.6626e-4, C1_1 <= 5.5258e-8); wide = cert6 with the BSMembers.lean:65 doc-comment values C0_1 <= 1.6635e-4,
# C1_1 <= 7.6840e-8.  C0_2, C1_2 = the Lean literals 116.3593, 0.2605999 in all three.
if K0VAR == 'hairK':
    EH_L = [Fr('1.2004e-6'), Fr('1.0442e-4'), Fr('0.0567904')]
    EX1 = dict(C0=Fr('1.6626e-4'), C1=Fr('5.52694e-8'))
else:
    EH_L = [r6(e) for e in Ecert]                                    # 1.21153e-6, 1.04523e-4, 5.83419e-2
    for e_, lit in zip(EH_L, (Fr('1.2004e-6'), Fr('1.0442e-4'), Fr('0.0567904'))):
        ok('Eh literal %s >= hairK/Ehdisp_R %s' % (G.dec(e_), G.dec(lit)), e_ >= lit)
    ok('Eh literal >= SA/Statement Ehdisp (1.2004e-6, 1.0442e-4, 0.056789)', EH_L[0] >= Fr('1.2004e-6') and EH_L[1] >= Fr('1.0442e-4') and EH_L[2] >= Fr('0.056789'))
    EX1 = dict(C0=r6(up(D['export']['1']['C0'])), C1=r6(up(D['export']['1']['C1'])))
    ok('cert6 level-1 export >= committed SA literals (1.6626e-4, 5.5258e-8) and hairK C1_1 5.52694e-8', EX1['C0'] >= Fr('1.6626e-4') and EX1['C1'] >= Fr('5.5258e-8'))
    if K0VAR == 'wide':
        EX1 = dict(C0=max(EX1['C0'], Fr('1.6635e-4')), C1=max(EX1['C1'], Fr('7.6840e-8')))
EX = {1: EX1, 2: dict(C0=Fr('116.3593'), C1=Fr('0.2605999'))}
ok('C0_2 Lean literal 116.3593 >= certificate input 116.35923142', EX[2]['C0'] >= up(D['export']['2']['C0']))
ok('C1_2 Lean literal 0.2605999 >= certificate input 0.26059987544', EX[2]['C1'] >= up(D['export']['2']['C1']))
# chart / profile shell data (A5 shell literals, F2 FluxShellNum literals): 6 digits up
Abar = [r6(up(v)) for v in X3['Abar']]; Bb = {k: r6(up(v)) for k, v in X3['Bbar'].items()}; B422 = r6(up(X3['B422']))
Pint = [r6(up(v)) for v in X3['P_int_ds']]; P2sq = r6(up(X3['P2sq_int_ds'])); Dint = [r6(up(v)) for v in X3['Dd_int_ds']]
Sds = r6(up(X3['S_ds'])); RHO = r6(up(X3['rho_meas'])); E_SH = r6(up(X3['e']))
ok('chart4_shell alpha level is 2.5e-4 (box B-a), w <= 1/2, w1 <= S0V, w2 <= S1V/54.75', X3['boxes']['alpha'] == '2.5e-4' and X3['boxes']['w'] == '0.5')
W57 = LH['W57']; ok('W57 literal >= certified W(57)', W57 >= up(X2['W57']))
SMIN, SMAX, BETA = Fr('54.75'), Fr('57.76'), Fr(2)
YMAX = SMAX + E_SH
TH3 = [Fr(t) for t in D['theta']['level3']]; TH4 = [Fr(t) for t in D['theta']['level4']]
ok('theta weights: sum <= 1 (level 3, level 4), all > 0', sum(TH3) <= 1 and sum(TH4) <= 1 and min(TH3 + TH4) > 0)

# ------------------------------------------------------------- replay of flux2_data.py (X4), arb
SQR = (1 + A(RHO)).sqrt(); sq = lambda v: arb(v).sqrt()
E = [A(e) for e in EH_L]


def zpt(k): return SQR * sq((A(YMAX) / 28) * A(BETA) * E[k])


ypt = {k: zpt(k) + sq(A(Dint[k])) + A(Abar[k]) * sq(A(Sds)) for k in (0, 1)}
Mb = {0: A(SMAX).sqrt() * ypt[0], 1: ypt[1] / A(SMIN).sqrt()}
r2 = zpt(2) + sq(A(Dint[2])) + A(Abar[2]) * sq(A(Sds)) + A(Bb['22']) * sq(A(Pint[2]))
b22 = A(Bb['22']) / A(SMIN).sqrt(); fac2 = A(SMIN) ** arb(-1.5)
ok('level-2 chart absorption factor < 1e-30', (fac2 * b22).upper() < 1e-30)
Mb[2] = fac2 * (r2 + ypt[1]) / (1 - fac2 * b22); ypt[2] = r2 + b22 * Mb[2]
# Lean shape: F3 (FluxDataPt) states MOR <= Mbar l with a LITERAL; every downstream use (N-bars, windows, s2) goes through that literal.
MB_RAW = {l: G.aupper_frac(Mb[l]) for l in range(3)}
MB_LIT = {l: G.rup(MB_RAW[l], 8) for l in range(3)}
Mb = {l: A(MB_LIT[l]) for l in range(3)}
EXa = {k: dict(C0=A(v['C0']), C1=A(v['C1'])) for k, v in EX.items()}


def zwin(k):
    ex = EXa[k - 2]; f = A(YMAX) ** 5 / 28 * 2
    return [(SQR, f * ex['C0'], f * ex['C1'])]


rate = lambda c: [(arb(1), arb(0), c * c)]
scale = lambda L, s_: [(w * s_, a_, b_) for (w, a_, b_) in L]


def square(L, th):
    assert len(L) == len(th), (len(L), len(th))
    c = arb(0); s_ = arb(0)
    for (w, a_, b_), t in zip(L, th):
        c += w * w * a_ / A(t); s_ += w * w * b_ / A(t)
    return c, s_


Ywin = {k: rate(ypt[k]) for k in (0, 1, 2)}
c3 = sq(A(Dint[3])) + A(Abar[3]) * sq(A(Sds)) + A(Bb['32']) * (Mb[2] / A(SMIN).sqrt() + sq(A(Pint[2]))) + A(Bb['33']) * sq(A(Pint[3]))
b33 = A(Bb['33']) / A(SMIN).sqrt(); f3 = A(SMIN) ** arb(-2.5)
ok('level-3 chart absorption < 1e-30', (f3 * b33).upper() < 1e-30)
L3 = scale(zwin(3) + rate(c3) + scale(Ywin[2], arb(3)) + scale(Ywin[1], arb(2)), f3 / (1 - f3 * b33))
m3c, m3s = square(L3, TH3)
sig2c = Mb[2] * m3c; sig2s = Mb[2] ** 2 / 3 + Mb[2] * (1 + m3s)
c4 = (sq(A(Dint[4])) + A(Abar[4]) * sq(A(Sds)) + A(Bb['42']) * (Mb[2] / A(SMIN).sqrt() + sq(A(Pint[2]))) + A(Bb['43']) * sq(A(Pint[3]))
      + A(Bb['44']) * sq(A(Pint[4])) + 2 * A(B422) * sq(A(P2sq)))
b44 = A(Bb['44']) / A(SMIN).sqrt(); b43 = A(Bb['43']) / A(SMIN).sqrt(); f4 = A(SMIN) ** arb(-3.5)
ok('level-4 chart absorption < 1e-30', (f4 * b44).upper() < 1e-30)
# NOTE (as X4): the s2-term of L4 uses the window bound sig2c + sig2s T of s_2^2; Lean shape uses the CHOSEN literals there (below, fixed point check)
Y3 = zwin(3) + rate(c3) + scale(L3, b33)


def level4(sig2c_, sig2s_):
    L4 = zwin(4) + rate(c4) + scale(L3, b43) + [(2 * A(B422) * Mb[2] / A(SMIN).sqrt(), sig2c_, sig2s_)]
    L4full = scale(L4 + scale(Y3, arb(6)) + scale(Ywin[2], arb(11)) + scale(Ywin[1], arb(6)), f4 / (1 - f4 * b44))
    return square(L4full, TH4)


m4c, m4s = level4(sig2c, sig2s)
REP = dict(Mbar0=Mb[0], Mbar1=Mb[1], Mbar2=Mb[2], m3c=m3c, m3s=m3s, m4c=m4c, m4s=m4s, sig2c=sig2c, sig2s=sig2s)
REP.update(N0bar=(A(W57) * Mb[0] ** 2).sqrt(), N1bar=(A(W57) * Mb[1] ** 2).sqrt(), N2bar=(A(W57) * Mb[2] ** 2).sqrt(),
           n3c=A(W57) * m3c, n3s=A(W57) * m3s, n4c=A(W57) * m4c, n4s=A(W57) * m4s)
CERTV = dict(Mbar0=up(D['Mbar']['0']), Mbar1=up(D['Mbar']['1']), Mbar2=up(D['Mbar']['2']), m3c=up(D['m3c']), m3s=up(D['m3s']), m4c=up(D['m4c']), m4s=up(D['m4s']),
             sig2c=up(D['sig2c']), sig2s=up(D['sig2s']), N0bar=up(D['Nbar']['0']), N1bar=up(D['Nbar']['1']), N2bar=up(D['Nbar']['2']),
             n3c=up(D['n3c']), n3s=up(D['n3s']), n4c=up(D['n4c']), n4s=up(D['n4s']))
RU = {k: G.aupper_frac(v) for k, v in REP.items()}

# ------------------------------------------------------------- replay of flux2_assemble.py (X5) at the replayed N-bars
kap = [r6(up(r)) for r in X2['kappa0']]; KAP2 = r6(up(X2['KAP2'])); OMW = r6(up(X2['omega_W'])); WBAR = Fr(1, 2)
cn = {k: r6(up(v)) for k, v in X2['K0nl_coef'].items() if k != 'note'}; cK0w = r6(up(X2['K0w_coef']))
fa = {int(k): r6(up(v)) for k, v in X2['frak_a'].items()}; XC = {k: r6(up(v)) for k, v in X2['X2_pt_coef'].items()}
ok('frak_a[3] literal 4.43318 = 6-digit up of certified a3', fa[3] == LH['a3'])
ok('x3, d110 literals = 6-digit up of certified values', r6(up(X2['x3'])) == LH['x3'] and r6(up(X2['d110'])) == LH['d110'])


def pointwise(N):
    N = [A(n) for n in N]
    K0 = (sum((A(kap[l]) * N[l] ** 2 for l in range(3)), arb(0))
          + (N[1] + A(KAP2) * N[0]) * (A(cn['N2']) * N[2] + A(cn['N1']) * N[1] + A(cn['N0']) * N[0] + A(cn['w']) * A(WBAR) * A(OMW))
          + N[0] * A(WBAR) * A(OMW) * A(cK0w))
    Dpt = A(fa[2]) * N[2] + A(fa[1]) * N[1] + A(fa[0]) * N[0]
    Xpt = A(XC['N2']) * N[2] + A(XC['N1']) * N[1] + A(XC['N0']) * N[0] + A(XC['w']) * A(WBAR) * A(OMW)
    return dict(K0bar=K0, Dpt=Dpt, Xpt=Xpt)


# ------------------------------------------------------------- (b) committed literals vs replay
NODES = ['N0bar', 'N1bar', 'N2bar', 'n3c', 'n3s', 'n4c', 'n4s', 'sig2c', 'sig2s']
room = lambda lit, val: float(Fr(lit) / val - 1)
committed = {}
for k in NODES:
    committed[k] = dict(literal=G.dec(LH[k]), replay_up=G.fstr(RU[k]), certified=G.fstr(CERTV[k]), replay_over_cert_minus1=float(RU[k] / CERTV[k] - 1),
                        room_literal_over_replay=room(LH[k], RU[k]), holds=bool(LH[k] >= RU[k]))
    print('committed %-6s lit %-13s replay %.10e  cert %.10e  rep/cert-1 %+.3e  room %+.3e  %s' % (
        k, G.dec(LH[k]), float(RU[k]), float(CERTV[k]), float(RU[k] / CERTV[k] - 1), room(LH[k], RU[k]), 'ok' if LH[k] >= RU[k] else 'FAILS'), flush=True)
PWc = pointwise([LH['N0bar'], LH['N1bar'], LH['N2bar']])
for k in ('K0bar', 'Dpt', 'Xpt'):
    v = G.aupper_frac(PWc[k])
    committed[k] = dict(literal=G.dec(LH[k]), replay_up_at_committed_Nbar=G.fstr(v), room_literal_over_replay=room(LH[k], v), holds=bool(LH[k] >= v))
    print('committed %-6s lit %-13s replay(at N-bar literals) %.10e room %+.3e %s' % (k, G.dec(LH[k]), float(v), room(LH[k], v), 'ok' if LH[k] >= v else 'FAILS'), flush=True)

# ------------------------------------------------------------- (c) proposed flux2Consts_hairR
# window literals: 6 significant digits up of the Lean-shaped replay; the s2 window literals are a fixed point: n4 is recomputed with the
# CHOSEN sig2 literals (they enter L4) and must stay below its literal.
NEW = {}
for k in ('N0bar', 'N1bar', 'N2bar'):
    NEW[k] = max(LH[k], r6(RU[k]))
for k in ('m3c', 'm3s', 'sig2c', 'sig2s'):
    pass
NEW['sig2c'] = r6(RU['sig2c']); NEW['sig2s'] = r6(RU['sig2s'])
m4c_f, m4s_f = level4(A(NEW['sig2c']), A(NEW['sig2s']))
ok('fixed point: n4 with the chosen sig2 literals inside L4 is still certified-shape (sig2 literal >= replay)', NEW['sig2c'] >= RU['sig2c'] and NEW['sig2s'] >= RU['sig2s'])
RU['n4c_fp'] = G.aupper_frac(A(W57) * m4c_f); RU['n4s_fp'] = G.aupper_frac(A(W57) * m4s_f)
for k in ('n3c', 'n3s'):
    NEW[k] = r6(RU[k])
NEW['n4c'] = r6(max(RU['n4c'], RU['n4c_fp'])); NEW['n4s'] = r6(max(RU['n4s'], RU['n4s_fp']))
PWn = pointwise([NEW['N0bar'], NEW['N1bar'], NEW['N2bar']])
for k in ('K0bar', 'Dpt', 'Xpt'):
    RU[k] = G.aupper_frac(PWn[k]); NEW[k] = max(LH[k], r6(RU[k]))
NEW['x3'], NEW['d110'], NEW['a3'], NEW['W57'] = LH['x3'], LH['d110'], LH['a3'], LH['W57']
c1 = c2 = Fr(1)                                                  # 1/(2 lam) + 1/2 at lam = 1
NEW['K2pt'] = r6(NEW['Dpt'] * NEW['Xpt'] + NEW['Dpt'] ** 2 / 2 + NEW['Xpt'] ** 2 / 2)
kN3 = 2 * c1 * NEW['x3'] ** 2 + 2 * c2 * NEW['a3'] ** 2; ks2 = 2 * c1 * (NEW['d110'] * NEW['N2bar']) ** 2; kN4 = 2 * c2
CPP_f = kN3 * NEW['n3c'] + ks2 * NEW['sig2c'] + kN4 * NEW['n4c']; SPP_f = kN3 * NEW['n3s'] + ks2 * NEW['sig2s'] + kN4 * NEW['n4s']
NEW['Cpp'] = G.rup(CPP_f, 7); NEW['Spp'] = G.rup(SPP_f, 7)
NEW['Cp'] = G.rup(MU * EPSI * NEW['Cpp'], 6); NEW['Sp'] = G.rup(MU * EPSI * NEW['Spp'], 6)
SMAXv = MU * (FLUX0 + EPSI * FLUX2) - MU * NEW['K0bar'] - MU * EPSI * NEW['K2pt']
NEW['s'] = LH['slackS'] if LH['slackS'] <= SMAXv else G.rdn(SMAXv, 6)

# exact Flux2Arith, conjunct by conjunct (Flux2.lean:61-77 order)
def arith(c):
    lam1 = lam2 = Fr(1)
    k3 = 2 * (1 / (2 * lam1) + Fr(1, 2)) * c['x3'] ** 2 + 2 * (1 / (2 * lam2) + Fr(1, 2)) * c['a3'] ** 2
    ks = 2 * (1 / (2 * lam1) + Fr(1, 2)) * (c['d110'] * c['N2bar']) ** 2; k4 = 2 * (1 / (2 * lam2) + Fr(1, 2))
    rows = [('0<lam1', Fr(0), lam1, 'lt'), ('0<lam2', Fr(0), lam2, 'lt'), ('0<=Dpt', Fr(0), c['Dpt'], 'le'), ('0<=Xpt', Fr(0), c['Xpt'], 'le'),
            ('K2pt', c['Dpt'] * c['Xpt'] + lam1 / 2 * c['Dpt'] ** 2 + lam2 / 2 * c['Xpt'] ** 2, c['K2pt'], 'le'),
            ('Cpp', k3 * c['n3c'] + ks * c['sig2c'] + k4 * c['n4c'], c['Cpp'], 'le'),
            ('Spp', k3 * c['n3s'] + ks * c['sig2s'] + k4 * c['n4s'], c['Spp'], 'le'),
            ('Cp', MU * EPSI * c['Cpp'], c['Cp'], 'le'), ('Sp', MU * EPSI * c['Spp'], c['Sp'], 'le'),
            ('0<s', Fr(0), c['s'], 'lt'), ('Sp<=s', c['Sp'], c['s'], 'le'), ('0<=Cp', Fr(0), c['Cp'], 'le'),
            ('2Cp<=twoC', 2 * c['Cp'], TWOC, 'le'),
            ('s<=F0-muK0-mueK2pt', c['s'], MU * (FLUX0 + EPSI * FLUX2) - MU * c['K0bar'] - MU * EPSI * c['K2pt'], 'le')]
    res = []
    for name, l, r, rel in rows:
        holds = (l < r) if rel == 'lt' else (l <= r)
        rm = None if l == 0 else float(r / l - 1)
        res.append(dict(conjunct=name, lhs=G.fstr(l) if l else '0', rhs=G.fstr(r), room_rhs_over_lhs_minus1=rm, holds=bool(holds)))
    return res


OLD = dict(LH); OLD['Spp'] = SPP_STRUCT; OLD['s'] = LH['slackS']
arith_old = arith(OLD); arith_new = arith(NEW)
ok('Flux2Arith at the committed flux2Consts_hair: exact check holds (as flux2Arith_hair)', all(r['holds'] for r in arith_old))
for r in arith_new:
    print('  NEW Flux2Arith %-20s room %s  %s' % (r['conjunct'], ('%.4e' % r['room_rhs_over_lhs_minus1']) if r['room_rhs_over_lhs_minus1'] is not None else '-', r['holds']), flush=True)
ok('Flux2Arith at the proposed flux2Consts_hairR: every conjunct holds (exact rationals)', all(r['holds'] for r in arith_new))
# node rooms of the proposal: literal / Lean-shaped replay - 1
NODE_ROOM = {}
for k in ('N0bar', 'N1bar', 'N2bar', 'n3c', 'n3s', 'sig2c', 'sig2s', 'K0bar', 'Dpt', 'Xpt'):
    NODE_ROOM[k] = room(NEW[k], RU[k])
NODE_ROOM['n4c'] = room(NEW['n4c'], max(RU['n4c'], RU['n4c_fp'])); NODE_ROOM['n4s'] = room(NEW['n4s'], max(RU['n4s'], RU['n4s_fp']))
ok('every proposed node literal >= its Lean-shaped replay (room >= 0)', all(v >= 0 for v in NODE_ROOM.values()))
infl_used = float(CPP_f / (kN3 * CERTV['n3c'] + 2 * (LH['d110'] * LH['N2bar']) ** 2 * CERTV['sig2c'] + 2 * CERTV['n4c']) - 1)
infl_left = float(TWOC / (2 * MU * EPSI * CPP_f) - 1)
budget = float(TWOC / (2 * MU * EPSI * (kN3 * LH['n3c'] + 2 * (LH['d110'] * LH['N2bar']) ** 2 * LH['sig2c'] + 2 * LH['n4c'])) - 1)
print('uniform-inflation budget at committed literals %.4e; C\'\' formula inflation of proposal vs certified window values %.4e; room left %.4e' % (budget, infl_used, infl_left))
ok('proposal uses less than the 3.98e-5 window-inflation budget', infl_used < budget)
# PF4
F0 = MU * (FLUX0 + EPSI * FLUX2); pad = Fr(1, 10 ** 12) * F0
ok('PF4: 1e-12 mu (FLUX0 + eps_I FLUX2) = %.6e <= 1.32e-33' % float(pad), pad <= Fr('1.32e-33'))
ok('PF4: Sp <= s - 1.32e-33 (proposal)', NEW['Sp'] <= NEW['s'] - Fr('1.32e-33'))
# sensitivity: what if the Lean K0 bootstrap literals were the certificate values (no 116.3593 rounding)?
LIT_TABLE = {k: G.dec(v) for k, v in NEW.items()}
out = dict(stage='GATES flux PF1-PF4', K0_variant=K0VAR, verdict='PASS', Mbar_literals_8digit={str(l): G.dec(MB_LIT[l]) for l in range(3)},
           Mbar_raw={str(l): G.fstr(MB_RAW[l]) for l in range(3)},
           lean_shape=dict(rounding='every shell/coefficient input rounded up to 6 significant digits; theta exact from flux2_data.json; W57 = committed literal',
                           K0=dict(Eh=[G.dec(e) for e in EH_L], C0_1=G.dec(EX[1]['C0']), C1_1=G.dec(EX[1]['C1']), C0_2=G.dec(EX[2]['C0']), C1_2=G.dec(EX[2]['C1']),
                                   validity='replay valid for every K0 with Eh <= these, C0_k <= C0_k-literal, C1_k <= C1_k-literal (monotone in each)'),
                           alpha_level_shell='2.5e-4 (chart4_shell.py AL; box B-a)'),
           replay={k: G.fstr(v) for k, v in RU.items()}, certified={k: G.fstr(v) for k, v in CERTV.items()},
           committed_literals=committed, flux2Arith_committed=arith_old,
           proposal_flux2Consts_hairR=LIT_TABLE, proposal_node_rooms=NODE_ROOM, flux2Arith_proposal=arith_new,
           window_inflation=dict(budget_at_committed_literals=budget, used_by_proposal_vs_certified=infl_used, left_after_proposal=infl_left),
           checks=CHK,
           args=G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gcommon.py'),
                              F_DATA, F_COEF, F_C4, F_CERT, F_ASM, L_CONSTS, L_TABLE, L_LEAFBOX, L_STMT, L_EICONST]))
h = G.dump('flux_gate.json' if K0VAR == 'wide' else 'flux_gate_%s.json' % K0VAR, out)
print('PROPOSAL', json.dumps(LIT_TABLE))
print('flux_gate.json sha', h)
