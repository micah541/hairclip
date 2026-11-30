#!/usr/bin/env python3
"""WP-20-S fidelity check (float, not a proof): the Lean right sides of E02S/Expr.lean (R0p, neg0, forcE0, R2p, neg2,
forcE2), transcribed to Python from the Lean text (cubic part parsed from Expr.lean itself), evaluated with the
literals of E02S/Const.lean and EIS/Const.lean, against the verifier's own rhs_pn(parts=True) (fin13v4c production
env of run_v4c.sh) at point intervals.  The Lean inputs (W1, W3, V1, V3, sups) are set to the verifier's derived
values, so equality is expected up to the verifier's 1-ulp widening.  Read-only on the verifier.
usage: nice -n 19 python3 -B fidelity_e02.py [N]"""
import os, sys, re, math, random
ENV = dict(PYTHONHASHSEED='0', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
           DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20')
os.environ.update(ENV); sys.dont_write_bytecode = True
VER = '/home/claude/s1spec/step3nl_v4c/verifier'
sys.path.insert(0, VER); os.chdir(VER)
import numpy as np
import constants as K, rhs_iv as RV
from ival import P as IP
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'


def lits(path):
    d = {}
    for ln in open(path, encoding='utf-8'):
        m = re.match(r'\s+(\w+) := ([0-9.eE+-]+)\s+--', ln)
        if m: d[m.group(1)] = float(m.group(2))
    return d


C = lits(H + 'E02S/Const.lean'); CE = lits(H + 'EIS/Const.lean')
KR16 = math.exp((1 + 16.25 ** 2) ** (2 / 3) / 4)
# cubic part from the Lean text
expr = open(H + 'E02S/Expr.lean', encoding='utf-8').read()
CUB = {}
for m in re.finditer(r'def cubReg(\d) \(s\d : Fin 3 → ℝ\) : ℝ :=\n((?:.*\n)+?)\n', expr):
    terms = []
    for t in re.split(r'\n\s*\+ ', m.group(2).strip()):
        f = re.findall(r'C\.(CF\d_\d+)', t)[0]
        l2 = re.findall(r'N\.(A|W1|B)\b', t)
        ss = [int(x) for x in re.findall(r's\d (\d)', t)]
        assert t.strip().startswith('1 / 2 *'), t
        terms.append((f, l2, ss))
    CUB[int(m.group(1))] = terms
assert sorted(CUB) == list(range(7)) and all(len(v) == 20 for v in CUB.values())


def lean_side(al, N, Ps, Rr):
    A, W1, B, W3, D4, V0, V1, V2, V3 = (N[k] for k in ('A', 'W1', 'B', 'W3', 'D4', 'V0', 'V1', 'V2', 'V3'))
    Q = (A + W1 + B) ** 2
    Fn = CE['FN0'] * al + CE['FN1'] * al ** 2 + CE['C3'] * al ** 3
    ABs = (CE['SF_ab_0'] + CE['SF_ab_al'] * al) * Ps['S0s'] + CE['SF_ab_1'] * Ps['sI1r'] + CE['SF_ab_2'] * Ps['sI2r'] + CE['SF_ab_3'] * Ps['supv2']
    BTs = (CE['SF_beta_0'] + CE['SF_beta_al'] * al) * Ps['S0s'] + CE['SF_beta_1'] * Ps['sI1r'] + CE['SF_beta_2'] * Ps['sI2r'] + CE['SF_beta_3'] * Ps['supv2']
    ABx = (CE['CAB0'] + CE['CAB0_dlead'] + CE['MAB'] * al) * A + CE['QAB'] * Q + ABs
    BTx = (CE['BETA0'] + CE['BETA0_dlead'] + CE['BETA1'] * al) * A + CE['QB'] * Q + BTs
    ABc = CE['PHIAB'] * Fn; AB = ABx + ABc
    L2 = dict(A=A, W1=W1, B=B)
    sFar = [Ps['S0s'], max(Ps['sI1r'], CE['S0V']), max(Ps['sI2r'], CE['S1V'] / 32)]
    cub = 0.0
    for r in range(7):
        s = Rr['rs'][r] if r < 6 else sFar
        for f, l2, ss in CUB[r]:
            t = 0.5 * C[f] * L2[l2[0]] * L2[l2[1]]
            for j in ss: t *= s[j]
            cub += t
    h8 = (C['RW'] * ((C['C3S_030'] * Ps['sI1r'] + C['C3S_120'] * Ps['S0s']) * V0 ** 2 + (C['C3S_021'] * Ps['sI1r'] + C['C3S_111'] * Ps['S0s']) * (V0 * V1)
                     + (C['C3S_012'] * Ps['sI1r'] + C['C3S_102'] * Ps['S0s']) * V1 ** 2)
          + C['IRW'] * Ps['S0s'] ** 2 * (C['C3S_201'] * V1 + C['C3S_210'] * V0) + C['C3S_300'] * C['IR'] * Ps['S0s'] ** 3)
    alin = al * (C['ALIN_sq'] * (A ** 2 + W1 ** 2) + C['ALIN_AB'] * (A * B) + C['ALIN_W1B'] * (W1 * B) + C['ALIN_BB'] * B ** 2)
    mod = C['MODA'] * al * A ** 2
    strip = (C['SB'] + C['SA']) * V0 ** 2 + 2 * C['IA'] * KR16 * (CE['PHX'] * A ** 2 + 2 * (A * W1))
    qb = C['b752'] * CE['QB'] * Q * A
    W1X = W1 + C['XW_COEF'] * Ps['S0s']
    R0add = (C['N3P'] * BTs * A
             + al * (C['M_STRIP_00'] * C['IR'] * Ps['S0s'] ** 2 + (C['M_STRIP_01'] * V0 + C['M_STRIP_02'] * V1) * C['IRW'] * Ps['S0s']
                     + C['RW'] * (C['M_STRIP_11'] * V0 ** 2 + C['M_STRIP_12'] * (V0 * V1) + C['M_STRIP_22'] * V1 ** 2))
             + Ps['Sall34'] * (C['CD1'] * A * W1X + C['CD0'] * A ** 2)
             + AB * ((1 + C['CA0'] + C['CB0']) * A ** 2 + (C['CA1'] + C['CB1']) * A * W1X)
             + al * (C['GABN'] + C['LOOPC']) * (CE['QAB'] * Q + ABs) * A
             + ABx * al ** 2 * (C['RA2'] + C['RB2']) * A
             + al * C['HOB'] * (CE['BETA1'] * al * A + CE['QB'] * Q + BTs) * A
             + al * (C['H12AB'] * ABx + C['H12B'] * BTx) * A)
    R0p = alin + mod + (cub + h8) + strip + qb + R0add
    neg0 = (C['thOmega'] - C['PI3']) * A ** 2 + (1 - 1 / C['thFM']) * B ** 2
    forc0 = C['f572'] * Fn * A
    # E2
    Dq = D4 + C['t22'] * W3 + C['t12'] * B
    s2f = max(max(Rr['rs'][r][2] for r in range(6)), max(Ps['sI2r'], CE['S1V'] / 32))
    wst = math.sqrt(6 * ((1 + 31.25 ** 2) ** 2) ** -1) * Ps['S0s']
    w2 = Rr['w2tip']
    ND = (C['ND1'] * D4 + C['ND2'] * W3 + C['ND3'] * B + C['ND4'] * A + C['ND5'] * W1 + C['ND6'] * w2 * B + C['ND7'] * w2 * W3
          + C['ND8'] * w2 ** 2 * B + C['NF1'] * D4 + C['NF2'] * W3 + C['NF3'] * B + C['NF4'] * s2f * B + C['NF5'] * s2f * W3
          + C['NF6'] * s2f ** 2 * B + C['NF7'] * A + C['NF7'] * W1)
    wprt = (1 + C['CA0'] + C['CB0']) * A + (C['CA1'] + C['CB1']) * (W1 + C['XW_COEF'] * Ps['S0s'])
    u0pr = al * (C['GABN'] + al * (C['RA2'] + C['RB2']))
    E2add = ((((C['DAB'] + CE['CAB0_dlead'] + CE['MAB'] * al) * A + CE['QAB'] * Q + ABs) * C['NF12']
              + BTx * (C['N3E2'] + 2 * al * C['NH2R']) + ABx * (u0pr + wprt) + ABc * wprt
              + C['SRW'] * (C['NF1'] * V3 + C['NF2'] * V2 + C['NF3'] * V1 + C['NF7'] * (V0 + wst) + s2f * (C['NF4'] * V1 + C['NF5'] * V2)
                            + C['NF6'] * s2f ** 2 * V1)) * Dq)
    R2p = ((C['DS0'] * V2 + C['DS1'] * V1 + C['DS2'] * V0 + C['DS3'] * wst) * Dq + C['R143'] * B ** 2 + C['R163'] * (W1 * B)
           + C['R107'] * (A * B) + ND * Dq + C['MODE2'] * A ** 2 + E2add)
    FE2 = 1 + CE['BETAF'] * (C['N3E2'] + 2 * al * C['NH2R']) + CE['PHIAB'] * (C['NF12'] + al * (C['GABN'] + al * (C['RA2'] + C['RB2'])))
    forc2 = FE2 * Fn * Dq
    neg2 = 0.5 * D4 ** 2
    return dict(R0p=R0p, neg0=neg0, forc0=forc0, R2p=R2p, neg2=neg2, forc2=forc2)


def mid(x):
    return 0.5 * (float(np.max(x.lo)) + float(np.max(x.hi)))


def run(nstate=300, seed=20):
    rnd = random.Random(seed)
    c = RV.consts(); worst = {}
    PHX, KW, PSI1W, c1, C1W = K.PHX, K.KW, K.PSI1W, K.c1, K.C1W
    gm = lambda a, b: math.sqrt(a * b)
    KR = [K.KREG["0<x<=1"], K.KREG["1<x<=2"], K.KREG["2<x<=4"], K.KREG["4<x<=8"], K.KREG["8<x<=12"], float(K.KR16_arb.mid())]
    for it in range(nstate):
        s = 10 ** rnd.uniform(-9, -4)
        al = rnd.uniform(0, 2.5e-4)
        A, B, D4, V0, V2, V4 = (s * rnd.uniform(0.05, 3) for _ in range(6))
        args = [IP(np.float64(al), np.float64(al))] + [IP(np.float64(v), np.float64(v)) for v in (A, B, D4, V0, V2, V4)]
        Hh, Ll, NEG, parts = RV.rhs_pn(*args, parts=True)
        W1 = gm(A, B + c1 * A); W3 = gm(B, D4 + c1 * B); V1 = gm(V0, V2 + C1W * V0); V3 = gm(V2, V4 + C1W * V2)
        sset = lambda Kc: (gm(A, Kc * (PHX * A + 2 * W1)), gm(W1, Kc * (PHX * W1 + 2 * B)), gm(B, Kc * (PHX * B + 2 * W3)))
        rs = [sset(k) for k in KR]
        sr = rs[5]
        sI0 = sr[0] + math.sqrt(min(K.PHI34, K.PHI34)) * V0
        sI1r = gm(V0, KW * (PSI1W * V0 + 2 * V1)); sI2r = gm(V1, KW * (PSI1W * V1 + 2 * V2))
        supv2 = gm(V2, KW * (PSI1W * V2 + 2 * V3))
        Sall34 = max([r[0] for r in rs] + [sI0])
        Ps = dict(S0s=sI0, sI1r=sI1r, sI2r=sI2r, supv2=supv2, Sall34=Sall34)
        Rr = dict(rs=rs, w2tip=max(sset(K.K2)[2], sset(K.K12)[2]))
        N = dict(A=A, W1=W1, B=B, W3=W3, D4=D4, V0=V0, V1=V1, V2=V2, V3=V3)
        Lr = lean_side(al, N, Ps, Rr)
        ver = dict(R0p=mid(parts['R0p']), neg0=mid(parts['nlin']), R2p=mid(parts['E2p']) / K.EPS,
                   forc0=mid(parts['forc']))
        for k, v in ver.items():
            rel = abs(Lr[k] - v) / max(abs(v), 1e-300)
            worst[k] = max(worst.get(k, 0), rel)
        # the E2 forcing and the E0 forcing in the L list: L - mu/mueps parts is hard to isolate; compare fe directly
        kd = dict(c.v4); kd['f572'] = c.cl['f572']; kd['t22'] = c.cl['t22']; kd['t12'] = c.cl['t12']
        for n_ in ('N3E2', 'NH2R', 'NF12', 'GABN', 'RA2', 'RB2', 'one'): kd[n_] = c.e0b[n_]
        lst = RV.L_list(args[0], kd, c.MU, c.MUEPSI, c.EPS)
        fe = mid(lst[1][0]) / K.EPS   # coefficient of D4 in the E2 forcing, divided by eps
        Fn = CE['FN0'] * al + CE['FN1'] * al ** 2 + CE['C3'] * al ** 3
        Dq = D4 + C['t22'] * W3 + C['t12'] * B
        rel = abs(Lr['forc2'] / Dq - fe) / max(fe, 1e-300) if fe > 0 else 0
        worst['forc2_coef'] = max(worst.get('forc2_coef', 0), rel)
        f0 = mid(lst[0][0])
        rel = abs(C['f572'] * Fn - f0) / max(f0, 1e-300) if f0 > 0 else 0
        worst['forc0_coef'] = max(worst.get('forc0_coef', 0), rel)
    return worst


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    w = run(n)
    for k, v in w.items(): print('%-12s worst rel diff %.3e' % (k, v))
    ok = all(v < 1e-12 for v in w.values())
    print('PASS' if ok else 'FAIL', '(%d states)' % n)
    sys.exit(0 if ok else 1)
