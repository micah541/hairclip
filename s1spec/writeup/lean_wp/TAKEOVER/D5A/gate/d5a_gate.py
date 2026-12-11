#!/usr/bin/env python3
"""D5A gate (scoping, Dec 9 2026): can the five ZoneIIIData fields be met in Lean shape?

Reuses (imports, read-only) the LU_GATE port of zone3.py: step3nl_v4c_lemmaU_bhat101/tools/g_zone3.py
(setup/scan/point_bounds/piece_norms), arb at 128 bits, outward.  Inputs asserted against manifest_v39 by common.use().

Routes evaluated
  R0  chain/own: g_zone3 constants (Lemma O deviations from lemmaO_v32_consts.json), cut 331.5, mu grid 400,
      whole-piece sums (= the certified n^III that N2supR / N2supR2 were built from).
  R1  as R0 with the Lean literals presently in the repo: devC/devF (H6/Arc.lean:191,195) and C0 (H6/EndFace.lean:303,338).
  R2  as R0 with the exact kernel-checked Lemma O literals (LemmaO/NumbersCone.lean:168-176: C1 <= 2336547/125000,
      C2 <= 2471557/25000, C3 = 357351/100; NumbersFar.lean: 11164631/200000, 486386019/1000000, 134945; C0 0.00227 / 0.00093
      from H6/EndFace.lean) at t-ratio 1.6001e-7 / 6.134e-9.
  R3  CLIPPED WINDOW route (proposed Lean route for intIII): for each mu-cell the window in hand-off radius
      W(mu) c [max(253,350 mu)-eps, 700 mu+eps], eps = 1e-5 (frame drift); per piece P:
         int_{W cap P} z_k^2 <= (A_P,k + B_P,k * sqrt(len_s(W cap P)))^2       (A = L^2 part, B = sup part)
      then Minkowski with the deltaU term (exact Lean cdU), times a (1+1e-6) safety factor for the
      hand-off<->current coordinate Jacobians (|ds Jacobian - 1|, |y d_y vs Yh d_Yh| <= 4e-8 [hand]).
  R4  as R3 but the coarse Lean-friendly case split (5 windows, no grid) -- see D5A_SCOPE.md section 4.
For R1..R3 also the Z1 box (b0,b1,bz on [253,379.5]), the 700 box and the ramp norms N_k^2 vs the Lean literals.
"""
import sys, json, os, time
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/tools')
from flint import arb, fmpq, ctx
import common as CM
from common import Q, A, upf
import g_zone3 as GZ

ctx.prec = 128
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out')
os.makedirs(OUT, exist_ok=True)

def dec(s):
    from fractions import Fraction as F
    f = F(s); return arb(fmpq(f.numerator, f.denominator))

S0 = GZ.setup()
p = S0['p']
# exact Lean cdU (LemmaU.cdU, as LN/gate/ln_gate.py)
cU = dec('816/625'); bb = dec('2.354880000000001e-9'); DL = dec('3.2224577463e-6'); a1 = dec('3/20000'); ab = dec('2.140390000000001e-7')
pX = dec('5123/5000')
cdU = cU * (bb + DL * a1 + pX * ab * a1) / (pX * (dec('1/4') - ab))
P700 = (arb(700).log() * p).exp()
LN2 = arb(2).log()
NEED2 = [dec('0.0714437695114328'), dec('0.3270637312032902'), dec('3.0444130630658200')]  # N2PAD nIIIneed2 (16-17 digits, lower-rounded)
CERT_OWN = None
LIT_BOX = [dec('0.10032'), dec('0.41974'), dec('0.014291')]
LIT_N2 = [dec('8.280e-5'), dec('0.10149'), dec('1.3567'), dec('25350')]

def fam_with(base, d0, d1, d2, g3):
    f = dict(base); f.update(d0=d0, d1=d1, d2=d2, g3=g3); return f

def variant(name):
    S = dict(S0)
    if name == 'R0':
        return S
    if name == 'R1':
        S['CONE'] = fam_with(S0['CONE'], dec('0.00227'), dec('0.007481'), dec('0.03956'), dec('0.023915'))
        S['FAR'] = fam_with(S0['FAR'], dec('0.00093'), dec('0.0043727'), dec('0.038095'), dec('0.028771'))
    if name in ('R2', 'R3', 'R4'):
        tc = dec('1.6001e-7'); tf = dec('6.134e-9')
        # exact Lean literals of LemmaO/NumbersCone.lean:168-176 and NumbersFar.lean:168-176; C0 from H6/EndFace.lean:303,338
        # (env D5A_C0SHARP=1: C0 = chain values 0.00226524 / 0.000921176, i.e. what a sharper cone_C0_dev would give)
        c0c, c0f = (dec('0.00226524'), dec('0.000921176')) if os.environ.get('D5A_C0SHARP') else (dec('0.00227'), dec('0.00093'))
        S['CONE'] = fam_with(S0['CONE'], c0c, dec('2336547/125000') * tc.sqrt(), dec('2471557/25000') * tc.sqrt(), (dec('357351/100') * tc).sqrt())
        S['FAR'] = fam_with(S0['FAR'], c0f, dec('11164631/200000') * tf.sqrt(), dec('486386019/1000000') * tf.sqrt(), (134945 * tf).sqrt())
    # tilt e (only used for the chain's validity windows) recomputed with the variant deviations
    def tilt(fam):
        th = arb(S['F0MAX'].upper()).atan(); Hm = fam['X'] * (fam['s0'].atan() + fam['d1']).tan() + fam['d0']
        return (1 - th.cos()) + Hm * th.sin()
    S['eC'] = tilt(S['CONE']); S['eF'] = tilt(S['FAR'])
    return S

def piece_AB(S, a, b, fam, Fb, b1cap=None, z0cap=None, k3=True):
    """g_zone3.piece_norms split into L^2 part A_k and sup part B_k (n_k = A_k + B_k sqrt(el))."""
    L = fam['L']
    kap2 = fam['m2'] + fam['d2']; kap3 = A(Q('0.004')) + fam['g3']; pm = (fam['s0'].atan() + fam['d1']).tan()
    sp_, sf = 1 + pm * pm, 1 + Fb * Fb; ln = ((b - a) / L).sqrt(); Ub = S['U1'](b)
    assert ((b - a) / L).upper() <= 2
    Ks = kap3 + 3 * pm * kap2 ** 2 * ln
    D1 = sf ** A(Q('1.5')) * (b / L) * kap2
    if b1cap is not None and b1cap.upper() < D1.upper(): D1 = b1cap
    N2f = (b / L) ** A(Q('1.5')) * sf ** 2 * (sp_ ** A(Q('0.25')) * Ks + 3 * Fb * kap2 ** 2 * ln)
    z0 = (Fb + Ub) if (z0cap is None or z0cap.upper() > (Fb + Ub).upper()) else z0cap
    Aa = [arb(0), arb(0), N2f]; Bb = [z0, D1 + p * Ub, D1 + p * p * Ub]
    if k3:
        kap4 = arb(2).sqrt() * A(Q('0.12')) + S['R4'].sqrt()
        N3f = (b / L) ** A(Q('2.5')) * sf ** A(Q('2.5')) * sp_ ** A(Q('0.25')) * (kap4 + 10 * (pm + Fb) * kap2 * Ks + (6 + 15 * (pm * pm + Fb * Fb)) * kap2 ** 3 * ln)
        Aa.append(N3f + 3 * N2f); Bb.append(D1 + p ** 3 * Ub)
    return Aa, Bb

def pieces(S, b0, b1, bz, cut, eps=arb(0)):
    """the four n^III pieces of g_zone3 (cone 300, cone 380, far 490, far 650.25), optionally widened by eps at 253 and 700."""
    RCHI = arb(253) - eps; R2 = A(Q('379.5')); TOP = arb(700) + eps; k0 = A(Q('0.04')) / 113; out = []
    for a, b in ((RCHI, cut), (cut, R2)):
        Aa, Bb = piece_AB(S, a, b, S['CONE'], b0, b1cap=b1, z0cap=bz, k3=False); out.append((a, b, Aa, Bb))
    for a, b in ((R2, A(Q('600.5'))), (A(Q('600.5')), TOP)):
        psi = S['WIN'][-1]['F0'].atan() + k0 * (1 + A(Q('0.25'))).sqrt() * (b - A(Q('379.5'))); Fb = (psi + S['FAR']['d1']).tan()
        assert Fb.upper() < 0.5
        Aa, Bb = piece_AB(S, a, b, S['FAR'], Fb, k3=False); out.append((a, b, Aa, Bb))
    return out

def dU(k):
    return p ** k * cdU * P700 * LN2.sqrt()

def nIII_whole(PC, NMU=400):
    """R0/R1/R2: g_zone3's mu loop (whole pieces)."""
    Sx = [arb(0)] * 3; mu_lo = arb(253) / 700
    for i in range(NMU):
        m_a = mu_lo + (1 - mu_lo) * i / NMU; m_b = mu_lo + (1 - mu_lo) * (i + 1) / NMU
        lo, hi = 350 * m_a, 700 * m_b; tot = [arb(0)] * 3
        for a, b, Aa, Bb in PC:
            if b.upper() >= max(float(lo.lower()), 253.0) and a.lower() <= hi.upper():
                el = (b / a).log()
                for k in range(3): tot[k] += (Aa[k] + Bb[k] * el.sqrt()) ** 2
        for k in range(3): Sx[k] = Sx[k] if Sx[k].upper() >= tot[k].upper() else arb(upf(tot[k]))
    return [(Sx[k].sqrt() + dU(k)) ** 2 for k in range(3)], Sx

def nIII_clipped(PC, eps, NMU=4000):
    """R3: clipped windows on a fine mu grid; window container [max(253,350 m_a)-eps, 700 m_b+eps]."""
    Sx = [arb(0)] * 3; mu_lo = arb(253) / 700; worst = [None] * 3
    for i in range(NMU):
        m_a = mu_lo + (1 - mu_lo) * i / NMU; m_b = mu_lo + (1 - mu_lo) * (i + 1) / NMU
        lo = 350 * m_a; lo = lo if lo.lower() > 253 else arb(253); lo = lo - eps; hi = 700 * m_b + eps
        tot = [arb(0)] * 3
        for a, b, Aa, Bb in PC:
            x0 = a if a.lower() >= lo.upper() else lo
            x1 = b if b.upper() <= hi.lower() else hi
            if x1.upper() <= x0.lower():
                continue
            el = (arb(upf(x1)) / arb(float(x0.lower()))).log()
            el = el if el.lower() > 0 else arb(0) + arb(upf(el))
            for k in range(3): tot[k] += (Aa[k] + Bb[k] * el.sqrt()) ** 2
        for k in range(3):
            if Sx[k].upper() < tot[k].upper():
                Sx[k] = arb(upf(tot[k])); worst[k] = float(m_a)
    SAFE = 1 + dec('1e-6')
    return [(Sx[k].sqrt() + dU(k)) ** 2 * SAFE for k in range(3)], Sx, worst

def nIII_cases(PC, eps):
    """R4: Lean-friendly 5-case split, no grid.  Window W = [lo, hi] with hi <= 2 lo (len <= ln 2), lo >= 253 - eps,
    hi <= 700 + eps.  Cases by which pieces W can meet; in each case every met piece gets the full length bound
    min(el_P, ln2 + 2 eps/253) except the boundary-constrained ones (closed forms below)."""
    c = PC[0][1]  # cut
    r = []
    lenP = [(b / a).log() for a, b, _, _ in PC]
    L2 = LN2 + 2 * eps / 253
    # case 1: W meets pieces 1..4 => lo <= cut, hi >= 600.5, hi <= 2 lo  => lo in [300.25, cut]; len(W cap P1) <= ln(cut/300.25),
    #         len(W cap P4) <= ln(2 cut / 600.5); P2, P3 whole.
    lo_min = A(Q('600.5')) / 2 - eps
    l1 = (c / lo_min).log(); l4 = (2 * c + 2 * eps) / A(Q('600.5'))
    l4 = l4.log()
    r.append([l1, lenP[1], lenP[2], l4])
    # case 2: W meets 1,2,3 not 4 (hi < 600.5): P1 part <= el_1, P3 part <= ln(600.5/379.5) whole
    r.append([lenP[0], lenP[1], lenP[2], None])
    # case 3: W meets 2,3,4 not 1 (lo >= cut): P4 part <= ln((700+eps)/600.5) whole, P2 whole
    r.append([None, lenP[1], lenP[2], lenP[3]])
    # case 4/5: subsets (dominated by cases 2,3)
    best = [arb(0)] * 3
    for case in r:
        tot = [arb(0)] * 3
        for (a, b, Aa, Bb), el in zip(PC, case):
            if el is None: continue
            for k in range(3): tot[k] += (Aa[k] + Bb[k] * el.sqrt()) ** 2
        for k in range(3):
            if best[k].upper() < tot[k].upper(): best[k] = arb(upf(tot[k]))
    SAFE = 1 + dec('1e-6')
    return [(best[k].sqrt() + dU(k)) ** 2 * SAFE for k in range(3)], best

def ramp_N(S, b0, b1, bz, cut):
    RCHI = arb(253); R2 = A(Q('379.5')); N = [arb(0)] * 4
    for a, b in ((RCHI, cut), (cut, R2)):
        Aa, Bb = piece_AB(S, a, b, S['CONE'], b0, b1cap=b1, z0cap=bz)
        el = (b / a).log()
        for k in range(4): N[k] += (Aa[k] + Bb[k] * el.sqrt()) ** 2
    return N

def box700(S, cut=None):
    """g_zone3 box_III_700 analogue: chained scan beyond 379.5 (far family), b0/b1 only."""
    mf, far = GZ.members_fixedL(S)
    def mem(lo, hi):
        m = mf(lo, hi)
        return m if m else ([S['FAR']] if lo.lower() >= 379 else [])
    z, n = GZ.scan(S, 253, 700, mem, chained_from=Q('379.5'))
    return z

def str_(x, n=17):
    return x.str(n, radius=False)

def main():
    t0 = time.time()
    res = dict(args=dict(argv=sys.argv, prec=ctx.prec, inputs=CM.INPUTS), routes={})
    cut = A(Q('331.5'))
    for name in ('R0', 'R1', 'R2', 'R3', 'R4'):
        S = variant(name)
        mf, far = GZ.members_fixedL(S)
        z1, ncell = GZ.scan(S, 253, Q('379.5'), mf)
        b0, b1, bz = z1['b0'][0], z1['b1'][0], z1['bz'][0]
        R = dict(Z1=dict(b0=str_(b0), b1=str_(b1), bz=str_(bz),
                         room_vs_lit=[str_(LIT_BOX[i] / v - 1, 6) for i, v in enumerate((b0, b1, bz))],
                         ok=[bool(v.upper() <= LIT_BOX[i].lower()) for i, v in enumerate((b0, b1, bz))]))
        eps = arb(0) if name in ('R0', 'R1', 'R2') else dec('1e-5')
        PC = pieces(S, b0, b1, bz, cut, eps)
        if name in ('R0', 'R1', 'R2'):
            nI, Sx = nIII_whole(PC)
            extra = {}
        elif name == 'R3':
            nI, Sx, worst = nIII_clipped(PC, eps)
            extra = dict(worst_mu=worst)
        else:
            nI, Sx = nIII_cases(PC, eps)
            extra = {}
        R['nIII'] = [str_(x, 20) for x in nI]
        R['nIII_room_abs'] = [str_(NEED2[k] - nI[k], 6) for k in range(3)]
        R['nIII_room_rel'] = [str_(NEED2[k] / nI[k] - 1, 6) for k in range(3)]
        R['nIII_ok'] = [bool(nI[k].upper() <= NEED2[k].lower()) for k in range(3)]
        R['pieces'] = [dict(a=str_(a, 10), b=str_(b, 10), A=[str_(x, 8) for x in Aa], B=[str_(x, 8) for x in Bb]) for a, b, Aa, Bb in PC]
        R.update(extra)
        N = ramp_N(S, b0, b1, bz, cut)
        R['rampN2'] = [str_(x, 12) for x in N]
        R['rampN2_room_rel'] = [str_(LIT_N2[k] / N[k] - 1, 6) for k in range(4)]
        R['rampN2_ok'] = [bool(N[k].upper() <= LIT_N2[k].lower()) for k in range(4)]
        if name in ('R0', 'R2'):
            z7 = box700(S)
            R['box700'] = dict(b0=str_(z7['b0'][0], 10), b1=str_(z7['b1'][0], 10), at=[z7['b0'][1], z7['b1'][1]])
        res['routes'][name] = R
        print(name, 'Z1', R['Z1']['b0'], R['Z1']['b1'], R['Z1']['bz'], R['Z1']['ok'])
        print('   nIII', R['nIII'], 'room_rel', R['nIII_room_rel'], R['nIII_ok'])
        print('   N2', R['rampN2'], R['rampN2_room_rel'], R['rampN2_ok'])
        if 'box700' in R: print('   box700', R['box700'])
        if extra: print('   ', extra)
    # sensitivity of R0 n^III to the deviations (finite differences, 1e-4 relative)
    sens = {}
    for fam in ('CONE', 'FAR'):
        for key in ('d0', 'd1', 'd2', 'g3'):
            S = variant('R0'); S[fam] = dict(S[fam]); S[fam][key] = S[fam][key] * (1 + dec('1e-4'))
            mf, far = GZ.members_fixedL(S); z1, _ = GZ.scan(S, 253, Q('379.5'), mf)
            PC = pieces(S, z1['b0'][0], z1['b1'][0], z1['bz'][0], cut)
            nI, _ = nIII_whole(PC)
            sens['%s.%s' % (fam, key)] = [str_(x, 6) for x in nI]
    res['sensitivity_R0_dev_x1.0001'] = sens
    res['NEED2'] = [str_(x, 20) for x in NEED2]
    res['cdU_exact'] = str_(cdU, 12)
    res['seconds'] = round(time.time() - t0, 1)
    json.dump(res, open(os.path.join(OUT, 'd5a_gate.json'), 'w'), indent=1, default=str)
    print('done', res['seconds'], 's')

if __name__ == '__main__':
    main()
