"""LU_GATE: zone III (outer ramp) numbers of Lemma U: Z1 box (b0, b1, bz), ramp norms N_k^2, Delta^R, Delta^{R,b}, n_III, tau_III.

Port (own code) of the closed-form arithmetic of t5_zone3/zone3.py + z3lib.py (LU Step 8, Lemma N), from pinned upstream data:
  Lemma O deviations of the fixed-L cone member (L = 50, X = 3) and of the far member (L = 113, X = 2) at the needed time
  (lemmaO_v32_consts.json), Lemma R R4 at L = 50 (lemmaR_consts.json), hand-off thresholds (H3) = (2e-7, 1e-5, 1e-5), (H5) s0 = 0.08,
  m2 = 0.03 (cone) / 0.04 (far), n3 = 0.004, alpha_1 = 1.5e-4 [hyp].  The outer-ramp coefficients K^o, Kz^o, CXI, footw_out, W33 are
  passed in (recomputed by g_K / g_ghat)."""
import json, math
from flint import arb, ctx
from common import Q, A, upf, lof, use

LOC = '/home/claude/s1spec/writeup/lemmaO_v32/lemmaO_v32_consts.json'
LRC = '/home/claude/s1spec/writeup/lemmaO_v32/lemmaR_consts.json'

def D(x):          # a decimal literal / JSON double printed with repr -> arb containing the decimal (as zone3 does with arb(repr(.)))
    return A(Q(repr(x) if isinstance(x, float) else str(x)))

def setup():
    ctx.prec = 128
    use(LOC); use(LRC)
    J = json.load(open(LOC)); dc = J['cases'][0]['deviation_upper_at_needed_time']; df = J['far_v32']['case']['deviation_upper_at_needed_time']
    assert J['cases'][0]['name'] == 'S1 cone, X=3'
    S = dict(p=A(Q('1.0246')), al=A(Q('1.5e-4')), c13=A(Q('1.3056')), ell=(arb(3) / 2).log())
    S['U1'] = lambda y: S['c13'] * S['al'] * (arb(y).log() * S['p']).exp() if isinstance(y, arb) else S['c13'] * S['al'] * (A(Q(y)).log() * S['p']).exp()
    S['CONE'] = dict(d0=D(dc['C0']), d1=D(dc['C1']), d2=D(dc['C2']), g3=D(dc['sqrtC3t']), X=arb(3), m2=A(Q('0.03')), s0=A(Q('0.08')), L=arb(50))
    S['FAR'] = dict(d0=D(df['C0']), d1=D(df['C1']), d2=D(df['C2']), g3=D(df['sqrtC3t']), X=arb(2), m2=A(Q('0.04')), s0=A(Q('0.08')), L=arb(113))
    E = [A(Q('2e-7')), A(Q('1e-5')), A(Q('1e-5'))]; win = []
    for yw in ('50', '75', '112.5', '168.75', '253.125'):
        a = A(Q(yw)); b = a * 3 / 2; Eu = [b / 28 * e for e in E]
        S0 = (Eu[0] / S['ell'] + 2 * (Eu[0] * Eu[1]).sqrt()).sqrt(); S1 = (Eu[1] / S['ell'] + 2 * (Eu[1] * Eu[2]).sqrt()).sqrt()
        win.append(dict(a=a, b=b, S0=S0, S1=S1, F0=S['U1'](b) + S0, D1=S['p'] * S['U1'](b) + S1))
    S['WIN'] = win; S['RWEND'] = win[-1]['b']
    S['F0MAX'] = max((w['F0'] for w in win), key=lambda x: x.upper())
    def tilt(fam):
        th = arb(S['F0MAX'].upper()).atan(); Hm = fam['X'] * (fam['s0'].atan() + fam['d1']).tan() + fam['d0']
        return (1 - th.cos()) + Hm * th.sin()
    S['eC'] = tilt(S['CONE']); S['eF'] = tilt(S['FAR'])
    L = [c for c in json.load(open(LRC))['cases'] if c['L_m'] == 50.0][0]
    assert abs(L['t_needed'] / 1.6001e-7 - 1) < 1e-9 and L['n3'] in ('1/250', '0.004')
    S['R4'] = D(L['R4_upper'])
    return S

def amaxu(xs):
    m = max(xs, key=lambda x: x.upper()); return arb(upf(m))

def point_bounds(S, lo, hi, fam, chained=False):
    L, d0, d1, d2, m2, s0 = fam['L'], fam['d0'], fam['d1'], fam['d2'], fam['m2'], fam['s0']; p = S['p']
    rl, rh = lo - d0 * L, hi + d0 * L
    if not chained:
        ws = [w for w in S['WIN'] if w['a'].lower() <= rh.upper() and w['b'].upper() >= rl.lower()]
        assert ws and rh.upper() <= S['RWEND'].lower()
        F0 = amaxu([w['F0'] for w in ws]); S0 = amaxu([w['S0'] for w in ws]); D1 = amaxu([w['D1'] for w in ws]); psi0 = F0.atan()
    else:
        wl = S['WIN'][-1]; k0 = A(Q('0.04')) / 113; F = A(Q('0.5'))
        psi0 = wl['F0'].atan() + k0 * (1 + F * F).sqrt() * (rh - A(Q('379.5'))); F0 = psi0.tan(); S0 = None
        D1 = k0 * (1 + F0 * F0) ** A(Q('1.5')) * rh; assert F0.upper() < 0.5
    b0 = (psi0 + d1).tan(); sig = 1 + b0 * b0
    bz = sig * d1 + S0 + p * S['U1'](rh) * d0 * L / lo if S0 is not None else None
    kdev = d2 + m2 * A(Q('1.5')) * d1 * (2 * s0 + d1)
    b1 = sig ** A(Q('1.5')) * (D1 * (hi / rl if not chained else arb(1)) + (hi / L) * kdev)
    return b0, b1, bz

def members_fixedL(S, cmin=300, far_cmin=490):
    def far(lo, hi): return [S['FAR']] if lo.lower() >= (arb(far_cmin) - 113 * (1 - S['eF'])).upper() else []
    def m(lo, hi):
        half = 50 * (1 - S['eC'])
        ok = lo.lower() >= (arb(cmin) - half).upper() and hi.upper() <= (arb(380) + half).lower()
        return ([S['CONE']] if ok else []) + far(lo, hi)
    return m, far

def scan(S, lo, hi, members, step=Q(1, 4), chained_from=None):
    worst = dict(b0=None, b1=None, bz=None); r = Q(lo); n = 0
    while r < Q(hi):
        r2 = min(r + step, Q(hi)); R1, R2 = A(r), A(r2)
        ch = chained_from is not None and r2 > chained_from
        cands = [point_bounds(S, R1, R2, fam, chained=ch) for fam in members(R1, R2)]
        assert cands, ('uncovered cell', float(r))
        for i, k in enumerate(('b0', 'b1', 'bz')):
            vs = [c[i] for c in cands if c[i] is not None]
            if not vs: continue
            v = min(vs, key=lambda x: x.upper())
            if worst[k] is None or v.upper() > worst[k][0].upper(): worst[k] = (v, float(r))
        r = r2; n += 1
    return {k: (v if v is None else (arb(upf(v[0])), v[1])) for k, v in worst.items()}, n

def piece_norms(S, a, b, fam, Fb, k3=True, b1cap=None, z0cap=None):
    p = S['p']; L = fam['L']
    kap2 = fam['m2'] + fam['d2']; kap3 = A(Q('0.004')) + fam['g3']; pm = (fam['s0'].atan() + fam['d1']).tan()
    sp_, sf = 1 + pm * pm, 1 + Fb * Fb; ln = ((b - a) / L).sqrt(); el = (b / a).log(); Ub = S['U1'](b)
    assert ((b - a) / L).upper() <= 2
    Ks = kap3 + 3 * pm * kap2 ** 2 * ln
    D1 = sf ** A(Q('1.5')) * (b / L) * kap2
    if b1cap is not None and b1cap.upper() < D1.upper(): D1 = b1cap
    N2f = (b / L) ** A(Q('1.5')) * sf ** 2 * (sp_ ** A(Q('0.25')) * Ks + 3 * Fb * kap2 ** 2 * ln)
    z0 = (Fb + Ub) if (z0cap is None or z0cap.upper() > (Fb + Ub).upper()) else z0cap
    n = [z0 * el.sqrt(), (D1 + p * Ub) * el.sqrt(), N2f + (D1 + p * p * Ub) * el.sqrt()]
    if k3:
        kap4 = arb(2).sqrt() * A(Q('0.12')) + S['R4'].sqrt()
        N3f = (b / L) ** A(Q('2.5')) * sf ** A(Q('2.5')) * sp_ ** A(Q('0.25')) * (kap4 + 10 * (pm + Fb) * kap2 * Ks + (6 + 15 * (pm * pm + Fb * Fb)) * kap2 ** 3 * ln)
        n.append(N3f + 3 * N2f + (D1 + p ** 3 * Ub) * el.sqrt())
    return n

def zone3(S, Ko, KZo, CXI, FOOTW, W33, abar, cdU, chi_prime_max):
    p = S['p']; R2 = A(Q('379.5')); RCHI = arb(253)
    q = 1 / (1 - 4 * abar); cminus = arb(1) / 4 - abar
    mf, far = members_fixedL(S)
    z1, n1 = scan(S, 253, Q('379.5'), mf)
    b0, b1, bz = z1['b0'][0], z1['b1'][0], z1['bz'][0]
    half_c = 50 * (1 - S['eC'])
    def ramp_N(cut):
        N = [arb(0)] * 4
        for a, b, rc in ((RCHI, cut, arb(300)), (cut, R2, arb(380))):
            assert a.lower() >= (rc - half_c).upper() and b.upper() <= (rc + half_c).lower()
            n = piece_norms(S, a, b, S['CONE'], b0, b1cap=b1, z0cap=bz)
            for k in range(4): N[k] = N[k] + n[k] ** 2
        return N
    Z1R = b1 + p * S['U1'](R2)
    SUPL = {0: bz, 1: Z1R}
    import g_K
    Kf, GEN, _ = g_K.fold(Ko, KZo, SUPL)
    for j in (0, 1, 2):
        for (jj, key) in list(GEN): pass
    gen = {j: {} for j in (0, 1, 2)}
    for (j, key), v in GEN.items(): gen[j][key] = v
    for j in gen: assert set(gen[j]) <= {(2, 2, 2), (2, 2, 3)}, gen[j]
    DPHI = (1 + arb(600000) / RCHI ** 4) * (A(Q('0.001')) / RCHI).exp()
    pref = q * RCHI ** -4 * DPHI
    def delta(N):
        N2s, N3s = N[2].sqrt(), N[3].sqrt()
        sob = (N[2] / S['ell'] + 2 * N2s * N3s).sqrt(); C222 = N[2] * sob; C223 = N2s * sob * N3s
        Dl = []; parts = []
        for j in (0, 1, 2):
            pair = sum((Kf[j][k] * N[k] for k in Kf[j]), arb(0))
            cub = gen[j].get((2, 2, 2), arb(0)) * C222 + gen[j].get((2, 2, 3), arb(0)) * C223
            s33 = W33[j] * CXI / 3 * C222; foot = FOOTW[j] * N[2]
            Dl.append(pref * (pair + cub + s33 + foot)); parts.append(dict(pair=pref * pair, cubic=pref * cub, s33=pref * s33, foot=pref * foot))
        Db = [8 * abar * chi_prime_max / (RCHI * (1 - 4 * abar)) * DPHI * N[j] for j in range(3)]
        return Dl, Db, parts
    best = None
    for cs in ('331.5', '333', '335', '337.5', '340', '345', '348.5'):
        N = ramp_N(A(Q(cs))); Dl, Db, parts = delta(N)
        if best is None or Dl[2].upper() < best[2][2].upper(): best = (cs, N, Dl, Db, parts)
    cut, N, DR, DRb, parts = best
    # n_III (Lemma N, Z3)
    pieces3 = []
    for a, b in ((RCHI, A(Q(cut))), (A(Q(cut)), R2)):
        pieces3.append((a, b, piece_norms(S, a, b, S['CONE'], b0, k3=False, b1cap=b1, z0cap=bz)))
    k0 = A(Q('0.04')) / 113
    for a, b in ((R2, A(Q('600.5'))), (A(Q('600.5')), arb(700))):
        c = (a + b) / 2; assert c.lower() >= 490 and ((b - a) / 2).upper() <= (113 * (1 - S['eF'])).lower()
        psi = S['WIN'][-1]['F0'].atan() + k0 * (1 + A(Q('0.25'))).sqrt() * (b - A(Q('379.5'))); Fb = (psi + S['FAR']['d1']).tan(); assert Fb.upper() < 0.5
        pieces3.append((a, b, piece_norms(S, a, b, S['FAR'], Fb, k3=False)))
    Sx = [arb(0)] * 3; mu_lo = arb(253) / 700; NMU = 400
    for i in range(NMU):
        m_a = mu_lo + (1 - mu_lo) * i / NMU; m_b = mu_lo + (1 - mu_lo) * (i + 1) / NMU
        lo, hi = 350 * m_a, 700 * m_b; tot = [arb(0)] * 3
        for a, b, n in pieces3:
            if b.upper() >= max(float(lo.lower()), 253.0) and a.lower() <= hi.upper():
                for k in range(3): tot[k] = tot[k] + n[k] ** 2
        for k in range(3): Sx[k] = Sx[k] if Sx[k].upper() >= tot[k].upper() else arb(upf(tot[k]))
    nIII = [(Sx[k].sqrt() + p ** k * cdU * (arb(700).log() * p).exp() * arb(2).log().sqrt()) ** 2 for k in range(3)]
    tauIII = (arb(700) / 253).log() / cminus
    return dict(b0=b0, b1=b1, bz=bz, Z1R=Z1R, cut=cut, N=N, DR=DR, DRb=DRb, parts=parts, nIII=nIII, tauIII=tauIII, Kf=Kf, gen=gen,
                eC=S['eC'], eF=S['eF'])
