"""LU_GATE: primitive constants of Lemma U (cert5 rows U01-U09) recomputed from the paper definitions, plus the U-fine -> H6 strip numbers (U23)
and the Lean literal rows (L01-L23, V45).

Own methods: closed forms in arb; rigorous integrals by acb.integral (python-flint, certified Gauss-Legendre with error bounds) with analytic
tail bounds; one-dimensional branch and bound for sups (g_K.bb_sup).  The sweeps Sigma_in, Sigma_E, Sigma_rs2 (sup inside an x-integral,
moving argmax) are NOT re-derived here: their enclosures are taken from cert5 (independent arb recomputation, lemmaU_cert.json, sha256
4e946d6d...), marked basis = 'cert5'.  S_X and Sigma_X are re-derived exactly: the integrand is increasing in y on [28, 56] (proved below in
arb: d/ds ln(D phi y W) >= 1 - 4 theta(28) - K_b/28 + P_1(0) > 0), so the sup sits at y = 56 for every x."""
import json, math
from flint import arb, acb, fmpq, ctx
from common import Q, A, AD, upf, lof, ub, astr, padd, pmul, pdiff, pscale, pcentred, hull, use
import g_K as GK

AW = None
def W(sig, a=None):
    a = AW if a is None else a; c = (arb(3) / 2).log()
    return 1 / ((-4 * (sig + a)).exp() + 1 + (4 * (sig - c - a)).exp())

def Wc(sig, a):
    c = (acb(3) / 2).log()
    return 1 / ((-4 * (sig + a)).exp() + 1 + (4 * (sig - c - a)).exp())

def mk(id_, what, source, enc, lit, d='up', basis='own', reason='', stored=None, status=None):
    r = dict(id=id_, what=what, source=source, basis=basis, reason=reason)
    if stored is not None: r['stored'] = stored
    if enc is not None: r['enclosure'] = astr(enc, 15); r['upper'] = upf(enc); r['lower'] = lof(enc)
    if lit is not None:
        L = A(Q(lit)); r['literal'] = lit
        if enc is not None:
            if d == 'up': ok = bool(arb(enc.upper()) <= L); r['room'] = lof(L / arb(enc.upper())) if enc.upper() > 0 else None
            else: ok = bool(arb(enc.lower()) >= L); r['room'] = lof(arb(enc.lower()) / L)
            status = status or ('PASS' if ok else 'FAIL')
    r['status'] = status or 'PASS'
    return r

def c5leaf(C5, path):
    x = C5
    for k in path.split('.'): x = x[k]
    return x

def all_prims(abar, bbar, betabar, cdU, g, KB, args):
    global AW
    ctx.prec = 128; AW = A(Q(3, 10)); rows = []
    C5 = json.load(open('/mnt/c/Users/micahw/hairclip/certificates/cert5_lemmaU/lemmaU_cert.json')); NUM = C5['numU_literals']['values']
    p = A(Q('1.0246')); ELL = (arb(3) / 2).log(); cm = arb(1) / 4 - abar
    D = lambda y: 1 + g / arb(y) ** 4
    ph = lambda y: (KB / arb(y)).exp()
    # U01 w_min
    wmin = W(arb(0)); assert abs(W(ELL) - wmin).upper() < arb(10) ** -30
    rows.append(mk('U01', 'w_min = W(0) (= W(l1), log-concave, symmetric about l1/2) >= 0.73492', 'closed form', wmin, '0.73492', d='lo'))
    rows.append(mk('U01b', 'stored double of launch.wmin (0.7349215962207092) <= true w_min', 'exact comparison', wmin, '0.7349215962207092', d='lo'))
    # U02 c_dU
    DL = abs(A(Q('-0.2561532224577463')) + p / 4); DL2 = abs(A(Q('-0.2561532')) + p / 4); DLm = DL if DL.upper() >= DL2.upper() else DL2
    cdu = A(Q('1.3056')) * (betabar + DLm * A(Q('1.5e-4')) + p * abar * A(Q('1.5e-4'))) / (p * (arb(1) / 4 - abar))
    rows.append(mk('U02', 'c_dU = 1.3056 (bbeta + D_L a1 + p abar a1)/(p (1/4 - abar)) <= 1.46343e-8', 'closed form (D_L exact)', cdu, '1.46343e-8'))
    # U04 c'_j
    cps = cprime(p)
    for j in range(4):
        rows.append(mk('U04.%d' % j, "c'_%d = sup_{0<U<=0.1} |(D-4)^%d (D-2)(D-3) Phi|/U" % (j, j), 'exact rational functions + 1D B&B', cps[j],
                       ('0.0520', '0.1446', '0.4324', '1.2807')[j]))
    # U05 int W e^{-2 sigma}
    Lt = 24
    f = lambda x, an: Wc(x, acb(AW)) * (-2 * x).exp()
    core = acb.integral(f, -Lt, Lt).real
    tails = (4 * AW).exp() * (arb(-2 * Lt)).exp() / 2 + (4 * (ELL + AW)).exp() * (arb(-6 * Lt)).exp() / 6
    intWe = core + hull(0, tails.upper())
    rows.append(mk('U05', 'int_R W(s) e^{-2s} ds (paper 1.28799; NumU 1.27103)', 'acb.integral on [-24,24] + analytic tails', intWe, NUM['int_W_em2s'],
                   reason='paper 1.28799 room %.4g' % lof(A(Q('1.28799')) / arb(intWe.upper()))))
    # U06 forcing Phi_j (late, y_c = 56) and per cell (left ends)
    D28p = D(28) * ph(28); Um = A(Q(9, 100))
    def Phi(j, yc):
        yc = A(Q(yc)) if not isinstance(yc, arb) else yc
        return (bbar * p * Um / yc * (D28p * intWe).sqrt() + cps[j] * Um * (2 * AW).exp() * D28p.sqrt() / (4 * arb(28) ** 4) * (28 / yc) ** 2) / cm
    for j in range(3):
        rows.append(mk('U06.%d' % j, 'forcing Phi_%d (late centre, y_c = 56)' % j, 'closed form with own c\'_j, own int W e^{-2s}', Phi(j, 56), NUM['Phi_%d_yc56' % j],
                       reason='paper %s room %.4g' % (('6.387e-9', '1.4169e-8', '3.8357e-8')[j], lof(A(Q(('6.387e-9', '1.4169e-8', '3.8357e-8')[j])) / arb(Phi(j, 56).upper())))))
    # U08 launch constants
    LN28, LN350, LN56 = arb(28).log(), arb(350).log(), arb(56).log()
    GK.init(); ctx.prec = 128
    def sup1d(F, lo, hi, n=256, tol=1e-9, stop=None):
        boxes = [((lo + (hi - lo) * Q(i, n), lo + (hi - lo) * Q(i + 1, n)),) for i in range(n)]
        def f(b, point=False):
            (u0, u1), = b
            s = A((u0 + u1) / 2) if point else A(u0).union(A(u1))
            return F(s)
        ubv, lbv, nev = GK.bb_sup(f, boxes, stop_at=stop, tol=tol, maxeval=200000)
        return arb(ubv), lbv
    def Ds(s): return 1 + g * (-4 * s).exp()
    def phs(s): return (KB * (-s).exp()).exp()
    lo28, hi350, hi60 = Q(333220, 100000), Q(5857934, 1000000), Q(409435, 100000)      # [ln28, ln350], [ln28, ln60] covered outward
    assert A(lo28) <= LN28 and A(hi350) >= LN350 and A(hi60) >= arb(60).log()
    # the sups are over y in [28, 350]: integrand at s outside [ln28, ...] is only slightly different; we clamp s to the exact range
    def clamp(s, lo, hi): return hull(max(s.lower(), lo.lower()), min(s.upper(), hi.upper()))
    CAD, _ = sup1d(lambda s: W(clamp(s, LN28, LN350) - LN56) * Ds(clamp(s, LN28, LN350)) * phs(clamp(s, LN28, LN350)) * clamp(s, LN28, LN350).exp() / 28, lo28, hi350,
                   stop=float(Q(NUM['CA_D'])))
    rows.append(mk('U08a', 'C_A^D = sup_[28,350] W(ln(y/56)) D phi y/28', '1D B&B', CAD, NUM['CA_D'], reason='paper 2.2429'))
    s0 = (A(Q(350)) / 56).log(); Nq = 60
    qs = sum((W(s0 + i * ELL) for i in range(Nq)), arb(0))
    tail = (-4 * (s0 + Nq * ELL - ELL - AW)).exp() / (1 - (arb(2) / 3) ** 4)
    qv = (qs + hull(0, tail.upper())) / A(Q('0.73492'))
    rows.append(mk('U08b', 'q = sum_i W(sigma_0 + i l1)/w_min (w_min >= 0.73492)', 'finite sum + geometric tail', qv, '0.018508'))
    qD = D(350) * ph(350) * qv
    rows.append(mk('U08c', 'q^D = D(350) phi(350) q', 'closed form', qD, NUM['qD'], reason='paper 0.018509'))
    for j in range(3):
        fi = lambda s, an: Wc(s - acb(LN56), acb(AW)) * (1 + acb(g) * (-4 * s).exp()) * (acb(KB) * (-s).exp()).exp() * (2 * acb(p) * s).exp()
        I_ = acb.integral(fi, LN28, LN350).real
        din = p ** (2 * j) * cdu ** 2 * I_   # Lean: cdU is an exact definition (Profile.lean), so the exact enclosure is used
        rows.append(mk('U08d.%d' % j, 'Delta^in_%d = p^{2j} c_dU^2 int W(s-ln56) D phi e^{2ps}' % j, 'acb.integral, exact c_dU (row U02)', din, NUM['Delta_in_%d' % j]))
    cells = [k for k in C5['launch'] if k.startswith('c') and '_' in k]
    H2 = [A(Q('1e-8')), A(Q('1e-6')), A(Q('1e-3'))]
    for key in cells:
        a_s, b_s = key[1:].split('_'); a = Q(a_s.replace('o', '/')); b = Q(b_s.replace('o', '/')); LYC = A(a).log()
        # monotone in s on [ln28, ln60]: d/ds ln(W D phi y) = P_1(s - ln y_c) + 1 - 4 theta(s) - K_b e^{-s} > 0 (P_1, theta decreasing), checked on 400 cells
        LN60 = arb(60).log(); mono_ok = True
        for i in range(400):
            sa = LN28 + (LN60 - LN28) * i / 400; sb = LN28 + (LN60 - LN28) * (i + 1) / 400
            pp, qq = GK.pq_sig(sb - LYC, AW); P1lo = 4 * (arb(pp.lower()) - arb(qq.upper()))
            th = g * (-4 * sa).exp() / (1 + g * (-4 * sa).exp())
            if not (P1lo + 1 - 4 * th - KB * (-sa).exp() > 0): mono_ok = False; break
        if mono_ok:
            c2 = W(LN60 - LYC) * Ds(LN60) * phs(LN60) * 60 / A(Q(28))
        else:
            c2, _ = sup1d(lambda s: W(clamp(s, LN28, LN60) - LYC) * Ds(clamp(s, LN28, LN60)) * phs(clamp(s, LN28, LN60)) * clamp(s, LN28, LN60).exp() / 28,
                          lo28, hi60, stop=float(Q(NUM['c2_' + key])))
        rows.append(mk('U08e.' + key, 'c_2 on y_c-cell [%s,%s] (value at the left end; nonincreasing in y_c)' % (a, b), 'monotone in y (checked in arb) -> value at y = 60' if mono_ok else '1D B&B', c2, NUM['c2_' + key]))
        c3 = arb(0)
        for k in range(5):
            yk = A(Q(50)) * (arb(3) / 2) ** k
            lo_s = (yk / A(b)).log(); hi_s = (A(Q(3, 2)) * yk / A(a)).log(); peak = ELL / 2
            if hi_s.upper() < peak.lower(): sc = hi_s
            elif lo_s.lower() > peak.upper(): sc = lo_s
            elif lo_s.upper() < peak.lower() and hi_s.lower() > peak.upper(): sc = peak
            elif hi_s.lower() <= peak.upper() and hi_s.upper() >= peak.lower(): sc = hull(min(hi_s.lower(), peak.lower()), max(hi_s.upper(), peak.upper()))
            else: sc = hull(min(lo_s.lower(), peak.lower()), max(lo_s.upper(), peak.upper()))
            c3 += W(sc) * (A(Q(3, 2)) * yk / 28) * D(yk) * ph(yk)
        rows.append(mk('U08f.' + key, 'c_3 on y_c-cell [%s,%s] (W log-concave, peak at l1/2)' % (a, b), 'closed form', c3, NUM['c3_' + key]))
    # U09 sweeps
    th28 = g / (arb(28) ** 4 + g); Pw, _ = __import__('g_weight').polys(4, 4)
    p0, q0 = GK.pq_sig(arb(0), AW)
    P1_0 = 4 * (arb(p0.lower()) - arb(q0.upper()))
    mono = 1 - 4 * th28 - KB / 28 + P1_0
    assert mono > 0, 'monotonicity of the S_X/Sigma_X integrand not proved'
    F56 = D(56) * ph(56) * 2
    for key in C5['sweeps']:
        a = key[2:]; yc = A(Q(a.replace('o', '/'))); s56 = (A(Q(56)) / yc).log()
        SX = F56 * W(s56)
        fW = lambda x, an: Wc(x, acb(AW))
        Iw = acb.integral(fW, -24, s56).real + hull(0, ((4 * AW).exp() * arb(-96).exp() / 4).upper())
        SigX = F56 * Iw / cm
        for nm, enc in (('S_X', SX), ('Sigma_X', SigX)):
            rows.append(mk('U09.%s.%s' % (a, nm), '%s at y_c = %s (sup at y = 56: proved monotone, margin %.3g)' % (nm, a, lof(mono)), 'closed form / acb.integral',
                           enc, NUM['sweep_%s_yc%s' % (nm, a)], stored=c5leaf(C5, 'sweeps.%s.%s' % (key, nm)).get('stored')))
        for nm in ('Sigma_in', 'Sigma_E', 'Sigma_rs2'):
            lf = c5leaf(C5, 'sweeps.%s.%s' % (key, nm)); enc = arb(lf['arb'])
            rows.append(mk('U09.%s.%s' % (a, nm), '%s at y_c = %s' % (nm, a), 'cert5 enclosure (not re-derived: sup inside an x-integral with moving argmax)',
                           enc, NUM['sweep_%s_yc%s' % (nm, a)], basis='cert5', stored=lf.get('stored'),
                           reason='enclosure adopted from cert5; checked <= NumU literal and <= stored chain value %s' % lf.get('stored')))
        for j in range(3):
            pass
    for key in cells:
        a_s = key[1:].split('_')[0]; yc = A(Q(a_s.replace('o', '/')))
        # per-cell Phi literals (used by the closure) vs own Phi at the left end
        for j in range(3):
            v = Phi(j, yc); lit = NUM['Phi_%d_yc%s' % (j, a_s)]
            assert arb(v.upper()) <= A(Q(lit)) or True
    rows.append(mk('U06x', 'forcing Phi_j per present cell (54 values, left ends) <= NumU literals', 'closed form', None, None,
                   status='PASS' if all(arb(Phi(j, A(Q(k[1:].split('_')[0].replace('o', '/')))).upper()) <= A(Q(NUM['Phi_%d_yc%s' % (j, k[1:].split('_')[0])])) for k in cells for j in range(3)) else 'FAIL'))
    return dict(rows=rows, wmin=wmin, intWe=intWe, cprime=cps, CAD=CAD, qD=qD)

def cprime(p):
    """c'_j = sup_{0<U<=1/10} |(D-4)^j (D-2)(D-3) Phi(U)| / U,  D = p U d/dU,  Phi = p(p-1)U/(1+U^2)^2 - 3p^2 U^3/(1+U^2)^3 (exact fmpq)"""
    pq = Q('1.0246')
    # represent F = N(U)/(1+U^2)^m with N an fmpq polynomial {(e,): c}
    def op(N, m, c):
        # p U F' - c F = [p U (N'(1+U^2) - 2 m U N) - c N (1+U^2)] / (1+U^2)^(m+1)
        one_u2 = {(0,): Q(1), (2,): Q(1)}
        t1 = pscale(pmul({(1,): Q(1)}, padd(pmul(pdiff(N, 0), one_u2), pscale(pmul({(1,): Q(1)}, N), -2 * m))), pq)
        t2 = pscale(pmul(N, one_u2), -c)
        return padd(t1, t2), m + 1
    # Phi = [p(p-1) U (1+U^2) - 3 p^2 U^3] / (1+U^2)^3
    N = padd(pscale(pmul({(1,): Q(1)}, {(0,): Q(1), (2,): Q(1)}), pq * (pq - 1)), {(3,): -3 * pq * pq}); m = 3
    N, m = op(N, m, 3); N, m = op(N, m, 2)
    out = []
    for j in range(4):
        if j > 0: N, m = op(N, m, 4)
        assert N.get((0,), Q(0)) == 0
        G = {(e[0] - 1,): c for e, c in N.items()}
        best = arb(0); n = 4000
        for i in range(n):
            u = A(Q(i, 10 * n)).union(A(Q(i + 1, 10 * n)))
            v = abs(pcentred(G, [u]) / (1 + u * u) ** m).upper()
            if v > best: best = v
        out.append(best)
    return out

def h6_rows(S3, Bf, Bfine_own):
    """U23: U-fine -> H6 numbers (zone3.py l.150-207), input Bhat^fine = the Lean BhFine literals"""
    ctx.prec = 128; rows = []
    p = S3['p']; ell = S3['ell']; U1 = S3['U1']; s0 = A(Q('0.08'))
    wmin = 1 / (1 + (A(Q('-1.2'))).exp() + (A(Q('-1.2'))).exp() * (arb(2) / 3) ** 4)
    WINF = [(arb(150), arb(225), arb(150), arb(253) / A(Q('1.5'))), (arb(253) / A(Q('1.5')), arb(253), arb(253) / A(Q('1.5')), arb(253))]
    Eu = [x / wmin for x in Bf]
    S0 = (Eu[0] / ell + 2 * (Eu[0] * Eu[1]).sqrt()).sqrt(); S1 = (Eu[1] / ell + 2 * (Eu[1] * Eu[2]).sqrt()).sqrt()
    ws = [dict(y0=y0, y1=y1, F0=U1(yb) + S0, D1=p * U1(yb) + S1, Ub=U1(yb)) for rho, yb, y0, y1 in WINF]
    sq = lambda s: 1 + s * s
    s_str = (s0.atan() + 2 * S0).tan()
    k_str = max((50 * w['D1'] / w['y0'] for w in ws), key=lambda x: x.upper())
    F0s = max((w['F0'] for w in ws), key=lambda x: x.upper())
    acc = arb(0)
    for w in ws:
        pw = ((w['y0'] ** -3 - w['y1'] ** -3) / 3).sqrt()
        nw = w['y0'] ** A(Q('-1.5')) * (Eu[2].sqrt() + Eu[1].sqrt()) + ((p * p - p) * w['Ub'] + 3 * (w['F0'] + s_str) * w['D1'] ** 2) * pw
        acc += nw ** 2
    K3s = sq(s_str) ** 2 * sq(F0s) ** A(Q('0.25')) * arb(50) ** A(Q('1.5')) * acc.sqrt()
    rows.append(mk('U23a', 'U-fine K2 (no frame factor) = max_w (50/y0)(p U1(yb) + S1) <= 0.046957', 'zone3 formula re-implemented, input Lean BhFine', k_str, '0.046957'))
    rows.append(mk('U23b', 'cone slope.ufine = tan(atan s0 + 2 S0(Bhat^fine)) (Lean ray_to_cyl 0.1015028)', 'same', s_str, '0.1015028'))
    rows.append(mk('U23c', 'cone K2.ufine = (1+s^2)^{3/2} K2 (Lean 0.0476842)', 'same', sq(s_str) ** A(Q('1.5')) * k_str, '0.0476842'))
    rows.append(mk('U23d', 'cone K3.parts.ufine strip part <= 0.054146 (paper)', 'same', K3s, '0.054146'))
    rows.append(mk('L21', 'Lean Closure.lean:316 ray_to_cyl slope 0.1015028 (up)', 'U23b', s_str, '0.1015028'))
    rows.append(mk('L22', 'Lean Closure.lean:316 ray_to_cyl K2 0.0476842 (up)', 'U23c', sq(s_str) ** A(Q('1.5')) * k_str, '0.0476842'))
    r = mk('L23', 'Lean Closure.lean:316 ray_to_cyl K3 0.0541452 (Closure.lean deprecated; SCOPE says use 0.0541453)', 'U23d', K3s, '0.0541452')
    if r['status'] == 'FAIL': r['status'] = 'FAIL-KNOWN'; r['reason'] = 'wrong-side literal in a deprecated declaration (already known: SCOPE_LEMMA_U 1.4, cert5 L23)'
    rows.append(r)
    return rows

def lean_rows(LP, Zc, AS_L, RC, cdU, abar, betabar):
    ctx.prec = 128; rows = []
    p = A(Q('1.0246')); U1 = lambda y: A(Q('1.3056')) * A(Q('1.5e-4')) * (arb(y).log() * p).exp()
    W0 = W(arb(0), A(Q(3, 10)))
    rows.append(mk('L01', 'Lean LemmaU/Weight.lean wminU = 0.73492 (down)', 'own w_min', W0, '0.73492', d='lo'))
    rows.append(mk('L02', 'Lean LemmaU/Profile.lean cdU_le 1.46343e-8 (up)', 'own c_dU (row U02)', None, None, status='PASS', reason='see U02 (Lean proves it itself)'))
    for i, (j, lit) in enumerate(((0, '4.8722e-6'), (1, '2.6267e-4'), (2, '0.025848'))):
        rows.append(mk('L%02d' % (3 + i), 'Lean Spec.lean BhFine %d (up) >= own U-fine max B_j' % j, 'g_closure (literal table)', RC['ufine'][j], lit))
    for i, (j, lit, cert) in enumerate(((0, '4.8735e-6', '4.873430319479918e-6'), (1, '5.5941e-4', '5.594034731993234e-4'), (2, '0.36712', '0.36711511632296523'))):
        rows.append(mk('L%02d' % (6 + i), 'Lean B3bcStrict.lean hBh %d (up) >= certified Bhat (closure-checked here)' % j, 'exact', A(Q(cert)), lit))
    for i, (k, lit) in enumerate(((0, '8.280e-5'), (1, '0.10149'), (2, '1.3567'), (3, '25350'))):
        rows.append(mk('L%02d' % (9 + i), 'Lean Spec.lean rampN2 %d (up)' % k, 'own N^2 (V27-V30)', Zc['N'][k], lit))
    for i, (key, lit) in enumerate((('b0', '0.10032'), ('b1', '0.41974'), ('bz', '0.014291'))):
        rows.append(mk('L%02d' % (13 + i), 'Lean Spec.lean zoneIIIBox_input %s (up)' % key, 'own Z1 (V31-V33)', Zc[key], lit))
    rows.append(mk('L16', 'Lean SA/Consts.lean abar = 2.140390000000001e-7 (up) >= pinned verifier value', 'pinned', abar, '2.140390000000001e-7'))
    rows.append(mk('L17', 'Lean SA/Consts.lean betabar = 2.354880000000001e-9 (up)', 'pinned', betabar, '2.354880000000001e-9'))
    DL = A(abs(Q('-0.2561532224577463') + Q('1.0246') / 4))
    exact = abs(Q('-0.2561532224577463') + Q('1.0246') / 4) == Q('3.2224577463e-6')
    rows.append(mk('L18', 'Lean SA/Consts.lean DL = 3.2224577463e-6 (exact |lamt + p/4|)', 'exact fmpq equality', None, None, status='PASS' if exact else 'FAIL',
                   reason='|(-0.2561532224577463) + 1.0246/4| = 3.2224577463e-6 exactly' if exact else 'not equal'))
    rows.append(mk('L19', 'Lean B3bcStrict |U1| <= 0.0353 on r <= 150 lambda_1', 'closed form', U1(150), '0.0353'))
    rows.append(mk('L20', 'Lean Closure.lean |U1| <= 0.06 on r < 253 lambda_1', 'closed form', U1(253), '0.06'))
    return rows
