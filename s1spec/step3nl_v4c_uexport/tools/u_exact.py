"""U_GATE: Prop. U closure in EXACT RATIONALS from field literals, the way Lean will prove it (norm_num on fmpq), with explicit
rational witnesses for every square root / fractional power (r with r^2 >= x, checked exactly).

Formula: lemmaU_v44.tex Prop. U (LU:247-278), Steps 6-10, Lemma launch, conventions of assemble_U.py (C_j = Gamma_1 + |2j-1| + d_j2,
Delta_j = outer_j (= DeltaR_j D(253) phi(253) + DeltaR^b_j, a field checked separately), sweeps at the cell's left end).
Every node is recorded: (name, value, bound, room = bound/value).  No arb in the closure itself (arb only proposes witnesses)."""
import math
from flint import arb, fmpq, ctx
from common import Q, A, upf, lof

ctx.prec = 200
NODES = []


def dec_up(x, n=18):
    """n-significant-digit decimal >= the arb x (upper endpoint)"""
    v = arb(x.upper()); f = upf(v); e = math.floor(math.log10(f)) - (n - 1)
    q = Q(math.ceil(f / 10 ** e)) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    while A(q) < v: q += (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    return q


def dec_lo(x, n=18):
    v = arb(x.lower()); f = lof(v); e = math.floor(math.log10(f)) - (n - 1)
    q = Q(math.floor(f / 10 ** e)) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    while A(q) > v: q -= (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    return q


def sq_up(x):
    """rational r >= sqrt(x) with r^2 >= x checked exactly (Lean: Real.sqrt_le_sqrt + norm_num witness)"""
    assert x >= 0
    if x == 0: return fmpq(0)
    r = dec_up((A(x)).sqrt())
    assert r * r >= x
    return r


def sq_lo(x):
    assert x > 0
    r = dec_lo((A(x)).sqrt())
    assert r >= 0 and r * r <= x
    return r


def node(name, val, bound=None, d='up', note=''):
    """record a node; val, bound fmpq"""
    r = dict(name=name, value=float(val), note=note)
    if bound is not None:
        r['bound'] = float(bound)
        if d == 'up':
            ok = val <= bound; room = (bound / val) if val > 0 else None
        else:
            ok = val >= bound; room = (val / bound) if bound > 0 else None
        r['ok'] = bool(ok); r['room'] = float(room) if room is not None else None
        r['room_exact'] = None if room is None else str(dec_lo(A(room), 12)) if d == 'up' else str(dec_lo(A(room), 12))
        r['dir'] = d
    NODES.append(r); return r


def closure(F, L, cells, sw, Phi, tag, record=True):
    """F: dict of field literals (fmpq); L: Lean constants (fmpq lists); cells: list of present cells; sw: sweeps per y_c key
    (fmpq dict); Phi: per y_c key list of 3 fmpq.  Returns per-centre B (fmpq) and slacks."""
    global NODES
    if not record: saved = NODES; NODES = []
    p = Q('1.0246'); abar = L['abar']; bbar = abar; g = L['g']; KB = Q(1, 1000)
    LN2lo = Q('0.6931471803')                                   # Mathlib Real.log_two_gt_d9
    eps28 = Q(1, 28 ** 4)
    EH = L['Eh']; C0 = L['C0']; C1 = L['C1']; Bh = L['Bh']; H2 = L['H2']; H3 = L['H3']
    cminus = Q(1, 4) - abar; cplus_b = Q(1, 4) + abar + bbar / 28
    GH = F['GH']; K = F['K']; D28p = F['D28p']
    dU = F['deltaU']
    # E^k_j = (sqrt Eh + sqrt dU)^2  (witness form: Eh + dU + 2 sqrt(Eh dU))
    Ek = [EH[j] + dU[j] + 2 * sq_up(EH[j] * dU[j]) for j in range(3)]
    surp = [(1 - 4 * abar) * g - GH[k][k] * D28p for k in range(3)]
    assert surp[0] > 0 and surp[1] > 0
    C1b = F['Gam1'] + 1; C2b = F['Gam1'] + 4
    bden = cminus * KB - bbar * (C1b + KB / 28)
    babs = cminus * KB / (2 * bbar * (C2b + KB / 28))
    if record:
        node('%s|(R<2) s_0 > 0' % tag, surp[0], Q(0), d='lo'); node('%s|(R<2) s_1 > 0' % tag, surp[1], Q(0), d='lo')
        node('%s|b-absorber factor >= 71' % tag, babs, Q(71), d='lo')
        node('%s|(R2) (1-4abar) g >= G22 (1 + g/56^4) phi(28)' % tag, (1 - 4 * abar) * g, GH[2][2] * (1 + g / Q(56 ** 4)) * F['phi28'], d='lo')
        node('%s|theta(28) = g/(28^4+g) <= 3/5' % tag, g / (Q(28 ** 4) + g), Q(3, 5))
    out = {}

    def centre(name, swk, launch, Ph):
        s = sw[swk]
        J = eps28 * s['Sigma_E']
        Dk = [s['S_X'] * C0[k] + C1[k] * s['Sigma_X'] for k in range(2)]
        X = {1: J * Ek[1]}
        x2a = J * Ek[2]
        a_ = J * p ** 4 * dU[0]
        x2b = Dk[0] + a_ + 2 * sq_up(Dk[0] * a_)
        X[2] = min(x2a, x2b)
        b_ = J * p ** 6 * dU[0]
        X[3] = Dk[1] + b_ + 2 * sq_up(Dk[1] * b_)
        JF = J * Ek[2]; JG = 2 * (X[3] + F['Lmax'] ** 2 * JF / 4); P2 = 2 * F['R'] * D28p * Ek[2]
        rP2 = sq_up(P2)
        inv_sqrt_ln2 = 1 / sq_lo(LN2lo)
        q34 = sq_up(sq_up(JF ** 3 * JG))                     # JF^{3/4} JG^{1/4}
        S33 = F['c33'] * rP2 * (JF * inv_sqrt_ln2 + sq_up(Q(2)) * q34)
        T223 = F['c223'] * sq_up(P2 * (JF / LN2lo + 2 * sq_up(JF * JG))) * sq_up(X[3])
        B = []; parts = []
        for j in range(3):
            d = dict(launch=launch[j], inflow=cplus_b * s['Sigma_in'] * Ek[j],
                     rampE=sum((K[j][k] * J * Ek[k] for k in K[j] if k <= j), fmpq(0)),
                     rampX=sum((K[j][k] * X[k] for k in K[j] if k > j), fmpq(0)),
                     rs=(s['Sigma_rs2'] * Ek[2] if j == 2 else fmpq(0)),
                     foot=(F['footw'][j] * JF if j >= 1 else fmpq(0)), S33=(S33 if j == 2 else fmpq(0)), T223=(T223 if j == 2 else fmpq(0)),
                     coupling=sum((GH[j][k] * (J * Ek[k] + D28p * B[k] / surp[k]) for k in range(j)), fmpq(0)),
                     b=(bbar * B[1] / bden if j == 2 else fmpq(0)), outer=F['outer'][j])
            tot = sum(d.values(), fmpq(0))
            r = sq_up(tot); Bj = (r + Ph[j]) ** 2
            B.append(Bj); d['Phi'] = Ph[j]; d['total_inside'] = tot; parts.append(d)
        return B, parts, dict(J=J, D=Dk, X=X, Ek=Ek, JF=JF, JG=JG, P2=P2, S33=S33, T223=T223)

    late_launch = [EH[j] * F['CAD'] + F['Din'][j] + 2 * sq_up(F['CAD'] * EH[j] * F['Din'][j]) + F['qD'] * 2 * Bh[j] for j in range(3)]
    out['late'] = centre('late', '56', late_launch, Phi['56'])
    for c in cells:
        launch = [c['c2'] * H2[j] + c['c3'] * H3[j] for j in range(3)]
        out[c['name']] = centre(c['name'], c['sw'], launch, Phi[c['sw']])
    slack = {}; worst = None
    for n, v in out.items():
        for j in range(3):
            rr = Bh[j] / v[0][j]; slack[(n, j)] = rr
            if record:
                node('%s|(K2) B_%d(%s) <= Bhat_%d' % (tag, j, n, j), v[0][j], Bh[j])
                for k_, val in v[1][j].items():
                    if k_ in ('total_inside',): continue
            if worst is None or rr < worst[0]: worst = (rr, n, j)
    uf = [max((out[c['name']][0][j] for c in cells if c['ufine']), key=lambda x: x) for j in range(3)]
    if record:
        for j in range(3):
            node('%s|U-fine max B_%d over [150,168.67] <= BhFine_%d' % (tag, j, j), uf[j], L['BhFine'][j])
    res = dict(out=out, slack=slack, worst=worst, ufine=uf, babs=babs)
    if not record: NODES = saved
    return res


def K3(F, L, out, cells, tag):
    """window Sobolev (Lemma W) margins at each centre's own bound, Lean-shaped (witness sqrt), ell = ln 1.5 >= 0.405465 (field)"""
    wmin = Q('0.73492'); ell = F['ell_lo']; res = {}
    def S01(B):
        S0 = sq_up(B[0] / (wmin * ell) + 2 * sq_up(B[0] * B[1]) / wmin)
        S1 = sq_up(B[1] / (wmin * ell) + 2 * sq_up(B[1] * B[2]) / wmin)
        return S0, S1
    def U1(key): return F['U1at'][key]
    names = ['late'] + [c['name'] for c in cells if c['zoneI_II']]
    for n in names:
        B = out[n][0]; S0, S1 = S01(B); Ub = U1('84' if n == 'late' else n)
        m = dict(M0=Q('0.15') / (Ub + S0), M1=Q('0.52') / (Q('1.0246') * Ub + S1), M0z=Q('0.16') / S0)
        res[n] = m
        for k, v in m.items(): node('%s|(K3) %s margin at %s' % (tag, k, n), v, Q(1), d='lo')
    S0h, S1h = S01([2 * b for b in L['Bh']])
    node('%s|M1z: S_1(2 Bhat) <= 0.534' % tag, S1h, Q('0.534'))
    node('%s|M1z: S_1(2 Bhat) <= NumU S1_2Bhat literal 0.287351' % tag, S1h, Q('0.287351'))
    return res
