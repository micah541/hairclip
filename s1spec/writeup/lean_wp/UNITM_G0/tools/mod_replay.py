"""UNITM_G0 (gate G0 of DESIGN_NUMMOD.md for unit M): Lean-shaped replay of every closed-arithmetic node of the modulation
algebra, in outward-rounded rational interval arithmetic (ivq.py) and exact-rational simplex branch and bound (simplexq.py).

Rules.
 * Ingredient literals: every certified double is widened ONE ulp outward (upper quantities up, lower quantities and box
   lower ends down), as an exact rational.  Where the ingredient already is a Lean field, the Lean literal (E02S/Const.lean
   e02C, EIS/Const.lean eiC, Cells/Table.lean) is used, and variants with the sharper certified value are reported.
 * Composite nodes are recomputed from ingredients and compared with their coded literal (room = (lit - value)/lit).
   Downstream nodes use the coded literal of a proved upstream node (as Lean would after proving it).
 * Float glue of the chain (numpy eigenvector d, float taus, 1/(1-nu)) is replaced by exact rationals; d is Lean's own
   choice (the chain's float d read as an exact rational; an optimised rational d is tried where useful).
 * Nothing is written outside UNITM_G0/out.  Read only on the proof tree and on Lean.
usage:  nice -n 19 python3 -I -B tools/mod_replay.py OUT.json"""
import sys, os, json, re, math, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fractions import Fraction as Fr
from ivq import Iv, isum, imax_up, lam_max2_up, sqrt_up, sqrt_dn, rnd
from simplexq import simplex_max_q, KEYS, copositive_le, copositive_min_L, proved_room
ru = lambda x: rnd(x, True)
import pins as PINS

T0 = time.time()
def prog(m):
    print(f'[{time.time() - T0:7.1f}s] {m}', file=sys.stderr, flush=True)
V = '/home/claude/s1spec/step3nl_v4c/'
OLD = '/home/claude/s1spec/step3nl/'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
SRC = dict(
    gram8=V + 'agent_mod/gram8_g1s4.json', gram8_old=OLD + 'agent_mod/gram8_g1s4.json',
    gram7=V + 'agent_mod/bloop/gram7_g3.json', pair_f3=V + 'agent_mod/bloop/pair_f3.json', bloop=V + 'agent_mod/bloop/bloop.json',
    lem_int=V + 'agent_mod/lemma/lem_integrals.json', lem_int_old=OLD + 'agent_mod/lemma/lem_integrals.json',
    lyap_extra=V + 'agent_mod/lemma/lyap_extra.json', lyap2='/home/claude/s1spec/step3/lyap_consts2.json',
    psi3ip=V + 'psi3ip.json', psi3ip_old=OLD + 'psi3ip.json', h2res=V + 'h2res.json', h2res_old=OLD + 'h2res.json',
    run_n8=V + 'agent_mod/ibp/run_0.0005_0.02_n8.json', final=V + 'agent_mod/ibp/final_5e-4.json', mod_ibp=V + 'agent_mod/ibp/mod_ibp.json',
    e0_lemma=V + 'v4bcert/out/e0_lemma_consts.json', e0v4b=V + 'v4bcert/out/e0v4b_constants.json', e2v4b=V + 'v4bcert/out/e2v4b_constants.json',
    A2=V + 'v4bcert/out/e0_A2_budget_v4c.json', strip_drift=V + 'v4bcert/out/e0_strip_drift.json', r2=V + 'v4bcert/out/r2_strip_ibp.json',
    u3=V + 'v4cert/out/u3_strip_form.json', c4=V + 'v4cert/out/constants_v4.json',
    mod_forms_py=V + 'agent_mod/mod_forms.py', bloop_forms_py=V + 'agent_mod/bloop/bloop_forms.py', ibp_final_py=V + 'agent_mod/ibp/ibp_final.py',
    ibp_consts_py=V + 'agent_mod/ibp/ibp_consts.py', e0_lemma_py=V + 'v4bcert/e0_lemma_consts.py', A2_py=V + 'v4bcert/e0_A2_budget_v4c.py',
    e2_consts_py=V + 'v4bcert/e2_consts.py', r2_py=V + 'v4bcert/r2_strip_ibp.py', u3_py=V + 'v4cert/u3_strip_form.py',
    lean_eis=LEAN + 'EIS/Const.lean', lean_e02=LEAN + 'E02S/Const.lean', lean_table=LEAN + 'Cells/Table.lean',
    manifest_v39='/home/claude/s1spec/step4/p2/out_v39/FINAL_manifest_v39.json')
SHA = {k: hashlib.sha256(open(p, 'rb').read()).hexdigest() for k, p in SRC.items()}
# copies read by ibp_consts.py / e2_consts.py under step3nl/ must equal the step3nl_v4c copies
for a in ('gram8', 'lem_int', 'psi3ip', 'h2res'):
    assert SHA[a] == SHA[a + '_old'], a
PIN = PINS.load()
pin_status = {}
for k, p in SRC.items():
    q = os.path.normpath(p)
    if q in PIN:
        assert SHA[k] in PIN[q], ('PIN MISMATCH', k, p)
        pin_status[k] = 'pinned, sha matches manifest_v39/v38'
    else:
        pin_status[k] = 'unpinned'
J = {k: json.load(open(p)) for k, p in SRC.items() if p.endswith('.json') and k != 'manifest_v39'}


# ------------------------------------------------------------------------------------------------ literals
def U(x):
    return Fr(math.nextafter(float(x), math.inf))


def Dn(x):
    return Fr(math.nextafter(float(x), -math.inf))


def box(lo, hi):
    return Iv(Dn(lo), U(hi))


def lean_block(path, start):
    s = open(path, encoding='utf-8').read()
    b = s[s.index(start):]
    return {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^\s+(\w+) := ([-+0-9.eE]+)\s', b, re.M)}


EIC = lean_block(SRC['lean_eis'], 'def eiC')
E02 = lean_block(SRC['lean_e02'], 'def e02C')
tab = open(SRC['lean_table'], encoding='utf-8').read()
TAB = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^def (\w+) : ℚ := ([-+0-9.eE]+)\s*$', tab, re.M)}

OUT = dict(nodes={}, notes=[], variants={})


def node(name, val, lit, group, detail=None, variant='lean_now'):
    """val: rational upper bound of the recomputed composite; lit: the coded literal."""
    val = Fr(val); lit = Fr(lit)
    room = (lit - val) / lit
    rec = dict(value=float(rnd(val, True)), value_exact_hi=str(val) if len(str(val)) < 120 else None, literal=float(lit), literal_exact=str(lit),
               ok=bool(val <= lit), room_rel=float(room), group=group)
    if detail:
        rec['detail'] = detail
    OUT['nodes'].setdefault(name, {})[variant] = rec
    return val <= lit


fl = lambda x: float(Fr(x))
# ------------------------------------------------------------------------------------------------ ingredients (G-a ... G-h)
G8 = J['gram8']['G']; assert J['gram8']['names'] == ['Lf1', 'Lf2', 'gA', 'gB', 'Df1', 'Df2', 'f1', 'f2']
GR = [[box(*G8[i][j]) for j in range(8)] for i in range(8)]
G7j = J['gram7']['G']; assert J['gram7']['names'] == ['Lf1', 'Lf2', 'gA', 'gB', 'g0', 'f1', 'f2']
G7 = [[box(*G7j[i][j]) for j in range(7)] for i in range(7)]
LI, LX, LY, P3, H2, PF = J['lem_int'], J['lyap_extra'], J['lyap2'], J['psi3ip'], J['h2res'], J['pair_f3']
SP = LI['SP']
AL = Fr('5e-4'); WMAX = Fr('1e-3'); AMAX = Fr('1e-3'); SREF = Fr('0.02'); ETA = Fr('0.02'); AM = Fr('2.5e-4')
assert J['run_n8']['alpha1'] == 0.0005 and J['run_n8']['eta'] == 0.02 and J['final']['NC'] == J['run_n8']['nboxes']
assert J['final']['m_new_Gram']['beta'] == J['run_n8']['m_i']['beta']            # final_5e-4.json was built from run_..._n8.json
assert J['final']['strip'] == J['mod_ibp']['alpha_max_5e-4']['strip'] and J['final']['final'] == J['mod_ibp']['alpha_max_5e-4']['final']

nf3 = U(LX['nf3_hi'])
g13 = U(LY['psif3'][0]) + U(SP['1_F']); g23 = U(LY['psif3'][1]) + U(SP['2_F'])
g31 = Iv(Dn(P3['psi3_f1'][0]) - U(SP['y_1']), U(P3['psi3_f1'][1]) + U(SP['y_1']))
g32 = Iv(Dn(P3['psi3_f2'][0]) - U(SP['y_2']), U(P3['psi3_f2'][1]) + U(SP['y_2']))
g33_lem = Iv(Dn(P3['psi3_f3'][0]) - U(SP['y_F']), U(P3['psi3_f3'][1]) + U(SP['y_F']))
g33_bl = box(*PF['g0'])
g33_int = g33_lem.inter(g33_bl)
eps1_sharp = U(LY['eps1'])
h2n_sharp = sqrt_up(U(H2['h2_norm2_half'][1]))
n3true_sharp = sqrt_up(U(G7j[4][4][1]))
X_sharp = U(J['e0_lemma']['Pi3']['X_direct_cert'])
OUT['ingredients'] = dict(nf3=fl(nf3), g13=fl(g13), g23=fl(g23), g31=[fl(g31.lo), fl(g31.hi)], g32=[fl(g32.lo), fl(g32.hi)],
                          g33_lemma=[fl(g33_lem.lo), fl(g33_lem.hi)], g33_bloop=[fl(g33_bl.lo), fl(g33_bl.hi)], g33_intersected=[fl(g33_int.lo), fl(g33_int.hi)],
                          eps1_sharp=fl(eps1_sharp), eps1_lean=fl(E02['EPS1']), h2n_sharp=fl(h2n_sharp), NH2R_lean=fl(E02['NH2R']),
                          n3true_sharp=fl(n3true_sharp), N3E2_lean=fl(E02['N3E2']), X_sharp=fl(X_sharp), XU3_lean=fl(E02['XU3']))


# ------------------------------------------------------------------------------------------------ M1a: H from G-a (block inverse)
def Hmat(g33, M=None):
    M = M or [[GR[6][6], GR[6][7]], [GR[7][6], GR[7][7]]]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]; assert det.lo > 0
    Mi = [[M[1][1] / det, -M[0][1] / det], [-M[1][0] / det, M[0][0] / det]]
    cvec = [Iv(-g13, g13), Iv(-g23, g23)]; rvec = [g31, g32]
    Mc = [isum(Mi[a][b] * cvec[b] for b in range(2)) for a in range(2)]
    rM = [isum(rvec[b] * Mi[b][a] for b in range(2)) for a in range(2)]
    s = g33 - isum(rvec[a] * Mc[a] for a in range(2)); assert s.lo > 0
    Ginv = [[Mi[a][b] + Mc[a] * rM[b] / s for b in range(2)] + [-Mc[a] / s] for a in range(2)] + [[-rM[0] / s, -rM[1] / s, 1 / s]]
    H = [[Ginv[j][i] for j in range(3)] for i in range(3)]
    dHM = [[Mc[j] * rM[i] / s for j in range(2)] for i in range(2)]          # H_ij - Minv_ji, exact algebraic cancellation
    return dict(H=H, Mi=Mi, M=M, s=s, Mc=Mc, rM=rM, dHM=dHM, cvec=cvec)


HL = Hmat(g33_lem); HI = Hmat(g33_int)
prog('H done')
H = HL['H']; Mi8 = HL['Mi']; M8 = HL['M']
OUT['H'] = {tag: dict(H=[[[fl(x.lo), fl(x.hi)] for x in r] for r in d['H']], s_lo=fl(d['s'].lo)) for tag, d in (('lemmaG33', HL), ('intersectedG33', HI))}
# Gp: projected Gram of (L*f1, L*f2); G-b literal = Loewner majorant mid + diag(row sums of radii), 20 significant digits, compensated
Gp = [[GR[a][b] - isum(GR[a][6 + i] * Mi8[i][j] * GR[6 + j][b] for i in range(2) for j in range(2)) for b in range(2)] for a in range(2)]
Gp01 = Gp[0][1].inter(Gp[1][0])


def dec_round(x, digits, up):
    x = Fr(x)
    if x == 0:
        return Fr(0)
    e = math.floor(math.log10(abs(float(x)))) - digits + 1
    sc = Fr(10) ** e
    q = x / sc
    n = math.floor(q) if not up else math.ceil(q)
    return n * sc


mid = lambda I: (I.lo + I.hi) / 2
rad = lambda I: (I.hi - I.lo) / 2
o_exact = mid(Gp01); o_lit = dec_round(o_exact, 20, False)
Ghat = [[dec_round(mid(Gp[0][0]) + rad(Gp[0][0]) + rad(Gp01) + abs(o_lit - o_exact), 20, True), o_lit],
        [o_lit, dec_round(mid(Gp[1][1]) + rad(Gp[1][1]) + rad(Gp01) + abs(o_lit - o_exact), 20, True)]]
# certify Loewner dominance on the box: Ghat - G is diagonally dominant for every G in [Gp]
for i in range(2):
    assert Ghat[i][i] - Gp[i][i].hi >= abs(Ghat[0][1] - Gp01.lo) and Ghat[i][i] - Gp[i][i].hi >= abs(Ghat[0][1] - Gp01.hi)
OUT['G_b_Ghat_pi'] = dict(literal=[[str(x) for x in r] for r in Ghat], box=[[fl(Gp[0][0].lo), fl(Gp[0][0].hi)], [fl(Gp01.lo), fl(Gp01.hi)], [fl(Gp[1][1].lo), fl(Gp[1][1].hi)]],
                          note='new export field (G-b): mid + diag(row sums of radii) of the arb projected Gram of gram8_g1s4.json, 20 digits, rounding compensated on the diagonal; dominance asserted')
GhI = [[Iv(x) for x in r] for r in Ghat]


def qform_hat(h, G=GhI):
    """upper bound of sqrt(h^T G h), h interval 2-vector, G symmetric literal or interval matrix"""
    v = G[0][0] * h[0].sq() + 2 * G[0][1] * (h[0] * h[1]) + G[1][1] * h[1].sq()
    return sqrt_up(max(v.hi, Fr(0)))


def qform_box(h):
    v = Gp[0][0] * h[0].sq() + 2 * Gp01 * (h[0] * h[1]) + Gp[1][1] * h[1].sq()
    return sqrt_up(max(v.hi, Fr(0)))


GpB = [[Gp[0][0], Gp01], [Gp01, Gp[1][1]]]          # box route: the true projected Gram lies in this box (field: exists G in box, form bound)


def leads(Hm, eps1, gform='maj'):
    G = GhI if gform == 'maj' else GpB
    lead = [qform_hat([Hm[i][0], Hm[i][1]], G) + Hm[i][2].mag() * eps1 for i in range(3)]
    C2 = [[Hm[0][0], Hm[0][1]], [Hm[1][0], Hm[1][1]]]
    S2 = [[isum(C2[a][k] * G[k][l] * C2[b][l] for k in range(2) for l in range(2)) for b in range(2)] for a in range(2)]
    lv = sqrt_up(lam_max2_up(S2[0][0], S2[0][1].inter(S2[1][0]), S2[1][1])) + sqrt_up((Hm[0][2].sq() + Hm[1][2].sq()).hi) * eps1
    return lead, lv


def forcing(Hm):
    c13 = Iv(-g13, g13); c23 = Iv(-g23, g23); M = M8
    Gf = [[M[0][0], M[0][1], c13], [M[1][0], M[1][1], c23], [c13, c23, Iv(nf3).sq()]]
    cF = []
    for i in range(3):
        h = Hm[i]
        v = isum((h[a].sq() if a == b else h[a] * h[b]) * Gf[a][b] for a in range(3) for b in range(3))
        cF.append(sqrt_up(max(v.hi, Fr(0))))
    S3 = [[isum(Hm[a][k] * Gf[k][l] * Hm[b][l] for k in range(3) for l in range(3)) for b in range(2)] for a in range(2)]
    cFv = sqrt_up(lam_max2_up(S3[0][0], S3[0][1].inter(S3[1][0]), S3[1][1]))
    return cF, cFv


# ------------------------------------------------------------------------------------------------ M1b/M2: E matrix and Neumann
def Emats(h2n):
    nfc = {1: sqrt_up(M8[0][0].hi), 2: sqrt_up(M8[1][1].hi), 3: nf3}
    Ea = [[U(LI['e1_%d' % j]) for j in (1, 2, 3)], [U(LI['e2_%d' % j]) for j in (1, 2, 3)], [2 * h2n * nfc[j] for j in (1, 2, 3)]]
    Ew1 = [[U(LI['Pq1_%d' % j]) for j in (1, 2, 3)], [U(LI['Pc1_%d' % j]) for j in (1, 2, 3)], [Fr(0)] * 3]
    Ew2 = [[U(LI['Pq0_%d' % j]) for j in (1, 2, 3)], [U(LI['Pc0_%d' % j]) for j in (1, 2, 3)], [Fr(0)] * 3]
    Es1 = [[U(LI['ISq_%d' % j]) for j in (1, 2, 3)], [U(LI['ISc_%d' % j]) for j in (1, 2, 3)], [Fr(0)] * 3]
    Es0 = [[U(LI['ISqk_%d' % j]) for j in (1, 2, 3)], [U(LI['ISck_%d' % j]) for j in (1, 2, 3)], [Fr(0)] * 3]
    return dict(Ea=Ea, Ew1=Ew1, Ew2=Ew2, Es1=Es1, Es0=Es0, nfc=nfc)


def Nmats(Hm, E):
    def Nm(Em):
        return [[ru(sum(Hm[i][j].mag() * Fr(Em[k][j]) for j in range(3))) for k in range(3)] for i in range(3)]
    return [Nm(E[k]) for k in ('Ea', 'Ew1', 'Ew2', 'Es1', 'Es0')]


R = J['run_n8']; comps = ['a', 'b', 'beta']; CN = list(KEYS)
m_i = [U(R['m_i'][c]) for c in comps]; off_ab = U(R['offdiag_ab'])


def Jforms(reg='core'):
    out = []
    for c in comps:
        g = R[reg][c]
        Q = {k: U(g['gam'][k]) for k in CN}
        M3, M2, M1 = U(g['M3']), U(g['M2']), U(g['M1'])
        C = {'00': M3 / 3, '01': 2 * M3 / 3, '11': M3 / 3, '02': M2, '12': M2, '22': 2 * M1}
        out.append({k: ru(Q[k] + ETA * C[k]) for k in CN})
    return out


Jf = Jforms()
prog('Jforms')
# q_joint literals (intermediate Lean literals = the chain's values one ulp up), certified here by B&B
fcore = J['final']['final']['core']
qj = []
for i, c in enumerate(comps):
    lit = U(fcore[c]['q_ibp_joint'])
    Lp, Lf = copositive_min_L(Jf[i], 0, lit * 2)
    node(f'q_joint[{c}]', Lp, lit, 'EIC-intermediate', dict(route='exact 3x3 copositivity of q(sum N)^2 - J(N) (Hadeler), bisection', min_failing=fl(Lf), at_literal=copositive_le(Jf[i], lit)))
    qj.append(lit)


def neumann_and_eic(Hm, lead, lead_vec, cF, cF_vec, d, h2n, tag):
    E = Emats(h2n); N0, N1, N2, N3, N4 = Nmats(Hm, E)
    # all quantities below are nonnegative upper bounds: each is rounded UP to the 2^-PB dyadic grid (ru), as Lean would round its literals
    Nref = [[ru(N0[i][k] * AL + N1[i][k] * WMAX + N2[i][k] * AL * AMAX + N3[i][k] * SREF + N4[i][k] * AL * SREF) for k in range(3)] for i in range(3)]
    nu = ru(max(sum(Nref[i][k] * d[k] for k in range(3)) / d[i] for i in range(3))); assert nu < 1
    fac = ru(1 / (1 - nu))
    n0, n1, n2, n3, n4 = ([ru(sum(Nm[i][k] * d[k] for k in range(3))) for i in range(3)] for Nm in (N0, N1, N2, N3, N4))
    tauA0 = ru(max(lead[k] / d[k] for k in range(3))); tauA1 = ru(max(m_i[k] / d[k] for k in range(3)))
    tauQ = ru(max(qj[k] / d[k] for k in range(3))); tauP = ru(max(cF[k] / d[k] for k in range(3)))
    res = {}; formsT = []
    for i, c in enumerate(comps):
        dm = ru(n0[i] * tauA0 * fac + n0[i] * tauA1 * AL * fac)
        tA = ru(tauA0 + tauA1 * AL)
        fb_AW1 = ru(n1[i] * tA * fac); fb_AA = ru(n2[i] * AL * tA * fac)
        sQ = ru((n0[i] * AL + n1[i] * WMAX + n2[i] * AL * AMAX) * fac * tauQ)
        Jfb = dict(Jf[i]); Jfb['01'] += fb_AW1; Jfb['00'] += fb_AA
        for key, mult in (('00', 1), ('01', 2), ('11', 1), ('02', 2), ('12', 2), ('22', 1)):
            Jfb[key] += mult * sQ
        Jfb = {k: ru(v) for k, v in Jfb.items()}
        formsT.append(Jfb)
        dlead = ru((n3[i] + AL * n4[i]) * SREF * tauA0 * fac)
        gam = ru((AL * n0[i] + WMAX * n1[i] + AL * AMAX * n2[i] + n3[i] * SREF + AL * n4[i] * SREF) * fac)
        res[c] = dict(lead=lead[i], dlead=dlead, m_total=ru(m_i[i] + dm), dm=dm, cPhi_total=ru(cF[i] + gam * tauP), gam=gam)
    mab = sqrt_up(lam_max2_up(Iv(m_i[0] ** 2), Iv(off_ab), Iv(m_i[1] ** 2)))
    res['ab'] = dict(lead=lead_vec, dlead=sqrt_up(res['a']['dlead'] ** 2 + res['b']['dlead'] ** 2),
                     m_total=mab + sqrt_up(res['a']['dm'] ** 2 + res['b']['dm'] ** 2), cPhi_total=sqrt_up(res['a']['cPhi_total'] ** 2 + res['b']['cPhi_total'] ** 2))
    return dict(res=res, formsT=formsT, nu=nu, fac=fac, n=[n0, n1, n2, n3, n4], taus=dict(tauA0=tauA0, tauA1=tauA1, tauQ=tauQ, tauP=tauP), E=E)


d_chain = [Fr(x) for x in J['final']['neumann']['d']]
prog('q_joint done')


def eic_nodes(Hm, eps1, h2n, d, variant, do_q=True, gform='maj'):
    lead, lv = leads(Hm, eps1, gform); prog('leads'); cF, cFv = forcing(Hm); prog('forcing')
    X = neumann_and_eic(Hm, lead, lv, cF, cFv, d, h2n, variant); r = X['res']; prog('neumann')
    allok = True
    for nm, val in (('BETA0', r['beta']['lead']), ('BETA0_dlead', r['beta']['dlead']), ('BETA1', r['beta']['m_total']), ('BETAF', r['beta']['cPhi_total']),
                    ('CAB0', r['ab']['lead']), ('CAB0_dlead', r['ab']['dlead']), ('MAB', r['ab']['m_total']), ('PHIAB', r['ab']['cPhi_total'])):
        allok &= node(nm, val, EIC[nm], 'EIC', variant=variant)
    if do_q:
        Lp, Lf = copositive_min_L(X['formsT'][2], 0, EIC['QB'] * 2)
        allok &= node('QB', Lp, EIC['QB'], 'EIC', dict(route='exact 3x3 copositivity (Hadeler), bisection; one closed inequality for Lean', min_failing=fl(Lf),
                                                         at_literal=copositive_le(X['formsT'][2], EIC['QB'])), variant=variant)
        fs = [X['formsT'][0], X['formsT'][1]]
        rho, nc, lw = proved_room(fs, EIC['QAB'])
        allok &= node('QAB', EIC['QAB'] * (1 - rho) if rho is not None else EIC['QAB'] * 2, EIC['QAB'], 'EIC',
                      dict(route='cell B&B of Ja^2 + Jb^2 <= QAB^2 (sum N)^4 (upper-corner bounds), proved at QAB(1 - rho)', rho_proved=fl(rho) if rho is not None else None,
                           cells=nc, lower_witness=fl(lw), room_upper_from_witness=fl((EIC['QAB'] - lw) / EIC['QAB']),
                           note='room_rel is a certified lower bound (rho from a fixed list)'), variant=variant)
        prog('simplex ' + variant)
    OUT['variants'][variant] = dict(nu=fl(X['nu']), d=[str(x) for x in d], taus={k: fl(v) for k, v in X['taus'].items()},
                                    lead=[fl(x) for x in lead], lead_vec=fl(lv), cF=[fl(x) for x in cF], cF_vec=fl(cFv),
                                    gam=[fl(X['res'][c]['gam']) for c in comps], all_ok=bool(allok))
    return X, lead, lv, cF


# EIC variants: H (lemma G33 / intersected G33), eps1 (Lean 6.6452e-5 / sharp), h2n (NH2R / sharp), G-b form (majorant / box); chain d
VAR = {'lean_now': (HL, E02['EPS1'], E02['NH2R'], 'maj'), 'sharp+maj': (HL, eps1_sharp, h2n_sharp, 'maj'), 'sharp+box': (HL, eps1_sharp, h2n_sharp, 'box'),
       'lean+intG33+maj': (HI, E02['EPS1'], E02['NH2R'], 'maj'), 'sharp+intG33+box': (HI, eps1_sharp, h2n_sharp, 'box')}
XV = {}
for vn, (Hd, e1_, h2_, gf) in VAR.items():
    XV[vn] = eic_nodes(Hd['H'], e1_, h2_, d_chain, vn, gform=gf)
    prog('eic ' + vn)
X1, lead1 = XV['lean_now'][0], XV['lean_now'][1]
X2, lead2 = XV['sharp+box'][0], XV['sharp+box'][1]
# also: projected Gram as interval box instead of the G-b majorant (how much the majorant costs), variant 2 inputs
OUT['lead_box_vs_majorant'] = dict(
    beta_offdiag_majorant=fl(qform_hat([H[2][0], H[2][1]])), beta_offdiag_box=fl(qform_box([H[2][0], H[2][1]])),
    E02C_OFFD=fl(E02['OFFD']), e0_lemma_offdiag=J['e0_lemma']['beta_lead_split']['lemma']['offdiag'])

# ------------------------------------------------------------------------------------------------ E0 composites (E02C), M3/M4
lc = J['e0_lemma']
G7M = [[G7[5][5], G7[5][6]], [G7[6][5], G7[6][6]]]


def n3_123(g33lo, Mx=G7M):
    det = Mx[0][0] * Mx[1][1] - Mx[0][1] * Mx[1][0]
    Mi = [[Mx[1][1] / det, -Mx[0][1] / det], [-Mx[1][0] / det, Mx[0][0] / det]]
    b = [G7[4][5], G7[4][6]]
    P12 = isum(b[i] * Mi[i][j] * b[j] for i in range(2) for j in range(2))
    n12sq = G7[4][4] - P12
    c13 = [Iv(-g13, g13), Iv(-g23, g23)]
    bMc = isum(b[i] * Mi[i][j] * c13[j] for i in range(2) for j in range(2))
    num = Fr(g33lo) - bMc.mag(); assert num > 0
    sub = rnd(num * num / (nf3 * nf3), False)
    return sqrt_up(n12sq.hi - sub)


N3P_lem = n3_123(g33_lem.lo); N3P_int = n3_123(g33_int.lo)
prog('n3')
node('N3P', N3P_lem, E02['N3P'], 'E0-ingredient(composite of G-a)')
N3Pi_lit = U(lc['n3_proj']['n3_123_intersectedG33'])
node('N3Pi', N3P_int, N3Pi_lit, 'E0-ingredient(composite of G-a)', dict(note='candidate literal = e0_lemma_consts n3_123_intersectedG33 + 1 ulp'))
H33v = H[2][2].hi; H31m = H[2][0].mag(); H32m = H[2][1].mag()
node('H33', H33v, E02['H33'], 'E0')
offd = qform_hat([H[2][0], H[2][1]])
node('OFFD', offd, E02['OFFD'], 'E0', dict(route='G-b majorant'))
node('OFFD', qform_box([H[2][0], H[2][1]]), E02['OFFD'], 'E0', dict(route='projected-Gram interval box (needs a box field of the true projected Gram)'), variant='box_Gp')
node('OFFD', qform_hat([HI['H'][2][0], HI['H'][2][1]]), E02['OFFD'], 'E0', dict(route='G-b majorant, H from the intersected G33'), variant='intG33+maj')
node('H33', HI['H'][2][2].hi, E02['H33'], 'E0', dict(route='H from the intersected G33'), variant='intG33')
e13m = box(*PF['gA']).mag(); e23m = box(*PF['gB']).mag()           # e13 = <gA,f3>, e23 = -<gB,f3>
r1 = U(J['bloop']['alpha2_remainders']['r1']); r2 = U(J['bloop']['alpha2_remainders']['r2'])
E33a = 2 * U(PF['h2c'][1])
en = sqrt_up(e13m ** 2 + e23m ** 2); rn = sqrt_up(r1 ** 2 + r2 ** 2)
E = Emats(E02['NH2R']); Ea = E['Ea']; Esh = Emats(h2n_sharp)['Ea']


def e0_nodes(n3p, h33, h31, h32, h2n, eaa, eps1, n3t, X, off, variant, extra_need=Fr(0), lab=None):
    ok = True
    LOOPC = n3p * h33 * (en + AM * rn)
    HOB = 2 * h2n + n3p * h33 * E33a
    H12AB = n3p * (h31 * sqrt_up(eaa[0][0] ** 2 + eaa[1][0] ** 2) + h32 * sqrt_up(eaa[0][1] ** 2 + eaa[1][1] ** 2))
    H12B = n3p * (h31 * eaa[2][0] + h32 * eaa[2][1])
    for nm, v in (('LOOPC', LOOPC), ('HOB', HOB), ('H12AB', H12AB), ('H12B', H12B)):
        ok &= node(nm, v, E02[nm], 'E0', variant=variant)
    # downstream: coded literals of the proved composites
    L_, HOB_, H12AB_, H12B_ = E02['LOOPC'], E02['HOB'], E02['H12AB'], E02['H12B']
    BETAF, PHIAB, MAB, GABN, RA2, RB2 = EIC['BETAF'], EIC['PHIAB'], EIC['MAB'], E02['GABN'], E02['RA2'], E02['RB2']
    BETA0 = EIC['BETA0'] + EIC['BETA0_dlead']; dlab = EIC['CAB0_dlead']; dl_b = EIC['BETA0_dlead']
    fparts = dict(T2=1 + n3p * BETAF, ab_forcing_Q1=PHIAB * GABN * AM, h2_betaF=2 * AM * h2n * BETAF, loop_ab_forcing=AM * L_ * PHIAB,
                  E33_betaF=AM * n3p * h33 * E33a * BETAF, H12_forcing=AM * (H12AB_ * PHIAB + H12B_ * BETAF), A1rem_forcing=AM * AM * (RA2 + RB2) * PHIAB)
    FN = sum(fparts.values())
    ok &= node('FNEED', FN, E02['FNEED'], 'E0', variant=variant)
    # N(alpha) = c0 + c1 al + c2 al^2   (e0_lemma_consts section 6 parts + e0_A2_budget_v4c A-1, A-1b)
    Qfull = U(J['bloop']['Qfull_f123perp']['abs_upper']); mnb = U(R['m_i']['beta'])
    la, lb = lab                                              # (a), (b) leads: composites of the matching EIC variant (Lean bounds them from G-a/G-b)
    c0 = Qfull + n3p * mnb + 2 * h2n * BETA0 + n3p * h33 * E33a * BETA0 + E02['C_DR_CORE'] + (E02['DAB'] + dlab) * (GABN + L_)
    c1 = h33 * (r1 * la + r2 * lb) * n3p + MAB * GABN + h33 * en * MAB * n3p
    c2 = h33 * rn * MAB * n3p
    assert c1 >= 0 and c2 >= 0
    Nn = c0 + c1 * AM + c2 * AM * AM + extra_need
    ok &= node('NEEDE', Nn, E02['NEEDE'], 'E0', dict(c0=fl(c0), c1=fl(c1), c2=fl(c2), monotone='c1, c2 >= 0 (asserted): Nneed nondecreasing on al >= 0',
                                                      MODA_le_Nneed=bool(E02['MODA'] <= Nn)), variant=variant)
    PI3T = n3p * (off + dl_b) + h33 * (eps1 * n3t + X) / 2
    ok &= node('PI3T', PI3T, E02['PI3T'], 'E0', variant=variant)
    arith = E02['PI3T'] + (E02['NEEDE'] - E02['MODA']) * AM
    ok &= node('E02Arith_conj1', arith, E02['PI3'], 'E0', dict(form='PI3T_lit + (NEEDE_lit - MODA) aE <= PI3'), variant=variant)
    ok &= node('FNEED_le_f572', E02['FNEED'], E02['f572'], 'E0', variant=variant)
    OUT['variants'].setdefault(variant, {})['e0_all_ok'] = bool(ok)
    return ok


# Lean-now: N3P, H33/OFFD literals of E02C, EPS1, N3E2, XU3, NH2R as in Lean
LABm = (XV['lean_now'][1][0], XV['lean_now'][1][1]); LABb = (XV['sharp+box'][1][0], XV['sharp+box'][1][1])
e0_nodes(E02['N3P'], E02['H33'], H31m, H32m, E02['NH2R'], Ea, E02['EPS1'], E02['N3E2'], E02['XU3'], E02['OFFD'], 'lean_now', lab=LABm)
e0_nodes(E02['N3P'], E02['H33'], H31m, H32m, h2n_sharp, Esh, eps1_sharp, n3true_sharp, X_sharp, E02['OFFD'], 'sharp+box', lab=LABb)
e0_nodes(N3Pi_lit, E02['H33'], H31m, H32m, E02['NH2R'], Ea, E02['EPS1'], E02['N3E2'], E02['XU3'], E02['OFFD'], 'N3Pi', lab=LABm)
e0_nodes(N3Pi_lit, E02['H33'], H31m, H32m, h2n_sharp, Esh, eps1_sharp, n3true_sharp, X_sharp, E02['OFFD'], 'N3Pi+sharp+box', lab=LABb)

# Qfull coefficient box (G-d): bloop_forms.py certifies Qfull over c13 in H33b*e13, c23 in H33b*e23 with H33b = 1/<g0,f3> (pair box),
# bloop_forms.py:50 multiplies the H31/H32 correction by 0.  The beta-loop coefficient of the exact system is H33 = 1/s (block inverse).
bl = J['bloop']
c13_box = Iv(Dn(bl['H33*e13'][0]), U(bl['H33*e13'][1])); c23_box = Iv(Dn(bl['H33*e23'][0]), U(bl['H33*e23'][1]))
qcov = {}
for tag, Hd in (('lemmaG33', HL), ('intersectedG33', HI)):
    h33t = Hd['H'][2][2]
    c13t = h33t * box(*PF['gA']); c23t = h33t * (-box(*PF['gB']))
    ex13 = max(Fr(0), c13_box.lo - c13t.lo, c13t.hi - c13_box.hi); ex23 = max(Fr(0), c23_box.lo - c23t.lo, c23t.hi - c23_box.hi)
    qcov[tag] = dict(H33_true=[fl(h33t.lo), fl(h33t.hi)], c13_true=[fl(c13t.lo), fl(c13t.hi)], c23_true=[fl(c23t.lo), fl(c23t.hi)],
                     c13_box=[fl(c13_box.lo), fl(c13_box.hi)], c23_box=[fl(c23_box.lo), fl(c23_box.hi)], covered=bool(ex13 == 0 and ex23 == 0),
                     excess13=fl(ex13), excess23=fl(ex23), _ex=(ex13, ex23))
# |(y1,y2)| <= sqrt(lam_max(Minv^T Ghat Minv)) ||w||  (y = Minv^T l, l with Gram dominated by Ghat)
Sy = [[isum(Mi8[k][a] * GhI[k][l] * Mi8[l][b] for k in range(2) for l in range(2)) for b in range(2)] for a in range(2)]
Ylead = sqrt_up(lam_max2_up(Sy[0][0], Sy[0][1].inter(Sy[1][0]), Sy[1][1]))
for tag in qcov:
    ex13, ex23 = qcov[tag].pop('_ex')
    extra = sqrt_up(ex13 ** 2 + ex23 ** 2) * Ylead
    qcov[tag]['Ylead'] = fl(Ylead); qcov[tag]['extra_per_n3p'] = fl(extra)
    for v_, n3p_ in (('N3P', E02['N3P']), ('N3Pi', N3Pi_lit)):
        qcov[tag][f'extra_NEEDE_{v_}'] = fl(extra * n3p_)
        qcov[tag][f'extra_PI3_budget_{v_}'] = fl(extra * n3p_ * AM)
OUT['qfull_coeff_box'] = qcov
# NEEDE room needed to absorb the extra (intersected-G33 H33 range, N3Pi): node with the extra added
_ex = qcov['intersectedG33']['extra_NEEDE_N3Pi']
OUT['notes'].append('Qfull box: see qfull_coeff_box; the extra |alpha|A^2 coefficient is added to NEEDE in variants *+qbox')
for (n3p_, tagv, hh, ea_, e1_, n3t_, X_, lab_) in ((E02['N3P'], 'sharp+box+qbox', h2n_sharp, Esh, eps1_sharp, n3true_sharp, X_sharp, LABb),
        (N3Pi_lit, 'N3Pi+sharp+box+qbox', h2n_sharp, Esh, eps1_sharp, n3true_sharp, X_sharp, LABb),
        (N3Pi_lit, 'N3Pi+qbox', E02['NH2R'], Ea, E02['EPS1'], E02['N3E2'], E02['XU3'], LABm)):
    e0_nodes(n3p_, E02['H33'], H31m, H32m, hh, ea_, e1_, n3t_, X_, E02['OFFD'], tagv, extra_need=U(qcov['intersectedG33']['extra_per_n3p']) * n3p_, lab=lab_)

# DAB: |(lemma lead) - (2x2 lead)| / A; c_j from the G-b diagonal; two routes
cj_hat = [sqrt_up(Ghat[0][0]), sqrt_up(Ghat[1][1])]


def dab(Hd, cj, eps1, cancel):
    dl = []
    for i in range(2):
        t = Fr(0)
        for j in range(2):
            dif = Hd['dHM'][i][j] if cancel else (Hd['H'][i][j] - Hd['Mi'][j][i])
            t += dif.mag() * cj[j]
        dl.append(t + Hd['H'][i][2].mag() * eps1)
    return sqrt_up(dl[0] ** 2 + dl[1] ** 2)


node('DAB', dab(HL, cj_hat, E02['EPS1'], False), E02['DAB'], 'E0', dict(route='chain form H - Minv (no cancellation), Lean EPS1'), variant='lean_now')
node('DAB', dab(HL, cj_hat, eps1_sharp, False), E02['DAB'], 'E0', dict(route='chain form, sharp eps1'), variant='sharp')
node('DAB', dab(HL, cj_hat, E02['EPS1'], True), E02['DAB'], 'E0', dict(route='H_ij - Minv_ji = Mc_j rM_i / s (ring identity), Lean EPS1'), variant='cancel')

# ------------------------------------------------------------------------------------------------ M5: qbl node
c1q = EIC['c1']; epsq = Fr(1, 100000); lamq = Fr(58)
p = 1 + lamq / 2 + c1q / (2 * lamq); r_ = 1 + 1 / (2 * lamq); K58 = p * p + r_ * r_ / epsq
node('qblSup_K58', K58, TAB['qblSup'], 'M5', dict(lam=58, c1=str(c1q), eps='1/100000', route='AM-GM + Cauchy-Schwarz (qbl_route.py)'))
OUT['qbl_scan'] = {str(l): fl((TAB['qblSup'] - ((1 + Fr(l) / 2 + c1q / (2 * l)) ** 2 + (1 + Fr(1, 2 * l)) ** 2 / epsq)) / TAB['qblSup']) for l in (56, 57, 58, 59, 60)}

# ------------------------------------------------------------------------------------------------ ModBoundsR2 closure-form constants + U-3 strip forms
Mst = J['mod_ibp']['alpha_max_5e-4']['strip']; assert J['mod_ibp']['alpha_max_5e-4']['eta'] == 0.02
KAP_old = {j: [U(x) for x in LI[f'kappa_{j}']] for j in (1, 2, 3)}
KAP_r2 = {j: [U(LI[f'kappa_{j}'][0]), U(LI[f'kappa_{j}'][1]), U(J['r2']['kappa_new'][str(j)][2]), Fr(0)] for j in (1, 2, 3)}


def strip_forms(Hm, KAP, d, gam):
    cst = {}; lal = {}
    for i, c in enumerate(comps):
        s = Mst[c]; gq = {k: U(v) for k, v in s['quad_gamma_L1'].items()}
        kap = [ru(sum(Hm[i][j].mag() * KAP[j + 1][ip] for j in range(3))) for ip in range(4)]
        M1, M2, M3 = U(s['cubic_M1_L1']), U(s['cubic_M2_L1']), U(s['cubic_M3_L1'])
        cub01 = ETA * (2 * SREF * M3 / 3 + SREF * M2)
        cst[c] = [kap[0] + SREF * (gq['00'] + gq['01'] + gq['02']) + cub01, kap[1] + SREF * (gq['11'] + gq['12']) + cub01, kap[2] + SREF * gq['22'] + 2 * ETA * SREF * M1, kap[3]]
        lal[c] = U(s['linear_alpha_S0'])
    fb_c = {}; fb_l = {}
    for i, c in enumerate(comps):
        fb_c[c] = [ru(cst[c][r] + gam[i] * max(cst[k][r] / d[j] for j, k in enumerate(comps))) for r in range(4)]
        fb_l[c] = ru(lal[c] + gam[i] * max(lal[k] / d[j] for j, k in enumerate(comps)))
    ab_c = [sqrt_up(fb_c['a'][r] ** 2 + fb_c['b'][r] ** 2) for r in range(4)]; ab_l = sqrt_up(fb_l['a'] ** 2 + fb_l['b'] ** 2)
    return fb_c, fb_l, ab_c, ab_l


for X, Hm, variant in ((X1, H, 'lean_now'), (X2, H, 'sharp+box'), (XV['lean+intG33+maj'][0], HI['H'], 'lean+intG33+maj')):
    gam = [X['res'][c]['gam'] for c in comps]
    fb_c, fb_l, ab_c, ab_l = strip_forms(Hm, KAP_r2, d_chain, gam)
    assert all(fb_c[c][3] == 0 for c in comps)
    SBR2 = sum(fb_c['beta'][r] * SREF for r in range(3)) + AL * fb_l['beta'] * SREF
    SABR2 = sum(ab_c[r] * SREF for r in range(3)) + AL * ab_l * SREF
    node('STRIP_BETA_R2', SBR2, TAB['strip'], 'ModBoundsR2', variant=variant)
    node('STRIP_AB_R2', SABR2, U(J['r2']['STRIP_AB_R2']), 'ModBoundsR2', dict(note='no Lean literal yet; candidate = r2_strip_ibp.json STRIP_AB_R2 + 1 ulp'), variant=variant)
    fb_c, fb_l, ab_c, ab_l = strip_forms(Hm, KAP_old, d_chain, gam)
    for r in range(4):
        node(f'SF_beta_{r}', fb_c['beta'][r], EIC[f'SF_beta_{r}'], 'U-3 strip form', variant=variant)
        node(f'SF_ab_{r}', ab_c[r], EIC[f'SF_ab_{r}'], 'U-3 strip form', variant=variant)
    node('SF_beta_al', fb_l['beta'], EIC['SF_beta_al'], 'U-3 strip form', variant=variant)
    node('SF_ab_al', ab_l, EIC['SF_ab_al'], 'U-3 strip form', variant=variant)
# D-3: Cells/Table.lean literals vs eiC
OUT['D3_table_vs_eiC'] = {k: dict(table=str(TAB[t]), eiC=str(EIC[e]), equal=bool(TAB[t] == EIC[e]), table_minus_eiC_rel=fl((TAB[t] - EIC[e]) / EIC[e]))
                          for k, t, e in (('BETA0', 'beta0lead', 'BETA0'), ('BETA0_dlead', 'beta0dlead', 'BETA0_dlead'), ('BETA1', 'beta1', 'BETA1'),
                                          ('BETAF', 'betaF', 'BETAF'), ('QB', 'qb', 'QB'))}

# ------------------------------------------------------------------------------------------------ recommended route: minimum room per node
ROUTE = {'EIC': 'lean+intG33+maj', 'E0': 'N3Pi+qbox', 'ModBoundsR2': 'lean+intG33+maj', 'U-3 strip form': 'lean+intG33+maj'}
rec = {}
for nm, vv in OUT['nodes'].items():
    g = next(iter(vv.values()))['group']
    v = ROUTE.get(g)
    if nm in ('OFFD',):
        v = 'intG33+maj'
    if nm == 'H33':
        v = 'intG33'
    if v not in vv:
        v = 'lean_now' if 'lean_now' in vv else next(iter(vv))
    rec[nm] = dict(variant=v, ok=vv[v]['ok'], room_rel=vv[v]['room_rel'])
OUT['recommended_route'] = dict(route=ROUTE, nodes=rec, all_ok=all(r['ok'] for r in rec.values()),
                                min_room=min((r['room_rel'], nm) for nm, r in rec.items()))
# ------------------------------------------------------------------------------------------------ args, output
OUT['inputs'] = {k: dict(path=p, sha256=SHA[k], pin=pin_status[k]) for k, p in SRC.items()}
OUT['args'] = dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'LC_ALL', 'PATH', 'PYTHONDONTWRITEBYTECODE')},
                   python=sys.version.split()[0], precision_bits=__import__('ivq').PB,
                   scripts={f: hashlib.sha256(open(os.path.join(HERE, f), 'rb').read()).hexdigest() for f in ('mod_replay.py', 'ivq.py', 'simplexq.py', 'pins.py')})
summary = {}
for nm, vv in OUT['nodes'].items():
    summary[nm] = {v: (r['ok'], r['room_rel']) for v, r in vv.items()}
OUT['summary'] = summary
outp = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(HERE), 'out', 'mod_replay.json')
json.dump(OUT, open(outp, 'w'), indent=1, sort_keys=True)
with open(outp + '.time', 'w') as f:
    f.write(f'runtime_s {time.time() - T0:.1f}\n')
for nm, vv in summary.items():
    print(f'{nm:16s}', '  '.join(f'{v}: {"OK " if ok else "FAIL"} {rm:+.3e}' for v, (ok, rm) in vv.items()))
print('recommended route all_ok', OUT['recommended_route']['all_ok'], 'min room', OUT['recommended_route']['min_room'])
print('runtime', round(time.time() - T0, 1), 's')
