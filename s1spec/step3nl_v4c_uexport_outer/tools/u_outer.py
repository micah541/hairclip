#!/usr/bin/env python3
"""u_export_outer (tag v4c_uexport_outer): certified addendum to the u_export stage.  The outer-ramp kernels of Lemma U Step 8
(K^o_jk, Kz^o classes, C_xi) as certified FIELDS with coefficient vectors (comps), the kernels stated as FUNCTIONS (outer_fn.py), and
Delta_j (NumUHair outer_j) re-derived as closed arithmetic over field literals: an expression DAG built from +, x and nonnegative
rational constants only (the QH `PE` language), with three square roots and two closed-form constants entering as monotone inputs.

  cd tools && PYTHONHASHSEED=0 python3 wd.py 800 ../logs/u_outer_runN.log -- python3 -B u_outer.py --out ../out/u_outer.json

Decision (main session, Dec 10; QH_REPORT.md 'Stop'): new dir, kernels with comps, phi as a function, ONE g convention:
  g = gU = 361147 (Lean Defs2Far.gU; the weight D = 1 + gU e^{-4s} of Lemma U) for every scalar factor:
    sup_{outer ramp} D phi = D(253) phi(253) at gU  (D phi decreasing in the rescaled y, and y = r/lambda >= 253 lambda_1/lambda >= 253
    on the outer ramp since lambda <= lambda_1 after tau_1), used for the prefactor sup(D phi), the assembly factor D(253)phi(253) and
    Delta^{R,b};  the kernels are sups over a g-box [3e5, 6e5] that contains gU (and an a-box containing a_W = 3/10), so the pointwise
    link at the production point is an instance.  (u_export used sup(D phi) at g = 6e5 and D(253)phi(253) at gU: both are upper bounds of
    the gU quantity; the single convention removes the mismatch and is the true quantity.)
Basis: frozen base of the u_export stage (s1spec/step3nl_v4c_uexport/tools/base, sha256 asserted) and its frozen u_exact.py; inputs asserted
against manifest_v39 (common.use) and against the u_export stage SHA256SUMS.  Arithmetic: python-flint arb (outward) for every enclosure;
fmpq (exact) for the closed-arithmetic replay.  One process, deterministic output, writes only --out."""
import os, sys, json, math, re, argparse, subprocess, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
UX_STAGE = '/home/claude/s1spec/step3nl_v4c_uexport'
BASE = UX_STAGE + '/tools/base'
sys.path.insert(0, BASE); sys.path.insert(1, UX_STAGE + '/tools'); sys.path.insert(2, HERE)

def _sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

# u_export stage files used (hashes = s1spec/step3nl_v4c_uexport/SHA256SUMS, asserted line by line)
SUMS = {ln.split()[1]: ln.split()[0] for ln in open(UX_STAGE + '/SHA256SUMS') if ln.strip()}
USED = ['tools/base/common.py', 'tools/base/g_K.py', 'tools/base/g_ghat.py', 'tools/base/g_weight.py', 'tools/u_exact.py', 'out/u_export.json',
        'out/lean/NumUHair.lean', 'tools/replay_v2.py']
for f_ in USED:
    assert _sha(os.path.join(UX_STAGE, f_)) == SUMS[f_], ('u_export stage file changed', f_)
assert SUMS['out/u_export.json'].startswith('0859f48f')
ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); ap.add_argument('--bb-tol', default='1e-6'); ap.add_argument('--bb-maxeval', default='200000')
A_ = ap.parse_args(); ARGV = list(sys.argv)
from flint import arb, fmpq, ctx
import common as C
from common import Q, A, upf, lof, astr
import g_ghat as GG, g_K as GK
import u_exact as UX
import outer_fn as OFN
ctx.prec = 128; GK.init()
for f_ in USED: C.INPUTS[os.path.join(UX_STAGE, f_)] = dict(sha256=SUMS[f_], pin='u_export stage SHA256SUMS (sha %s)' % _sha(UX_STAGE + '/SHA256SUMS')[:16])
C.INPUTS[UX_STAGE + '/SHA256SUMS'] = dict(sha256=_sha(UX_STAGE + '/SHA256SUMS'), pin='u_export stage record (not pinned in a manifest yet)')
C.INPUTS[os.path.join(HERE, 'outer_fn.py')] = dict(sha256=_sha(os.path.join(HERE, 'outer_fn.py')), pin='own tool (this stage)')
C.INPUTS[os.path.abspath(__file__)] = dict(sha256=_sha(os.path.abspath(__file__)), pin='own tool (this stage)')
STAGE = '/home/claude/s1spec/step3nl_v4c_uexport_outer'; TAG = 'v4c_uexport_outer'; OUTREL = 's1spec/step3nl_v4c_uexport_outer/out/u_outer.json'
EXPP = UX_STAGE + '/out/u_export.json'; EX = json.load(open(EXPP)); EF = EX['fields']
BHAT101 = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
C.use(BHAT101, pin_required=False, expect='348425e45d9d517d6d31a77e5d83c81c0926c4c325896026a7d8c168532a4058')
NUM = json.load(open(BHAT101))['numU_literals']['values']
GATE7 = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/LU_GATE/out/gate_run7.json'; C.use(GATE7, pin_required=False)   # informational comparison only
G7 = json.load(open(GATE7))

# ---------------------------------------------------------------- repo: HEAD, Lean constants (clean blobs), NumUHair.lean (= u_export gen)
REPO = C.REPO; LEAN = REPO + '/lean/CWFlow/Hairclip'
def git(*a): return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True, check=True).stdout.strip()
HEAD = git('rev-parse', 'HEAD'); assert HEAD == EX['repo']['head'], HEAD
BLOBS = {}
for f in ('SA/Consts.lean', 'Defs2Far.lean'):
    p = LEAN + '/' + f; rel = os.path.relpath(p, REPO)
    assert git('status', '--porcelain', '--', rel) == '' and git('hash-object', p) == git('rev-parse', 'HEAD:' + rel), rel
    BLOBS[rel] = git('rev-parse', 'HEAD:' + rel); C.INPUTS[p] = dict(sha256=_sha(p), pin='git HEAD %s blob %s (clean)' % (HEAD[:12], BLOBS[rel]))
NUH = LEAN + '/LemmaU/NumUHair.lean'
_litlines = lambda t: sorted(re.findall(r'\n  (\w+ : Q\.\w+ ≤ [0-9.e+-]+|[0-9.e+-]+ ≤ Q\.\w+)\n', t))
_LL = _litlines(open(NUH, encoding='utf-8').read())
assert len(_LL) > 100 and _LL == _litlines(open(UX_STAGE + '/out/lean/NumUHair.lean', encoding='utf-8').read()), 'repo NumUHair.lean literals != u_export generated text'
C.INPUTS[NUH] = dict(sha256=_sha(NUH), pin='untracked (QH-edited docstrings); every field literal line asserted equal to u_export out/lean/NumUHair.lean (SHA256SUMS)')
sc = open(LEAN + '/SA/Consts.lean').read(); ABAR_S = re.search(r'def abar : ℝ := ([\d.e-]+)', sc).group(1); ABAR = Q(ABAR_S)
assert ABAR_S == EX['lean_constants']['abar']
d2 = open(LEAN + '/Defs2Far.lean').read()
for s_ in ('def gU : ℝ := 361147', 'def Kb : ℝ := 1 / 1000', 'def DU (s : ℝ) : ℝ := 1 + gU * Real.exp (-(4 * s))', 'def phiU (s : ℝ) : ℝ := Real.exp (Kb * Real.exp (-s))',
           '(Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹'):
    assert s_ in d2, s_
GU = Q(361147); KBq = Q(1, 1000); KB = A(KBq)
nsrc = open(NUH, encoding='utf-8').read()
def litq(f): return Q(re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (f, f), nsrc).group(1))
NUMU_OUTER = [litq('outer_%d' % j) for j in range(3)]
for j in range(3): assert NUMU_OUTER[j] == Q(EF['outer_%d' % j]['lit'])

OUT = dict(what='u_export_outer: outer-ramp kernels K^o, Kz^o, C_xi of Lemma U Step 8 as certified fields with comps (kernels as functions), '
                'and Delta_j re-derived as closed arithmetic (PE DAG) over field literals', tag=TAG, rows=[], notes={})
ROWS = OUT['rows']
def row(id_, what, val, lit, d='up', group='', note=''):
    if isinstance(val, fmpq):
        ok = (val <= lit) if d == 'up' else (val >= lit); vtxt = str(val) if val.q < 10 ** 40 else '%.17g' % float(val)
        room = (float(lit / val) if val > 0 else None) if d == 'up' else (float(val / lit) if lit > 0 else None)
    else:
        ok = bool(arb(val.upper()) <= A(lit)) if d == 'up' else bool(arb(val.lower()) >= A(lit)); vtxt = astr(val, 15)
        room = (lof(A(lit) / arb(val.upper())) if val.upper() > 0 else None) if d == 'up' else (lof(arb(val.lower()) / A(lit)) if lit > 0 else None)
    r = dict(id=id_, group=group, what=what, value=vtxt, literal=str(lit), dir=d, room=room, status='PASS' if ok else 'FAIL', note=note)
    ROWS.append(r); return r

def qdec(q):
    q = Q(q); n, d = int(q.p), int(q.q)
    if n == 0: return '0'
    dd = d
    for pr in (2, 5):
        while dd % pr == 0: dd //= pr
    assert dd == 1, ('not decimal', q)
    k = 0
    while (10 ** k) % d: k += 1
    M = n * (10 ** k // d); e = -k; s = '-' if M < 0 else ''; M = abs(M); ds = str(M).rstrip('0'); e += len(str(M)) - len(ds); E_ = e + len(ds) - 1
    out = s + ds[0] + ('.' + ds[1:] if len(ds) > 1 else '') + 'e' + str(E_); assert Q(out) == q; return out

# ---------------------------------------------------------------- A-sup LITERALS (u_export fields) -> GG cache (as u_export.py:197-205, 268-271)
FLD = {}
def flit(nm): return Q(EF[nm]['lit'])
for kind in 'ab':
    for k in range(9):
        for M0q, tg in ((Q(15, 100), 'base'), (Q(11, 100), 'ramp')): GG._SUP[(kind, k, M0q, GG.NCELL)] = A(flit('F%s_%d_%s' % (kind, k, tg)))
T = GG.load_tables()                                          # asserts the manifest_v39 pin of tables_exact.pkl
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
GamL = {0: arb(1), 1: A(flit('G1_Theta_phi')), 2: A(flit('G2_Theta_phi')), 3: A(flit('G3_Theta_phi'))}
kapL, kap2L = A(flit('kap_Theta_phi')), A(flit('kap2_Theta_phi'))
YNq = [flit('Ynext_%d' % j) for j in range(3)]
# outer coefficient arrays (gate_core.py:198-199: base box M0 = 0.15, U = 9/100, M1 = 0.52) with the A-sup literals
AtO = GG.eval_At(GG.build_At(Uq), M0q, M1q); AbO = {k: d.get((), arb(0)) for k, d in AtO.items()}
CO = GK.coef_arrays(T, AbO); KZO = GK.coef_Z(T, AtO)
# outer foot data (u_export.py:208 OFf = gate_core.py:81 with field literals)
L0f = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, kapL, kap2L)
OFf = GG.outer_foot(L0f, M0q, M1q, kapL)

# ---------------------------------------------------------------- fields
FIELDS = {}; ORDER = []
def field(name, group, meaning, enc, d='up', method='', n=10, comps=None, derived=False, kernel=None):
    q = UX.dec_up(enc, n) if d == 'up' else UX.dec_lo(enc, n)
    if d == 'up' and enc.upper() <= 0: q = fmpq(0)
    raw = upf(enc) if d == 'up' else lof(enc)
    assert (Q(repr(raw)) <= q) if d == 'up' else (Q(repr(raw)) >= q), ('raw beyond literal', name)
    assert (arb(enc.upper()) <= A(q)) if d == 'up' else (arb(enc.lower()) >= A(q)), ('literal not outward', name)
    r = dict(name=name, group=group, meaning=meaning, arb_ball=astr(enc, 30), raw=raw, lit=qdec(q), dir=d, method=method, lean_field='NumUOuter.' + name,
             kind='derived' if derived else 'c', room=(lof(A(q) / arb(enc.upper())) if enc.upper() > 0 else None))
    r['cert_tag'] = '@cert file=%s key=fields/%s/raw raw=%r lit=%s dir=%s kind=c' % (OUTREL, name, raw, r['lit'], d)
    if kernel is not None: r['kernel'] = kernel
    if comps is not None:
        r['comps'] = comps; r['comps_sha256'] = hashlib.sha256(json.dumps(dict(meaning=meaning, comps=comps), sort_keys=True).encode()).hexdigest()
    FIELDS[name] = r; ORDER.append(name); r['_q'] = q
    return q

def comps_of(cm):
    return [[int(mm), qdec(UX.dec_up(cm[mm], 14)) if cm[mm].upper() > 0 else '0'] for mm in sorted(cm)]

BX = OFN.outer_boxes_fn(Q(300000), Q(600000)); BXold = GK.outer_boxes(Q(300000), Q(600000))
TOL = float(A_.bb_tol); MAXE = int(A_.bb_maxeval); BBREC = {}
def bb(name, comps=None, Yq=None, which='K'):
    coef = {mm: A(Q(c)) for mm, c in comps} if comps is not None else None
    Ya = A(Yq) if Yq is not None else None
    f = GK.target(OFN.outer_geom_fn, KB, coef, Ya, which=which)
    ubv, lbv, nev = GK.bb_sup(f, BX, stop_at=None, tol=TOL, maxeval=MAXE)
    fo = GK.target(GK.outer_geom, KB, coef, Ya, which=which)        # informational: the u_export ball/hull kernel, same comps
    ubo, lbo, nevo = GK.bb_sup(fo, BXold, stop_at=None, tol=1e-5, maxeval=60000)
    BBREC[name] = dict(ub=ubv, lb=lbv, nev=nev, gap=(ubv / lbv - 1) if lbv > 0 else None, converged=bool(ubv <= lbv * (1 + TOL)),
                       ball_kernel_ub=ubo, ball_kernel_lb=lbo, ball_kernel_nev=nevo)
    print('bb %-14s ub %.12g lb %.12g nev %d | ball ub %.12g' % (name, ubv, lbv, nev, ubo), flush=True)
    return arb(ubv)

KDOM = ('t in [0,1], w in [0, oo), a in [0, 3/10 + 1e-15], g in [3e5, 6e5], v in [0, oo); s = ln 253 + t ln1.5 + v, sigma = t ln1.5 + w; '
        'production point a = 3/10 (WU), g = gU = 361147 lies in the box')
KO = {j: {} for j in range(3)}; KZq = {j: {} for j in range(3)}
for j in range(3):
    for k in range(j + 2):
        cmp_ = comps_of(CO[j][k]); Yq = YNq[j] if k == j else None
        enc = bb('Ko_%d%d' % (j, k), cmp_, Yq)
        KO[j][k] = field('Ko_%d%d' % (j, k), 'outer-ramp', 'K^o_%d%d = sup over the outer domain of e^{-4 t ln1.5} (sum_(m,c) in comps c|rem_m| %s) (outer_fn.outer_geom_fn: '
                         'chi = 1 - S, phi = exp(K_b e^{-s}) as a function, theta(s, g) as a function); true coefficient <= comps literal from the base A-sup fields x tables'
                         % (j, k, '+ Ynext_%d |rho^|' % j if k == j else ''), enc, method='B&B (outer_fn) with the comps literals, tol %g, maxeval %d' % (TOL, MAXE),
                         comps=dict(rem=cmp_, Y=('Ynext_%d' % j if k == j else None)), kernel=dict(form='K', domain=KDOM))
    for key in sorted(KZO[j]):
        cmp_ = comps_of(KZO[j][key]); nm = 'Kzo_%d_%s' % (j, ''.join(str(x) for x in key))
        enc = bb(nm, cmp_, None)
        KZq[j][key] = field(nm, 'outer-ramp', 'sup over the outer domain of e^{-4 t ln1.5} sum_(m,c) in comps c|rem_m|: jet class %s of level %d (cutoff x Z-monomial, outer ramp)' % (key, j),
                            enc, method='B&B (outer_fn) with the comps literals', comps=dict(rem=cmp_, Y=None), kernel=dict(form='K', domain=KDOM))
CXIq = field('CXI', 'outer-ramp', 'C_xi = sup over the outer domain of e^{-4 t ln1.5} |L chi chi\' + chi\'^2 + chi chi\'\'|, L = -4 + (Theta phi)\'/(Theta phi)',
             bb('CXI', which='ceta'), method='B&B (outer_fn)', kernel=dict(form='ceta', domain=KDOM))
FWa = {j: OFf[j]['footw_out'] for j in range(3)}; W33a = {j: OFf[j]['W33'] for j in range(3)}     # fields created after the DAG (literal >= DAG value)
assert FWa[0].upper() <= 0 and W33a[0].upper() <= 0 and W33a[1].upper() <= 0

# ---------------------------------------------------------------- closed-form constants (g = gU convention)
PHI253 = Q(253000, 252999)                       # exp(x) <= 1/(1-x), x = 1/253000  (Lean: Real.exp_bound_div_one_sub_of_interval')
assert (A(Q(1, 253000))).exp() < A(PHI253)
D253 = 1 + GU / Q(253) ** 4
QF = 1 / (1 - 4 * ABAR)
ELL_LO = flit('ell1_lo'); assert ELL_LO == Q('0.4054651') and EF['ell1_lo']['dir'] == 'lo'
CHIP_HI = fmpq(-((-Q(15, 8) / ELL_LO).p * 10 ** 12 // (Q(15, 8) / ELL_LO).q), 10 ** 12)      # = QH chip upper bound (ceil, 12 digits)
assert CHIP_HI >= Q(15, 8) / ELL_LO and arb(CHIP_HI) > A(Q(15, 8)) / (arb(3) / 2).log()
PAD = EX['zone3_pad']; NP = [Q(x) for x in PAD['N2']]; BZ = Q(PAD['box'][2]); Z1R = Q(PAD['Z1R'])
OUT['constants'] = dict(g='gU = 361147 (single convention)', phi253_hi=str(PHI253), D253_gU=str(D253), q=str(QF), ell1_lo=qdec(ELL_LO), chip_hi=str(CHIP_HI),
                        abar=ABAR_S, pad=dict(N2=PAD['N2'], bz=PAD['box'][2], Z1R=PAD['Z1R'], note='Prop. U hypotheses (D5a), not certified here'))

# ---------------------------------------------------------------- Delta_j in arb (fields as literals), the reference value
def delta_arb():
    pref_ = A(QF) * A(Q(1, 253 ** 4)) * A(D253) * (A(Q(1, 253000))).exp()
    DPH = A(D253) * (A(Q(1, 253000))).exp()
    Ko_a = {j: {k: A(v) for k, v in d.items()} for j, d in KO.items()}; KZ_a = {j: {k: A(v) for k, v in d.items()} for j, d in KZq.items()}
    Kf, GEN, _ = GK.fold(Ko_a, KZ_a, {0: A(BZ), 1: A(Z1R)})
    N = [A(x) for x in NP]; N2s, N3s = N[2].sqrt(), N[3].sqrt(); ELL = (arb(3) / 2).log()
    sob = (N[2] / ELL + 2 * N2s * N3s).sqrt(); C222 = N[2] * sob; C223 = N2s * sob * N3s
    CHI = A(Q(15, 8)) / ELL; out = []; parts = []
    for j in range(3):
        pair = sum((Kf[j][k] * N[k] for k in Kf[j]), arb(0))
        cub = GEN.get((j, (2, 2, 2)), arb(0)) * C222 + GEN.get((j, (2, 2, 3)), arb(0)) * C223
        s33 = W33a[j] * A(CXIq) / 3 * C222; foot = FWa[j] * N[2]
        DRl = pref_ * (pair + cub + s33 + foot); DRb = 8 * A(ABAR) * CHI / (253 * (1 - 4 * A(ABAR))) * DPH * N[j]
        out.append(DRl * DPH + DRb); parts.append(dict(pair=upf(pref_ * pair * DPH), cubic=upf(pref_ * cub * DPH), s33=upf(pref_ * s33 * DPH), foot=upf(pref_ * foot * DPH), Rb=upf(DRb)))
    return out, parts, Kf, GEN
DARB, DPARTS, KFa, GENa = delta_arb()

# ---------------------------------------------------------------- PE DAG (QH language: +, x, nonneg rational constants)
NODES = []; KEY = {}
def mk(node):
    if node in KEY: return KEY[node]
    NODES.append(node); KEY[node] = len(NODES) - 1; return len(NODES) - 1
def Cn(q):
    q = fmpq(q); assert q >= 0, q
    return mk(('c', int(q.p), int(q.q)))
ZERO = Cn(0); ONE = Cn(1)
def isc(a): return NODES[a][0] == 'c'
def cv(a): return fmpq(NODES[a][1], NODES[a][2])
def add(a, b):
    if a == ZERO: return b
    if b == ZERO: return a
    if isc(a) and isc(b): return Cn(cv(a) + cv(b))
    return mk(('add', a, b))
def mul(a, b):
    if a == ZERO or b == ZERO: return ZERO
    if a == ONE: return b
    if b == ONE: return a
    if isc(a) and isc(b): return Cn(cv(a) * cv(b))
    return mk(('mul', a, b))
def cm(q, e): return mul(Cn(q), e)
def ssum(lst):
    r = ZERO
    for x in lst: r = add(r, x)
    return r
INAMES = []; INROUTE = {}; XLIT = {}
def inp(name, xlit, route):
    INAMES.append(name); XLIT[name] = Q(xlit); INROUTE[name] = route; return mk(('v', len(INAMES) - 1))
X = {}
for k in range(9): X['Fa_%d_base' % k] = inp('Fa_%d_base' % k, litq('Fa_%d_base' % k), 'NumUHair field (true sup <= literal)')
for k in range(9): X['Fb_%d_base' % k] = inp('Fb_%d_base' % k, litq('Fb_%d_base' % k), 'NumUHair field')
for nm in ('G1_Theta_phi', 'G2_Theta_phi', 'G3_Theta_phi', 'kap_Theta_phi'): X[nm] = inp(nm, litq(nm), 'NumUHair field')
X['chip'] = inp('chip', CHIP_HI, 'sup|chi\'| = (15/8)/ln1.5 <= (15/8)/ell1_lo (QHGhat chip_le, field ell1_lo)')
for nm in ORDER:
    if FIELDS[nm]['kind'] == 'c': X[nm] = inp(nm, FIELDS[nm]['_q'], 'NumUOuter field (this stage), kernel sup <= literal')
for k in range(4): X['N2_%d' % k] = inp('N2_%d' % k, NP[k], 'zone-III pad (Prop. U hypothesis, D5a)')
X['bz'] = inp('bz', BZ, 'zone-III pad |z_0| <= bz (Prop. U hypothesis)'); X['Z1R'] = inp('Z1R', Z1R, '|z_1| <= b1 + pU1(379.5) <= Z1R (u_export row Z1R)')
X['phi253'] = inp('phi253', PHI253, 'exp(1/253000) <= 253000/252999 (exp x <= 1/(1-x), 0 <= x < 1)')
SQ2 = UX.sq_up(NP[2]); SQ3 = UX.sq_up(NP[3]); SOBW = UX.sq_up(NP[2] / ELL_LO + 2 * SQ2 * SQ3)
X['sqN2'] = inp('sqN2', SQ2, 'sqrt(N2_2) <= sqrt(N2_2 lit) <= w, w^2 >= N2_2 lit (exact)')
X['sqN3'] = inp('sqN3', SQ3, 'sqrt(N2_3) <= sqrt(N2_3 lit) <= w, w^2 >= N2_3 lit')
X['sob'] = inp('sob', SOBW, 'sob = sqrt(N2_2/ln1.5 + 2 sqrt(N2_2) sqrt(N2_3)) <= sqrt(N2_2 lit/ell1_lo + 2 w2 w3) <= w, w^2 >= that (exact)')
OUT['sqrt_witnesses'] = dict(sqN2=dict(w=str(SQ2), x=str(NP[2]), ok=bool(SQ2 * SQ2 >= NP[2])), sqN3=dict(w=str(SQ3), x=str(NP[3]), ok=bool(SQ3 * SQ3 >= NP[3])),
                             sob=dict(w=str(SOBW), x=str(NP[2] / ELL_LO + 2 * SQ2 * SQ3), ok=bool(SOBW * SOBW >= NP[2] / ELL_LO + 2 * SQ2 * SQ3)))
assert all(v['ok'] for v in OUT['sqrt_witnesses'].values())
GAM = {0: ONE, 1: X['G1_Theta_phi'], 2: X['G2_Theta_phi'], 3: X['G3_Theta_phi']}; KAP = X['kap_Theta_phi']; CHIPn = X['chip']
AMIN = (1 + M0q ** 2) ** -2; DELO = Q(1, 1000)

def eval_At_sym(Asym):                                        # g_ghat.eval_At (GG:103-119) with symbolic sups (QH gen_ghat_pe.py:65-82)
    vals = {GG.IM1: Cn(M1q)}
    for k in range(GG.NF):
        if k < 9: vals[GG.IFA + k] = X['Fa_%d_base' % k]; vals[GG.IFB + k] = X['Fb_%d_base' % k]
    out = {}
    for key, lst in Asym.items():
        o = {}
        for poly in lst:
            for e, c in poly.items():
                zk = []; v = Cn(abs(c))
                for i, ex in enumerate(e):
                    if not ex: continue
                    if i >= GG.IZ: zk += [i - GG.IZ] * ex
                    else:
                        assert i in vals, ('A-sup index beyond k = 8', i)
                        for _ in range(ex): v = mul(v, vals[i])
                zk = tuple(sorted(zk)); o[zk] = add(o.get(zk, ZERO), v)
        out[key] = o
    return out
AtS = eval_At_sym(GG.build_At(Uq)); AbS = {k: d.get((), ZERO) for k, d in AtS.items()}

def coef_arrays_sym(T, Ab):                                   # g_K.coef_arrays (g_K.py:200-214)
    Cd = {}
    for j in (0, 1, 2):
        n = j + 2; Cd[j] = {k: {} for k in range(j + 2)}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n): continue
            for k in range(j + 2):
                w = Q(0)
                if a == k: w += Q(1) if a == b else Q(1, 2)
                elif b == k: w += Q(1, 2)
                if w == 0: continue
                for (m, i, r), co in mons.items():
                    if m == 0: continue
                    Cd[j][k][m] = add(Cd[j][k].get(m, ZERO), mul(Cn(w * co), Ab[(i, r)]))
    return Cd
def coef_Z_sym(T, At):                                        # g_K.coef_Z (g_K.py:216-228)
    Kz = {}
    for j in (0, 1, 2):
        n = j + 2; Kz[j] = {}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n): continue
            for (m, i, r), co in mons.items():
                if m == 0: continue
                for Xk, v in At[(i, r)].items():
                    if not Xk: continue
                    key = tuple(sorted([a, b] + list(Xk))); Kz[j].setdefault(key, {})
                    Kz[j][key][m] = add(Kz[j][key].get(m, ZERO), mul(Cn(co), v))
    return Kz
COS = coef_arrays_sym(T, AbS); KZS = coef_Z_sym(T, AtS)

def classify_sym(T, j, At):                                   # g_ghat.classify (GG:132-152) = QH gen_ghat_pe.classify
    n = j + 2; sup = {0: M0zq, 1: M1zq}; items = []
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        W = {}
        for (m, i, r), co in mons.items():
            for zk, v in At[(i, r)].items():
                if zk: W[zk] = add(W.get(zk, ZERO), mul(cm(co, GAM[m]), v))
        for Xk in sorted(W):
            w = W[Xk]; lows = [x for x in (a, b) if x < 2]; R = sorted([x for x in (a, b) if x >= 2] + list(Xk)); Ml = Q(1)
            for l in lows: Ml = Ml * sup[l]
            if len(R) == 1:
                assert len(lows) == 2; lo = sorted(lows, key=lambda l: sup[l]); items.append(('P', lo[1], R[0], cm(sup[lo[0]], w)))
            elif len(R) == 2: items.append(('P', R[0], R[1], cm(Ml, w)))
            elif len(R) == 3 and R.count(2) >= 2:
                r_ = list(R); r_.remove(2); r_.remove(2); items.append(('L4', r_[0], cm(Ml, w)))
            elif len(R) == 3 and R.count(3) >= 2 and 2 in R: items.append(('S33', cm(Ml, w)))
            else: raise ValueError(('unhandled', (a, b), Xk, R))
    return items
def outer_foot_sym(items):                                    # g_ghat.outer_foot (GG:208-219), footw_out and W33
    fw = ZERO; w33 = ssum([it[1] for it in items if it[0] == 'S33'])
    if any(it[0] == 'S33' for it in items):
        c1 = mul(cm(M1q, w33), CHIPn); fw = add(fw, cm(1 / DELO, mul(c1, KAP))); fw = add(fw, cm(1 / (4 * Q(1, 10) * AMIN), mul(c1, c1)))
    for it in items:
        if it[0] != 'L4': continue
        assert it[1] in (2, 3); fw = add(fw, mul(cm(M1q / DELO, it[2]), CHIPn))
    return fw, w33

OUTS = {}
for j in range(3):
    for k in range(j + 2):
        for m in sorted(COS[j][k]): OUTS['coef_Ko_%d%d_m%d' % (j, k, m)] = COS[j][k][m]
    for key in sorted(KZS[j]):
        for m in sorted(KZS[j][key]): OUTS['coef_Kzo_%d_%s_m%d' % (j, ''.join(str(x) for x in key), m)] = KZS[j][key][m]
FWS = {}; W33S = {}
for j in range(3):
    it_ = classify_sym(T, j, AtS); FWS[j], W33S[j] = outer_foot_sym(it_)
    if FWa[j].upper() > 0: OUTS['footw_out_%d' % j] = FWS[j]
    if W33a[j].upper() > 0: OUTS['W33_out_%d' % j] = W33S[j]
assert FWS[0] == ZERO and W33S[0] == ZERO and W33S[1] == ZERO

# Delta_j (g_zone3.zone3 delta(), u_export.py:381-394), g = gU everywhere, fold = g_K.fold with SUPL {0: bz, 1: Z1R} (smallest first)
SUPLq = {0: BZ, 1: Z1R}; SUPLn = {0: X['bz'], 1: X['Z1R']}
KfS = {j: {k: X['Ko_%d%d' % (j, k)] for k in range(j + 2)} for j in range(3)}; GENS = {}; FOLD = []
for j in range(3):
    for key in sorted(KZq[j]):
        idx = list(key); w = X['Kzo_%d_%s' % (j, ''.join(str(x) for x in key))]; mult = []
        while len(idx) > 2 and any(x < 2 for x in idx):
            x = min([x for x in idx if x < 2], key=lambda x: SUPLq[x]); idx.remove(x); w = mul(w, SUPLn[x]); mult.append(x)
        if len(idx) > 2:
            kk = (j, tuple(sorted(idx))); GENS[kk] = add(GENS.get(kk, ZERO), w); FOLD.append(dict(level=j, cls=list(key), into='cubic%s' % (tuple(sorted(idx)),), sups=mult)); continue
        a_, b_ = sorted(idx)
        for kk, ww in (((a_, w),) if a_ == b_ else ((a_, cm(Q(1, 2), w)), (b_, cm(Q(1, 2), w)))): KfS[j][kk] = add(KfS[j].get(kk, ZERO), ww)
        FOLD.append(dict(level=j, cls=list(key), into=[a_, b_], sups=mult))
assert set(GENS) <= {(2, (2, 2, 2)), (2, (2, 2, 3))} and set(GENa) == set(GENS)
DPHn = cm(D253, X['phi253'])                                    # D(253) phi(253) at gU
PREF = cm(QF * Q(1, 253 ** 4), DPHn)
C222 = mul(X['N2_2'], X['sob']); C223 = mul(mul(X['sqN2'], X['sob']), X['sqN3'])
for j in range(3):
    pair = ssum([mul(KfS[j][k], X['N2_%d' % k]) for k in sorted(KfS[j])])
    cub = add(mul(GENS.get((j, (2, 2, 2)), ZERO), C222), mul(GENS.get((j, (2, 2, 3)), ZERO), C223))
    s33 = mul(cm(Q(1, 3), mul(W33S[j], X['CXI'])), C222); foot = mul(FWS[j], X['N2_2'])
    DRl = mul(PREF, ssum([pair, cub, s33, foot]))
    DRb = mul(cm(8 * ABAR / (253 * (1 - 4 * ABAR)), mul(CHIPn, DPHn)), X['N2_%d' % j])
    OUTS['Delta_%d' % j] = add(mul(DRl, DPHn), DRb)

# exact evaluation at xLit
XL = [XLIT[n] for n in INAMES]
VAL = []
for nd in NODES:
    if nd[0] == 'c': VAL.append(fmpq(nd[1], nd[2]))
    elif nd[0] == 'v': VAL.append(XL[nd[1]])
    elif nd[0] == 'add': VAL.append(VAL[nd[1]] + VAL[nd[2]])
    else: VAL.append(VAL[nd[1]] * VAL[nd[2]])
for j in (1, 2):
    field('footw_out_%d' % j, 'outer-ramp', 'outer L4/S33 foot data weight, level %d (g_ghat.outer_foot, field route: closed arithmetic from the base A-sup, '
          'Gamma(Theta phi), kappa~ fields and sup|chi\'| <= (15/8)/ell1_lo; literal >= both the arb enclosure and the DAG value at xLit)' % j,
          FWa[j].union(A(VAL[OUTS['footw_out_%d' % j]])), method='derived (field route; QHOuter DAG)', n=12, derived=True)
field('W33_out_2', 'outer-ramp', 'W33 of level 2 (sum of S33 item weights; = inner W33 field)', W33a[2].union(A(VAL[OUTS['W33_out_2']])), method='derived (field route; QHOuter DAG)', n=12, derived=True)
W33q = {2: FIELDS['W33_out_2']['_q']}
row('W33.same', 'W33_out_2 literal = u_export W33 field literal (same S33 items)', W33q[2], flit('W33'), group='consistency')
ROWS[-1]['status'] = 'PASS' if W33q[2] == flit('W33') else 'INFO-DIFF'
# checks: comps (exact coefficient at the A-sup literals <= comps literal), derived fields, Delta_j
ncomp = 0
for j in range(3):
    for k in range(j + 2):
        for m, c in FIELDS['Ko_%d%d' % (j, k)]['comps']['rem']:
            row('COMP.Ko_%d%d.m%d' % (j, k, m), 'coefficient (tables x base A-sup literals, exact DAG) <= comps literal', VAL[OUTS['coef_Ko_%d%d_m%d' % (j, k, m)]], Q(c), group='comps'); ncomp += 1
        assert sorted(m for m, _ in FIELDS['Ko_%d%d' % (j, k)]['comps']['rem']) == sorted(COS[j][k])
    for key in sorted(KZS[j]):
        nm = 'Kzo_%d_%s' % (j, ''.join(str(x) for x in key))
        for m, c in FIELDS[nm]['comps']['rem']:
            row('COMP.%s.m%d' % (nm, m), 'coefficient (exact DAG) <= comps literal', VAL[OUTS['coef_%s_m%d' % (nm, m)]], Q(c), group='comps'); ncomp += 1
for nm in ('footw_out_1', 'footw_out_2', 'W33_out_2'):
    row('DER.' + nm, 'derived literal: exact DAG value at xLit (chip upper bound) <= literal', VAL[OUTS[nm]], FIELDS[nm]['_q'], group='derived')
    row('DER.%s.arb' % nm, 'consistency: arb field-route enclosure (exact chip) <= DAG value at xLit (chip rounded up)', arb(arb(FIELDS[nm]['arb_ball']).lower()), VAL[OUTS[nm]], group='consistency')
DEX = [VAL[OUTS['Delta_%d' % j]] for j in range(3)]
for j in range(3):
    row('DELTA.%d.numuhair' % j, 'Delta_%d (exact DAG at xLit, g = gU) <= NumUHair outer_%d literal (u_export / repo NumUHair.lean)' % (j, j), DEX[j], NUMU_OUTER[j], group='delta')
    row('DELTA.%d.numU' % j, 'Delta_%d <= bhat101 NumU outer_%d literal' % (j, j), DEX[j], Q(NUM['outer_%d' % j]), group='delta')
    row('DELTA.%d.arb' % j, 'consistency: arb Delta_%d (exact log/sqrt/exp) <= exact DAG value (rational upper bounds)' % j, arb(DARB[j].upper()), DEX[j], group='consistency')
    row('DELTA.%d.vs_uexport' % j, 'informational: new Delta_%d vs u_export Delta_%d enclosure (single g convention, function kernels, tol %g)' % (j, j, TOL),
        DEX[j], Q(UX.dec_up(arb(EF['outer_%d' % j]['arb_ball']), 17)), group='info')
    ROWS[-1]['status'] = 'INFO-' + ROWS[-1]['status']
# kernel comparisons
for nm, r in BBREC.items():
    ok = r['ub'] <= r['ball_kernel_ub'] * (1 + 1e-5)
    ROWS.append(dict(id='KER.%s' % nm, group='info', what='informational: function-kernel ub <= ball-kernel ub (1 + 1e-5) (ball B&B at tol 1e-5, maxeval 60000) (function values are a subset of the ball values)',
                     value=repr(r['ub']), literal=repr(r['ball_kernel_ub']), dir='up', room=r['ball_kernel_ub'] / r['ub'] if r['ub'] > 0 else None, status='INFO-' + ('PASS' if ok else 'DIFF'), note=''))
    old = None
    if nm.startswith('Ko_'): old = G7['notes']['outer_K'][nm[3]][nm[4]]
    elif nm == 'CXI': old = G7['notes']['CXI'][0]
    elif nm.startswith('Kzo_'):
        j_, key_ = nm.split('_')[1], tuple(int(c) for c in nm.split('_')[2])
        old = G7['bb'].get('Kzo|%s|%s' % (j_, key_), {}).get('ub')
    r['gate_run7_ub'] = old
OUT['notes']['bb'] = BBREC; OUT['notes']['fold'] = FOLD
OUT['notes']['delta_parts_arb'] = DPARTS
OUT['notes']['delta_arb'] = [astr(x, 20) for x in DARB]

# ---------------------------------------------------------------- DAG export (reachable nodes from the outputs)
need = set(); st = list(OUTS.values())
while st:
    i = st.pop()
    if i in need: continue
    need.add(i); nd = NODES[i]
    if nd[0] in ('add', 'mul'): st += [nd[1], nd[2]]
order = sorted(need)
OUT['dag'] = dict(language='PE (QH QHGhat.lean): v i | c n d | add a b | mul a b; every output monotone in the inputs on the nonnegative orthant (PE.eval_mono)',
                  inputs=[dict(i=i, name=n, xlit=str(XLIT[n]), route=INROUTE[n]) for i, n in enumerate(INAMES)],
                  nodes={str(i): list(NODES[i]) for i in order}, outputs={o: e for o, e in OUTS.items()},
                  values_at_xlit={o: str(VAL[e]) if VAL[e].q < 10 ** 60 else None for o, e in OUTS.items()},
                  values_at_xlit_float={o: float(VAL[e]) for o, e in OUTS.items()}, n_nodes=len(order))
OUT['delta'] = dict(formula='Delta_j = q 253^-4 DP [sum_k Kf_jk N2_k + gen222_j C222 + gen223_j C223 + (1/3) W33_out_j CXI C222 + footw_out_j N2_2] DP + Delta^{R,b}_j; '
                            'DP = D(253) phi(253) at g = gU (D(253) = 1 + gU/253^4 exact, phi(253) <= 253000/252999); q = 1/(1 - 4 abar) exact; '
                            'Kf = Ko + fold(Kzo; z0 <= bz, z1 <= Z1R; shares 1 or 1/2); C222 = N2_2 sob, C223 = sqrt(N2_2) sob sqrt(N2_3), '
                            'sob = sqrt(N2_2/ln1.5 + 2 sqrt(N2_2 N2_3)); Delta^{R,b}_j = 8 abar sup|chi\'| /(253 (1 - 4 abar)) DP N2_j (lemmaU_v44.tex Step 8, LU:337-357; '
                            'u_export.py:381-394 with the single g convention)',
                  exact_at_xlit=[str(x) for x in DEX], float=[float(x) for x in DEX], numuhair_literals=[qdec(x) for x in NUMU_OUTER],
                  room_vs_numuhair=[float(NUMU_OUTER[j] / DEX[j]) for j in range(3)], room_vs_numU=[float(Q(NUM['outer_%d' % j]) / DEX[j]) for j in range(3)],
                  tight_literal_7=[qdec(UX.dec_up(A(DEX[j]), 7)) for j in range(3)], u_export_enclosure=[EF['outer_%d' % j]['arb_ball'] for j in range(3)])
OUT['kernel'] = dict(definition=OFN.__doc__, g_convention=__doc__.split('Decision')[1].split('Basis:')[0].strip(), domain=KDOM)
for nm in ORDER: FIELDS[nm].pop('_q')
OUT['fields'] = {nm: FIELDS[nm] for nm in ORDER}; OUT['field_order'] = ORDER
OUT['repo'] = dict(head=HEAD, blobs=BLOBS)
OUT['args'] = C.args_block(dict(argv=ARGV, head=HEAD, bb_tol=TOL, bb_maxeval=MAXE))
fails = [r['id'] for r in ROWS if r['status'] == 'FAIL']
nonconv = [k for k, r in BBREC.items() if not r['converged']]
OUT['kill'] = dict(failures=fails, bb_not_converged=nonconv, verdict='PASS' if not fails else 'KILL')
tmp = A_.out + '.tmp'
json.dump(OUT, open(tmp, 'w'), indent=1, sort_keys=True, default=str); os.replace(tmp, A_.out)
print('DONE fields %d, comps rows %d, DAG nodes %d; Delta exact %s; rooms vs NumUHair %s; fails %s; not converged %s'
      % (len(ORDER), ncomp, len(order), [float(x) for x in DEX], OUT['delta']['room_vs_numuhair'], fails, nonconv))
