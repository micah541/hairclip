#!/usr/bin/env python3
"""u_export stage (tag v4c_uexport): certified NumUHair fields of Prop. U (Lemma U, lemmaU_v44.tex) for the Lean unit U1.

  cd tools && PYTHONHASHSEED=0 python3 wd.py 800 ../logs/u_export_runN.log -- python3 -B u_export.py --out ../out/u_export.json

Spec: writeup/lean_wp/TAKEOVER/U_GATE/U_GATE_REPORT.md (sections 3-5) with the main-session decisions of Dec 9:
  (a) zone-III MINIMAL pad: b0 0.10032, b1 0.42016, bz 0.014306, N^2 = (8.289e-5, 0.10160, 1.35806, 25350);
  (b) merged Young steps per column at level 2 with eps = 1/10 (positive budget reserve);
  (c) field-route Ghat literals (9 digits; not the NumU 348342);
  (d) Z1R = outward 6-digit decimal >= b1 + p U1(379.5) at the padded b1 (0.50787 is NOT outward for b1 = 0.42016);
  (e) sweep grid log-step 0.0025, 800 y-cells; Phi_j by closed arithmetic from fields (NumU Phi literals not used).
Basis: the frozen U_GATE tools (u_sweeps, u_exact, wd) and their frozen LU_GATE/bhat101 base (tools/base), sha256 asserted below.
Importing base/gate_core reruns the LU_GATE port and asserts every pinned input against manifest_v39.
Arithmetic: python-flint arb (outward) for enclosures; fmpq (exact) for every closed-arithmetic node.  One process; deterministic output
(no timestamps); writes only the --out file."""
import os, sys, json, math, re, argparse, subprocess, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'base')); sys.path.insert(1, HERE)
STAGE = '/home/claude/s1spec/step3nl_v4c_uexport'

def _sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

# frozen copies of the U_GATE tools (hashes = U_GATE/out/SHA256SUMS and U_GATE/tools/base_SHA256.txt)
FROZEN = {'base/common.py': 'fea8cf80ea07b098ad45b42dadd75cb440dd53a4db61b72e13374be37609d13c', 'base/g_K.py': '028c1adb10badae62e47be2b3e47af69700cdfb91a322f8e0e71fd5ed94d4e9c',
          'base/g_closure.py': 'ac7f7cef624652cafef97fc230e8f06891bf6f977f84775aad47e3dbb3db1cde', 'base/g_ghat.py': '25947eb1fa3eedd2feb10a8ceef947c050384cb7d22a6607060bd8396fc4b2ca',
          'base/g_prim.py': '6d52292c420e75637b3494c3455f884ac992ec78b323fffe3dbacc65c1811b7d', 'base/g_weight.py': '4ef743e30cb52912e0d1da5bb5a95c6ed5b24e5b7eca3ba28ebd6181b4862cf8',
          'base/g_zone3.py': 'd0207ee00d7dbab4f3011796ea370bbebe9f9993f42557c145e722431228e8ef', 'base/gate_core.py': '45c8df53419f5c5ea7a45d47e77b30e172cb7423b4b81480df10e6b266470e64',
          'base/retune.py': '9d11ba3da4e9490cc592d90b662c325668f98365f4d9d396db7900fc7b1be4ea', 'u_sweeps.py': '0b7f53e0bf5419c010c6e56d500d168cfd4c2d977da115f597ec9083c95ae093',
          'u_exact.py': '5de89d72c205977f5a7de8ed36c76e21b1c3a26a8d4660f29b763592f5d8e8da', 'wd.py': 'c9ed426ae2829002808eec812e9be8e0d2477277ea44db2c03fd92a0300208b5'}
for f_, h_ in FROZEN.items():
    assert _sha(os.path.join(HERE, f_)) == h_, ('frozen tool changed', f_)

ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); ap.add_argument('--grid', default='0.0025:800'); ap.add_argument('--eps', default='1/10')
ap.add_argument('--bb-tol', default='1e-5'); ap.add_argument('--bb-maxeval', default='60000')
A_ = ap.parse_args()
ARGV = list(sys.argv); sys.argv = [sys.argv[0]]
import gate_core as G                                     # reruns the LU_GATE port (~200 s), asserts pins
from flint import arb, fmpq, ctx
import common as C
from common import Q, A, upf, lof, use, astr
import g_ghat as GG, g_K as GK
import u_sweeps as SW
import u_exact as UX
ctx.prec = 128
REPO = C.REPO; LEAN = REPO + '/lean/CWFlow/Hairclip'
TAG = 'v4c_uexport'; OUTREL = 's1spec/step3nl_v4c_uexport/out/u_export.json'
OUT = dict(what='u_export: certified NumUHair fields of Prop. U (Lemma U) + exact closure at the exported literals (Lean shape)', tag=TAG,
           decisions=dict(a='zone-III minimal pad b0 0.10032, b1 0.42016, bz 0.014306, N2 (8.289e-5, 0.10160, 1.35806, 25350)',
                          b='merged Young steps per column at level 2, eps = %s' % A_.eps, c='field-route Ghat literals (9 digits)',
                          d='Z1R = outward 6-digit decimal >= b1 + p U1(379.5) at b1 = 0.42016', e='sweep grid %s (log-step:y-cells); Phi by closed arithmetic' % A_.grid),
           rows=[], notes={})
for f_ in FROZEN: C.INPUTS[os.path.join(HERE, f_)] = dict(sha256=FROZEN[f_], pin='frozen copy of U_GATE tool (sha = U_GATE SHA256SUMS / base_SHA256.txt)')

def git(*a): return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True, check=True).stdout.strip()
HEAD = git('rev-parse', 'HEAD'); assert HEAD.startswith('8043db9'), HEAD
LEANFILES = ('Glue/HairConsts.lean', 'LemmaU/Spec.lean', 'LemmaU/B3bcStrict.lean', 'SA/Consts.lean', 'SA/ConstsR.lean', 'SA/ConstsR2.lean',
             'HandOff.lean', 'LemmaU/Profile.lean', 'LemmaU/Weight.lean', 'Defs2Far.lean')
BLOBS = {}
for f in LEANFILES:
    p = LEAN + '/' + f; rel = os.path.relpath(p, REPO)
    assert git('status', '--porcelain', '--', rel) == '', ('modified vs HEAD', rel)
    blob = git('rev-parse', 'HEAD:' + rel); BLOBS[rel] = blob
    assert git('hash-object', p) == blob, ('working file != HEAD blob', rel)
    C.INPUTS[p] = dict(sha256=C.sha(p), pin='git HEAD %s blob %s (clean, hash-object checked)' % (HEAD[:12], blob))
BHAT101 = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
use(BHAT101, pin_required=False, expect='348425e45d9d517d6d31a77e5d83c81c0926c4c325896026a7d8c168532a4058')
NUM = json.load(open(BHAT101))['numU_literals']['values']
DIVF = '/home/claude/s1spec/writeup/lean_wp/WP23a_U0/out/divform_L012.json'; use(DIVF, pin_required=False)
OUT['repo'] = dict(head=HEAD, blobs=BLOBS)

# ------------------------------------------------------------------------------------------------ Lean constants (parsed, asserted)
def rd(f): return open(LEAN + '/' + f).read()
hc = rd('Glue/HairConsts.lean')
m = re.search(r'Eh := fun j => match j with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  Bh := fun j => match j with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  C0 := fun k => match k with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  C1 := fun k => match k with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)', hc)
assert m, 'hairK layout'
v = [Q(x) for x in m.groups()]; vs = list(m.groups())
sp = rd('LemmaU/Spec.lean')
mb = re.search(r'def BhFine : ℕ → ℝ\n  \| 0 => ([\d.e-]+)\n  \| 1 => ([\d.e-]+)\n  \| _ => ([\d.e-]+)', sp); assert mb
mr = re.search(r'def rampN2 : ℕ → ℝ\n  \| 0 => ([\d.e-]+)\n  \| 1 => ([\d.e-]+)\n  \| 2 => ([\d.e-]+)\n  \| _ => ([\d.e-]+)', sp); assert mr
assert '|B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.41974 ∧ |B.v τ y| ≤ 0.014291' in sp
sc = rd('SA/Consts.lean')
ABAR_S = re.search(r'def abar : ℝ := ([\d.e-]+)', sc).group(1); BETAB_S = re.search(r'def betabar : ℝ := ([\d.e-]+)', sc).group(1)
ABAR = Q(ABAR_S); BETAB = Q(BETAB_S)
assert 'def EhdispR : Fin 3 → ℝ := ![1.2004e-6, 1.0442e-4, 0.0567904]' in rd('SA/ConstsR.lean')
assert re.search(r'theorem cdU_le : cdU ≤ 1.46343e-8', rd('LemmaU/Profile.lean'))
ho = rd('HandOff.lean'); assert re.search(r'def H3thr : ℕ → ℝ\n  \| 0 => 2e-7\n  \| _ => 1e-5', ho) and re.search(r'def H2thr : ℕ → ℝ\n  \| 0 => 1e-8\n  \| 1 => 1e-6\n  \| _ => 1e-3', ho)
assert 'theorem hairK_Bh' in hc
d2 = rd('Defs2Far.lean'); assert 'def gU : ℝ := 361147' in d2 and 'def Kb : ℝ := 1 / 1000' in d2
LEANC = dict(Eh=v[0:3], Bh=v[3:6], C0=v[6:9], C1=v[9:12], BhFine=[Q(x) for x in mb.groups()], rampN2_HEAD=[Q(x) for x in mr.groups()],
             abar=ABAR, betabar=BETAB, g=Q(361147), H2=[Q('1e-8'), Q('1e-6'), Q('1e-3')], H3=[Q('2e-7'), Q('1e-5'), Q('1e-5')])
LEANC_S = dict(Eh=vs[0:3], Bh=vs[3:6], C0=vs[6:9], C1=vs[9:12], BhFine=list(mb.groups()), rampN2_HEAD=list(mr.groups()), abar=ABAR_S, betabar=BETAB_S,
               g='361147', H2=['1e-8', '1e-6', '1e-3'], H3=['2e-7', '1e-5', '1e-5'])
OUT['lean_constants'] = LEANC_S
assert [str(x) for x in LEANC['Bh']] == [str(Q(x)) for x in ('4.92217e-6', '5.64998e-4', '0.370787')]

# ------------------------------------------------------------------------------------------------ decimal helpers
def qdec(q):
    """exact decimal text of an fmpq whose denominator divides a power of 10 (asserted), scientific, all digits kept"""
    q = Q(q); n, d = int(q.p), int(q.q)
    if n == 0: return '0'
    dd = d
    for pr in (2, 5):
        while dd % pr == 0: dd //= pr
    assert dd == 1, ('not decimal', q)
    k = 0
    while (10 ** k) % d: k += 1
    M = n * (10 ** k // d); e = -k
    s = '-' if M < 0 else ''; M = abs(M); ds = str(M).rstrip('0'); e += len(str(M)) - len(ds)
    E = e + len(ds) - 1
    out = s + ds[0] + ('.' + ds[1:] if len(ds) > 1 else '') + 'e' + str(E)
    assert Q(out) == q, (out, q)
    return out

def dec_up(x, n): return UX.dec_up(x, n)
def exact_end(x, up=True):
    """the exact rational value of an arb endpoint"""
    m_, e_ = (x.upper() if up else x.lower()).man_exp(); m_, e_ = int(m_), int(e_)
    return fmpq(m_ * 2 ** e_) if e_ >= 0 else fmpq(m_, 2 ** (-e_))
def dec_exact(x, n, up=True):
    """n-significant-digit decimal >= (<=) the arb's upper (lower) endpoint, computed exactly (no float stage)"""
    v = exact_end(x, up); assert v > 0
    e = 0
    while Q(10) ** e <= v: e += 1
    while Q(10) ** (e - 1) > v: e -= 1
    sc = e - n; unit = Q(10) ** sc if sc >= 0 else Q(1, 10 ** (-sc))
    k = v / unit; kf = int(k.p) // int(k.q)
    if up and kf * unit < v: kf += 1
    q = kf * unit; assert (q >= v) if up else (q <= v)
    return q
def dec_lo(x, n): return UX.dec_lo(x, n)

ROWS = OUT['rows']
def row(id_, what, val, lit, d='up', group='', note=''):
    """exact (fmpq) or arb comparison row; kill criterion = any FAIL"""
    if isinstance(val, fmpq):
        ok = (val <= lit) if d == 'up' else (val >= lit); vtxt = qdec(dec_up(A(val), 15)) if d == 'up' else qdec(dec_lo(A(val), 15))
        room = (float(lit / val) if val > 0 else None) if d == 'up' else (float(val / lit) if lit > 0 else None)
    else:
        ok = bool(arb(val.upper()) <= A(lit)) if d == 'up' else bool(arb(val.lower()) >= A(lit)); vtxt = astr(val, 15)
        room = (lof(A(lit) / arb(val.upper())) if val.upper() > 0 else None) if d == 'up' else (lof(arb(val.lower()) / A(lit)) if lit > 0 else None)
    r = dict(id=id_, group=group, what=what, value=vtxt, literal=qdec(lit) if isinstance(lit, fmpq) else str(lit), dir=d, room=room,
             status='PASS' if ok else 'FAIL', note=note)
    ROWS.append(r); return r

# ------------------------------------------------------------------------------------------------ fields
FIELDS = {}; ORDER = []
def field(name, group, meaning, enc, lit=None, d='up', method='', lean='', n=10, kind='c', comps=None, derived=False):
    """a NumUHair field: literal = the NumU/bhat101 literal if it bounds the enclosure, else an n-digit outward decimal.
    kind 'c' = meaning field (certified enclosure of the stated quantity); 'derived' = closed arithmetic from other field literals."""
    numU = lit
    if lit is not None:
        ok = (arb(enc.upper()) <= A(Q(lit))) if d == 'up' else (arb(enc.lower()) >= A(Q(lit)))
        if not ok: lit = None
    if lit is not None: q = Q(lit)
    elif d == 'up' and enc.upper() <= 0: q = fmpq(0)
    else: q = dec_up(enc, n) if d == 'up' else dec_lo(enc, n)
    litd = qdec(q)
    raw = upf(enc) if d == 'up' else lof(enc)
    if (d == 'up' and Q(repr(raw)) > q) or (d == 'lo' and Q(repr(raw)) < q):      # literal finer than a double: exact decimal raw
        raw = qdec(dec_exact(enc, 30, d == 'up'))
        assert (Q(raw) <= q) if d == 'up' else (Q(raw) >= q), ('raw beyond literal', name)
    r = dict(name=name, group=group, meaning=meaning, arb_ball=astr(enc, 30), raw=raw, lit=litd, dir=d, method=method, lean_field=lean or ('NumUHair.' + name),
             kind=('derived' if derived else kind), numU_literal=numU, numU_literal_used=(numU is not None and lit is not None))
    r['room'] = (lof(A(q) / arb(enc.upper())) if enc.upper() > 0 else None) if d == 'up' else lof(arb(enc.lower()) / A(q))
    assert (arb(enc.upper()) <= A(q)) if d == 'up' else (arb(enc.lower()) >= A(q)), ('literal not outward', name)
    r['cert_tag'] = '@cert file=%s key=fields/%s/raw raw=%s lit=%s dir=%s kind=c' % (OUTREL, name, raw if isinstance(raw, str) else repr(raw), litd, d)
    if comps is not None:
        r['comps'] = comps; r['comps_sha256'] = hashlib.sha256(json.dumps(dict(meaning=meaning, comps=comps), sort_keys=True).encode()).hexdigest()
    FIELDS[name] = r; ORDER.append(name); r['_q'] = q
    return q

# weight
F = {}
F['Gam1'] = field('Gamma1_Theta', 'weight', 'Gamma_1(Theta) = sup|Theta\'/Theta| (C_j of Lemma T(iii))', G.wb['G1'], '4.00000000000000000000054', method='g_weight B&B + tails')
for k_, lit in (('G1', '4.0000358'), ('G2', '16.000322'), ('G3', '64.00218'), ('kap', '8.0000358'), ('kap2', '64.00061')):
    F[k_ + 'P'] = field('%s_Theta_phi' % k_, 'weight', {'G1': 'Gamma_1(Theta phi)', 'G2': 'Gamma_2(Theta phi)', 'G3': 'Gamma_3(Theta phi)', 'kap': 'kappa~(Theta phi)', 'kap2': 'kappa~_2(Theta phi)'}[k_] + ' (Leibniz from Theta)', G.TP[k_], lit, method='g_weight + Leibniz')
F['D28p'] = field('D28phi28', 'weight', 'D(28) phi(28) = (1 + g/28^4) e^{1/28000}', G.D28p, NUM['D28phi28'], method='closed form (exp bound)')
F['phi28'] = field('phi28', 'weight', 'phi(28) = e^{K_b/28}', (A(Q(1, 28000))).exp(), '1.0000358', method='exp bound')
F['ell_lo'] = field('ell1_lo', 'weight', 'ln 1.5 >= literal', (arb(3) / 2).log(), '0.4054651', d='lo', method='log bound')
# A-coefficient sups
ASUP = {}
for kind in 'ab':
    for k in range(9):
        for M0q, tg in ((Q(15, 100), 'base'), (Q(11, 100), 'ramp')):
            ASUP[(kind, k, M0q)] = field('F%s_%d_%s' % (kind, k, tg), 'A-coef', 'sup_{|f|<=%s} |d^%d %s(f)|, %s(f) = %s' % (M0q, k, kind, kind, '(1+f^2)^-2' if kind == 'a' else '-3f(1+f^2)^-3'),
                                         GG.sup_ab(kind, k, M0q), None, method='exact rational function, 1000-cell centred form', n=10)
# inner ramp scalars (B&B of the gate)
F['L_max'] = field('L_max', 'inner-ramp', 'sup |Xi\'/Xi| on the inner ramp at g = 361147', G.LMAX, NUM['L_max'], method='g_K B&B')
F['R_ratio'] = field('R_ratio', 'inner-ramp', 'exp(L_max ln 2) >= sup Xi / inf Xi', G.RR, NUM['R_ratio'], method='closed form from L_max (exp)')
F['C_eta'] = field('C_eta', 'inner-ramp', 'sup |(Xi eta eta\')\'|/Xi over the g-range', G.CETA, '13.376', method='g_K B&B')
F['Lmax'] = F['L_max']; F['R'] = F['R_ratio']

# ------------------------------------------------------------------------------------------------ field-route Ghat, Y_next, footw (A-sup literals) + merged Young
T = G.T
SUPSAVE = dict(GG._SUP)
for (kind, k, M0q), q in ASUP.items(): GG._SUP[(kind, k, M0q, GG.NCELL)] = A(q)
GamL = {0: arb(1), 1: A(F['G1P']), 2: A(F['G2P']), 3: A(F['G3P'])}
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
kapL, kap2L = A(F['kapP']), A(F['kap2P'])
L0f = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, kapL, kap2L)
OFf = GG.outer_foot(L0f, M0q, M1q, kapL)
yaddf = {j: {k: v_ for k, v_ in OFf[j]['yadd'].items()} for j in (1, 2)}
LPf = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, kapL, kap2L, yadd=yaddf)
EPS = Q(A_.eps); DFRAC = Q(2, 25)

def level_YC(j, merge, eps):
    """re-derive YC of level j from its pieces (YC_base + Young adds + inner foot adds + outer-foot Y adds); merge: top-dissipation Young
    steps collected per column x and charged once with share count_x * dfrac * (1 - eps) (Cauchy-Schwarz)"""
    Lv = LPf[j]; At = Lv['At']; Ab = {k: d.get((), arb(0)) for k, d in At.items()}; n = j + 2
    YCb = GG.YC_base(T[j], j, Ab, GamL); amin = (1 + A(M0q) ** 2) ** -2; M1 = A(M1zq)
    add = {k: arb(0) for k in range(n + 1)}; top = {}
    def put(x, y, wt):
        if x > y: x, y = y, x
        assert y <= n and not (x == n and y == n)
        if y == n:
            if merge: top.setdefault(x, []).append(wt)
            else: add[x] += wt * wt / (4 * A(DFRAC) * amin)
        elif x == y: add[x] += wt
        else: add[x] += wt / 2; add[y] += wt / 2
    for it in Lv['items']:
        if it[0] == 'P': put(it[1], it[2], it[3])
        elif it[0] == 'L4': put(3, it[1], 3 * M1 * it[2]); put(2, it[1], kapL * M1 * it[2])
        else:
            w = it[1]; put(3, 3, A(Q(3, 2)) * kapL * M1 * w); put(3, 4, A(Q(3, 2)) * M1 * w); put(2, 3, kapL * kapL / 2 * M1 * w); put(2, 4, kapL / 2 * M1 * w)
    cols = {}
    for x, ws in top.items():
        add[x] += sum(ws, arb(0)) ** 2 / (4 * len(ws) * A(DFRAC) * (1 - A(eps)) * amin); cols[x] = len(ws)
    fadd = {k: arb(0) for k in add}; etap = GG.ETAP(); DEL = A(Q(1, 10))
    if Lv['has33']: fadd[3] += Lv['w33'] * M1 * etap * kapL * DEL
    for it in Lv['items']:
        if it[0] != 'L4': continue
        if it[1] == 3: fadd[3] += it[2] * M1 * etap * DEL
        elif it[1] == 2: fadd[2] += it[2] * M1 * etap
    YC = {k: YCb[k] + add.get(k, arb(0)) + fadd.get(k, arb(0)) + yaddf.get(j, {}).get(k, arb(0)) for k in YCb}
    return YC, cols

# regression: the unmerged re-derivation reproduces run_levels
for j in range(3):
    YCr, _ = level_YC(j, False, Q(0))
    for k in YCr:
        assert abs(YCr[k] - LPf[j]['YC'][k]).upper() <= arb('1e-20') * (1 + abs(LPf[j]['YC'][k]).upper()), ('level_YC regression', j, k)
YC2m, COLS2 = level_YC(2, True, EPS)
Gm2 = GG.ghat(YC2m, 2, M0q, kap2L)
GHenc = [[LPf[j]['G'][k] for k in range(j + 1)] for j in range(2)] + [[Gm2[k] for k in range(3)]]
F['GH'] = []
for j in range(3):
    rowq = []
    for k in range(j + 1):
        rowq.append(field('Ghat_%d%d' % (j, k), 'Ghat(arith)', 'Ghat_%d%d: closed arithmetic (Lean norm_num) from the A-sup, Gamma(Theta phi), kappa~, kappa~_2 fields and the exact tables%s'
                          % (j, k, '; level 2 with the merged Young steps (eps = %s)' % qdec(EPS) if j == 2 else ''), GHenc[j][k], None, method='derived (field route)', n=9, derived=True))
    F['GH'].append(rowq)
YN_LIT = ('457.092', '356.940', '1320.220')
YNenc = [LPf[0]['YC'][1], LPf[1]['YC'][2], YC2m[3]]
F['Ynext'] = [field('Ynext_%d' % j, 'Ghat(arith)', 'Y_{%d} of level %d (coefficient of |rho| in K_%d%d)%s' % (j + 1, j, j, j, ' (merged Young)' if j == 2 else ''), YNenc[j], YN_LIT[j],
                    method='derived (field route)', derived=True) for j in range(3)]
FWf = GG.inner_footw(LPf, M0q, M1zq, kapL)
F['footw'] = [fmpq(0)] + [field('footw_%d' % j, 'inner-ramp', 'inner L4/S33 foot data weight, level %d (closed arithmetic from A-sup fields)' % j, FWf[j], NUM['footw_%d' % j], method='derived (field route)', derived=True) for j in (1, 2)]
W33f = field('W33', 'inner-ramp', 'W33 = sum of S33 item weights at level 2 (closed arithmetic from A-sup fields)', LPf[2]['w33'], None, method='derived (field route)', n=12, derived=True)
OUT['notes']['merged_young_level2'] = dict(eps=qdec(EPS), columns={str(x): c for x, c in sorted(COLS2.items())},
                                           YC_chain={str(k): astr(v_, 15) for k, v_ in LPf[2]['YC'].items()}, YC_merged={str(k): astr(v_, 15) for k, v_ in YC2m.items()},
                                           Ghat22_chain=astr(LPf[2]['G'][2], 15), Ghat22_merged=astr(Gm2[2], 15))
# budget (exact)
amin = Q(160000, 167281); assert (1 + Q(15, 100) ** 2) ** -2 == amin
BUD = {}
for j in range(3):
    _, cols = level_YC(j, True, Q(0)); ntop = sum(cols.values()); reserve = Q(1, 10) if LPf[j]['has33'] else Q(0)
    e_ = EPS if j == 2 else Q(0)
    used = Q(3, 2) + ntop * DFRAC * (1 - e_) + reserve
    BUD[j] = dict(columns={str(x): c for x, c in sorted(cols.items())}, n_top_steps=ntop, eps=qdec(e_) if e_ else '0', reserve=str(reserve), used=str(used), available='2', slack=str(2 - used))
    row('BUD.%d' % j, 'level-%d dissipation budget (units a_min = 160000/167281): 3/2 + %d top Young steps x (2/25)(1-%s) + reserve %s <= 2' % (j, ntop, qdec(e_) if e_ else '0', reserve),
        used, Q(2), group='budget')
row('BUD.2.reserve', 'level-2 budget reserve 2 - used > 0 (merged Young, eps = %s)' % qdec(EPS), 2 - Q(BUD[2]['used']), Q(0), d='lo', group='budget')
OUT['notes']['budget'] = BUD

# ------------------------------------------------------------------------------------------------ inner K_jk with coefficient vectors (comps)
BXI = GK.inner_boxes(A(Q(3, 10)), Q(300000), Q(640000))
AtR = GG.eval_At(GG.build_At(Q(1, 80)), Q(11, 100), Q(52, 100))          # A-sup LITERALS (ramp box) via _SUP
AbR = {k: d.get((), arb(0)) for k, d in AtR.items()}
CRl = GK.coef_arrays(T, AbR); KZCl = GK.coef_Z(T, AtR)
GG._SUP.clear(); GG._SUP.update(SUPSAVE)
KB = A(Q(1, 1000)); TOL = float(A_.bb_tol); MAXE = int(A_.bb_maxeval)
BBREC = {}
def comps_of(cm):
    return [[int(mm), qdec(dec_up(cm[mm], 14)) if cm[mm].upper() > 0 else '0'] for mm in sorted(cm)]
def bbK(name, comps, Yq):
    coef = {mm: A(Q(c)) for mm, c in comps}
    f = GK.target(GK.inner_geom, KB, coef, A(Yq) if Yq is not None else None)
    ubv, lbv, nev = GK.bb_sup(f, BXI, stop_at=None, tol=TOL, maxeval=MAXE)
    BBREC[name] = dict(ub=ubv, lb=lbv, nev=nev, gap=(ubv / lbv - 1) if lbv > 0 else None)
    return arb(ubv)
KRAW = {j: {} for j in range(3)}; KZL = {j: {} for j in range(3)}
for j in range(3):
    for k in range(j + 2):
        cmp_ = comps_of(CRl[j][k]); Yq = F['Ynext'][j] if k == j else None
        enc = bbK('Kraw_%d%d' % (j, k), cmp_, Yq)
        KRAW[j][k] = field('Kraw_%d%d' % (j, k), 'inner-ramp', 'sup over the inner boxes (t in [0,1], w >= 0, a_W = 3/10, g in [3e5, 6.4e5]) of eps-weight x (sum_(m,c) in comps c|rem_m| %s) '
                           '(g_K.inner_geom; true coefficient <= comps literal from the ramp A-sup fields x tables)' % ('+ Ynext_%d |rho|' % j if k == j else ''),
                           enc, None, method='g_K B&B with the comps literals, tol %g, maxeval %d' % (TOL, MAXE), n=10, comps=dict(rem=cmp_, Y=('Ynext_%d' % j if k == j else None)))
    for key in sorted(KZCl[j]):
        cmp_ = comps_of(KZCl[j][key]); nm = 'Kz_%d_%s' % (j, ''.join(str(x) for x in key))
        enc = bbK(nm, cmp_, None)
        KZL[j][key] = field(nm, 'inner-ramp', 'sup over the inner boxes of eps-weight x sum_(m,c) in comps c|rem_m|: jet class %s of level %d (cutoff x Z-monomial)' % (key, j),
                            enc, None, method='g_K B&B with the comps literals', n=10, comps=dict(rem=cmp_, Y=None))
# fold in exact rationals (mirror of g_K.fold; smallest sup first)
SUPLq = {0: Q(11, 100), 1: M1zq}
Kq = {j: {k: KRAW[j][k] for k in KRAW[j]} for j in range(3)}; CUBq = {}; FOLD = []
for j in range(3):
    for key in sorted(KZL[j]):
        idx = list(key); w = KZL[j][key]; mult = []
        while len(idx) > 2 and any(x < 2 for x in idx):
            x = min([x for x in idx if x < 2], key=lambda x: SUPLq[x]); idx.remove(x); w = w * SUPLq[x]; mult.append(x)
        if len(idx) > 2:
            kk = (j, tuple(sorted(idx))); CUBq[kk] = CUBq.get(kk, fmpq(0)) + w; FOLD.append(dict(level=j, cls=list(key), into='cubic%s' % (tuple(sorted(idx)),), sups=mult)); continue
        a_, b_ = sorted(idx)
        for kk, ww in (((a_, w),) if a_ == b_ else ((a_, w / 2), (b_, w / 2))): Kq[j][kk] = Kq[j].get(kk, fmpq(0)) + ww
        FOLD.append(dict(level=j, cls=list(key), into=[a_, b_], sups=mult))
assert set(CUBq) <= {(2, (2, 2, 2)), (2, (2, 2, 3))}, CUBq
OUT['notes']['K_fold'] = FOLD
num_k = {(0, 0): 'K_00', (0, 1): 'K_01', (1, 0): 'K_10', (1, 1): 'K_11', (1, 2): 'K_12', (1, 3): 'K_13', (2, 0): 'K_20', (2, 1): 'K_21', (2, 2): 'K_22', (2, 3): 'K_23'}
F['K'] = {j: {} for j in range(3)}
for (j, k), nm in num_k.items():
    F['K'][j][k] = field(nm, 'inner-ramp', 'K_%d%d = Kraw_%d%d + folded jet classes (closed arithmetic: Kz fields x box sups 0.11 / 0.534, shares 1 or 1/2)' % (j, k, j, k),
                         A(Kq[j][k]), NUM[nm], method='derived (exact fold of field literals)', derived=True)
F['c223'] = field('c223', 'inner-ramp', '(2,2,3) cubic class: folded Kz fields (exact)', A(CUBq.get((2, (2, 2, 3)), fmpq(0))), NUM['c223'], method='derived', derived=True)
F['c33'] = field('c33', 'inner-ramp', 'c33 = W33 C_eta/3 + (2,2,2) cubic class (exact from field literals)', A(W33f * F['C_eta'] / 3 + CUBq.get((2, (2, 2, 2)), fmpq(0))), NUM['c33'],
                 method='derived', derived=True)
OUT['notes']['K_bb'] = BBREC

# ------------------------------------------------------------------------------------------------ launch, mismatch, forcing, K3
F['CAD'] = field('CA_D', 'launch', 'sup_[28,350] W(ln(y/56)) D phi y/28', G.PR['CAD'], NUM['CA_D'], method='1D B&B')
F['qD'] = field('qD', 'launch', 'D(350) phi(350) sum_i W(sigma_0 + i l1)/w_min', G.PR['qD'], NUM['qD'], method='finite sum + geometric tail')
dinr = {r['id']: r for r in G.ROWS if r['id'].startswith('U08d')}
F['Din'] = [field('Delta_in_%d' % j, 'launch', 'p^{2j} c_dU^2 int_{ln28}^{ln350} W(s - ln56) D phi e^{2ps} ds', arb(dinr['U08d.%d' % j]['enclosure']), NUM['Delta_in_%d' % j], method='acb.integral') for j in range(3)]
p_ = A(Q('1.0246')); cdU = A(Q('1.46343e-8'))
dU_enc = [(p_ ** j * cdU * (arb(56).log() * p_).exp()) ** 2 * arb(2).log() for j in range(3)]
F['deltaU'] = [field('deltaU_%d' % j, 'mismatch', '(p^j c_dU 56^p)^2 ln 2 with c_dU <= 1.46343e-8 (Lean cdU_le)', dU_enc[j], NUM['deltaU_%d' % j], method='closed form (rpow, log)') for j in range(3)]
cells = []
for key in [k for k in G.C5['launch'] if k.startswith('c') and '_' in k]:
    lo_, hi_ = key[1:].split('_'); a = Q(lo_.replace('o', '/')); b = Q(hi_.replace('o', '/'))
    e2 = arb([r for r in G.ROWS if r['id'] == 'U08e.' + key][0]['enclosure']); e3 = arb([r for r in G.ROWS if r['id'] == 'U08f.' + key][0]['enclosure'])
    c2 = field('c2_' + key, 'launch', 'c_2 on y_c-cell [%s, %s] (sup_[28,60] W D phi y/28 at the left end)' % (a, b), e2, NUM['c2_' + key], method='monotone in y -> value at y = 60')
    c3 = field('c3_' + key, 'launch', 'c_3 on y_c-cell [%s, %s] (5 windows)' % (a, b), e3, NUM['c3_' + key], method='closed form (W unimodal)')
    cells.append(dict(name='c' + key[1:], sw=lo_, c2=c2, c3=c3, ufine=bool(a >= 150 and b <= Q(16867, 100)), zoneI_II=bool(b <= Q(16867, 100)), a=a, b=b))
assert len(cells) == 18
IWe = field('int_W_em2s', 'forcing', 'int_R W(s) e^{-2s} ds', G.PR['intWe'], NUM['int_W_em2s'], method='acb.integral + tails')
E06 = field('exp_0p6', 'forcing', 'e^{2 a_W} = e^{0.6}', (A(Q(3, 5))).exp(), None, method='exp bound', n=9)
CPR = [field('cprime_%d' % j, 'forcing', "c'_%d = sup_{0<U<=0.1} |(D-4)^%d (D-2)(D-3) Phi(U)|/U (v3.2 Prop. B')" % (j, j), G.PR['cprime'][j], ('0.0520', '0.1446', '0.4324')[j],
            method='exact rational functions + 1D B&B (gate U04)') for j in range(3)]
UMAX = Q(9, 100); cm_q = Q(1, 4) - ABAR
def Phi_exact(yc):
    t1 = ABAR * Q('1.0246') * UMAX / yc * UX.sq_up(F['D28p'] * IWe)
    out = []
    for j in range(3):
        t2 = CPR[j] * UMAX * E06 * UX.sq_up(F['D28p']) / (4 * Q(28 ** 4)) * (Q(28) / yc) ** 2
        out.append((t1 + t2) / cm_q)
    return out
PHI = {str(yc).replace('/', 'o'): Phi_exact(yc) for yc in SW.YC_LIST}
U1E = lambda y: A(Q('1.3056')) * A(Q('1.5e-4')) * (A(y).log() * p_).exp()
F['U1at'] = {'84': field('U1_84', 'K3', 'U_1(84 lambda_1) = 1.3056 alpha_1 84^p (late windows)', U1E(Q(84)), None, method='rpow bound', n=9)}
for c in cells:
    if c['zoneI_II']: F['U1at'][c['name']] = field('U1_' + c['name'], 'K3', 'U_1(1.5 b) = 1.3056 alpha_1 (1.5 b)^p at the right end of %s' % c['name'], U1E(c['b'] * Q(3, 2)), None, method='rpow bound', n=9)

# ------------------------------------------------------------------------------------------------ zone III (minimal pad) -> outer Delta_j
PAD = dict(box=[Q('0.10032'), Q('0.42016'), Q('0.014306')], N2=[Q('8.289e-5'), Q('0.10160'), Q('1.35806'), Q('25350')])
pU1q = field('pU1_3795', 'outer-ramp', 'p U_1(379.5) = 1.0246 x 1.3056 alpha_1 379.5^p', p_ * U1E(Q('379.5')), None, method='rpow bound', n=9)
Z1R = dec_up(A(PAD['box'][1] + pU1q), 6)
row('Z1R', 'zone III |z_1| <= b1 + p U1(379.5) <= Z1R (b1 = 0.42016; closed arithmetic from the pU1 field)', PAD['box'][1] + pU1q, Z1R, group='outer')
row('Z1R.alt', 'informational: the alternative literal 0.50787 >= b1 + pU1 ? (outward-correct only if PASS)', PAD['box'][1] + pU1q, Q('0.50787'), group='info')
ROWS[-1]['status'] = 'INFO-' + ROWS[-1]['status']
row('Z1R.M1', 'Z1R <= M_1 = 0.52', Z1R, Q('0.52'), group='outer'); row('Z1R.M1z', 'Z1R <= M1z = 0.534', Z1R, Q('0.534'), group='outer')
row('Z1box', 'Z1 |f| <= b0 <= M_0 = 0.15', PAD['box'][0], Q('0.15'), group='outer'); row('Z1bz', 'Z1 |z_0| <= bz <= M_0^z = 0.16', PAD['box'][2], Q('0.16'), group='outer')
for k in range(4):
    row('N2pad.%d' % k, 'padded N^2_%d >= HEAD rampN2_%d (pad only raises)' % (k, k), PAD['N2'][k], LEANC['rampN2_HEAD'][k], d='lo', group='outer')
RCHI = arb(253); q_ = 1 / (1 - 4 * A(ABAR)); DPHI = (1 + arb(600000) / RCHI ** 4) * (A(Q('0.001')) / RCHI).exp(); pref = q_ * RCHI ** -4 * DPHI
ELL = (arb(3) / 2).log(); D253p = (1 + arb(361147) / arb(253) ** 4) * (A(Q(1, 1000)) / 253).exp()
Kf, GEN, _ = GK.fold(G.Ko, G.KZo, {0: A(PAD['box'][2]), 1: A(Z1R)})
gen = {j: {} for j in (0, 1, 2)}
for (j, key), val in GEN.items(): gen[j][key] = val
N = [A(x) for x in PAD['N2']]
N2s, N3s = N[2].sqrt(), N[3].sqrt()
sob = (N[2] / ELL + 2 * N2s * N3s).sqrt(); C222 = N[2] * sob; C223 = N2s * sob * N3s
F['outer'] = []
for j in range(3):
    pair = sum((Kf[j][k] * N[k] for k in Kf[j]), arb(0))
    cub = gen[j].get((2, 2, 2), arb(0)) * C222 + gen[j].get((2, 2, 3), arb(0)) * C223
    s33 = G.OF_corr[j]['W33'] * G.CXI / 3 * C222; foot = G.OF_corr[j]['footw_out'] * N[2]
    DRl = pref * (pair + cub + s33 + foot); DRb = 8 * A(ABAR) * (A(Q(15, 8)) / ELL) / (RCHI * (1 - 4 * A(ABAR))) * DPHI * N[j]
    val = DRl * D253p + DRb
    F['outer'].append(field('outer_%d' % j, 'outer-ramp', 'Delta_%d = DeltaR_%d D(253) phi(253) + DeltaR^b_%d at the zone-III minimal-pad data (b0, bz, Z1R, N^2 padded); '
                            'K^o, Kz^o, CXI, footw_out, W33 = gate B&B enclosures' % (j, j, j), val, None, method='g_zone3 formula, own K^o', n=7))
    row('OUT.vsNumU.%d' % j, 'informational: Delta_%d at the minimal pad vs NumU outer_%d literal' % (j, j), val, Q(NUM['outer_%d' % j]), group='info')
    ROWS[-1]['status'] = 'INFO-' + ROWS[-1]['status']
OUT['zone3_pad'] = dict(box=[qdec(x) for x in PAD['box']], N2=[qdec(x) for x in PAD['N2']], Z1R=qdec(Z1R), pU1_3795=qdec(pU1q))

# ------------------------------------------------------------------------------------------------ sweeps (step majorants)
dl_, ny_ = A_.grid.split(':'); Gd = SW.grid(float(dl_)); cells_y = SW.profiles(A(LEANC['g']), A(F['GH'][2][2]), A(ABAR), int(ny_))
vals, Tt = SW.majorants(cells_y, Gd)
vq = {k: [dec_up(x, 7) for x in vv] for k, vv in vals.items()}; Tq = {k: dec_up(x, 7) for k, x in Tt.items()}
for k in vq:
    for x, qq in zip(vals[k], vq[k]): assert arb(x.upper()) <= A(qq)
for k in ('inn', 'E', 'X', 'rs'):
    field('ST_%s' % k, 'sweeps', 'tail: for Y >= Y_N = %s, y in [28,56]: f_%s(y) W(ln(y/Y)) <= ST (Y_N/Y)^4' % (qdec(Gd[-1]), k), Tt[k], None, method='arb, W <= e^{4(sigma+a_W)}', n=7)
    Tq[k] = FIELDS['ST_%s' % k]['_q']
SWE = SW.sweep_values(Gd, vq, Tq, cm_q)
swd = {str(yc).replace('/', 'o'): dict(Sigma_in=d['inn'], Sigma_E=d['E'], Sigma_X=d['X'], Sigma_rs2=d['rs'], S_X=d['S_X']) for yc, d in SWE.items()}
OUT['sweeps'] = dict(meaning='SW_k list: for every i < N and Y in [grid_i, grid_{i+1}], y in [28,56]: f_k(y) W(ln(y/Y)) <= G_k[i]; profiles f_inn = |d/ds eta^2| D phi y/28, '
                     'f_E = (28/y)^3 D phi, f_X = D phi y/28, f_rs = y^-4 max(0, Ghat_22 D - (1-4abar) g) eta^2 phi y/28 (Ghat_22 = field literal); W = WU; s = ln y',
                     grid=[qdec(x) for x in Gd], G={k: [qdec(x) for x in vv] for k, vv in vq.items()}, T={k: qdec(x) for k, x in Tq.items()},
                     n_intervals=len(Gd) - 1, ycells=int(ny_), log_step=dl_, Ghat22_in_rs=qdec(F['GH'][2][2]),
                     raw_upper={k: [upf(x) for x in vv] for k, vv in vals.items()},
                     per_yc_closed={a: {k: qdec(dec_up(A(x), 16)) for k, x in d.items()} for a, d in swd.items()},
                     cert_tag={k: '@cert file=%s key=sweeps/G/%s (list) dir=up kind=c' % (OUTREL, k) for k in vq})

# ------------------------------------------------------------------------------------------------ exact closure at the exported literals
F2 = dict(F)
UX.NODES.clear()
RC = UX.closure(F2, LEANC, cells, swd, PHI, 'export', record=True)
K3R = UX.K3(F, LEANC, RC['out'], cells, 'export')
def parts_dump(name):
    B, P, aux = RC['out'][name]
    return dict(B=[float(x) for x in B], terms=[{k: float(v_) for k, v_ in P[j].items()} for j in range(3)])
OUT['closure'] = dict(min_slack=float(RC['worst'][0]), at=[RC['worst'][1], RC['worst'][2]], babs=float(RC['babs']),
                      slacks={'%s|%d' % k: float(v_) for k, v_ in sorted(RC['slack'].items())}, ufine=[float(x) for x in RC['ufine']],
                      ufine_room=[float(LEANC['BhFine'][j] / RC['ufine'][j]) for j in range(3)], late=parts_dump('late'), binding=parts_dump(RC['worst'][1]))
OUT['nodes'] = UX.NODES
# (R2) with the exported Ghat_22, and the NumU literal (informational)
R2thr = (1 - 4 * A(ABAR)) * 361147 / ((1 + arb(361147) / arb(56) ** 4) * (A(Q(1, 28000))).exp())
OUT['notes']['R2_threshold'] = astr(R2thr, 15)
# cross-check of u_exact against the gate's arb g_closure on the same inputs
import g_closure as GCl
I2 = G.literal_inputs([A(b) for b in LEANC['Bh']])
I2['EH'] = [A(x) for x in LEANC['Eh']]; I2['C0'] = [A(x) for x in LEANC['C0'][:2]]; I2['C1'] = [A(x) for x in LEANC['C1'][:2]]
I2['abar'] = A(ABAR); I2['bbar'] = A(ABAR)
I2.update(dict(Lmax=A(F['Lmax']), R=A(F['R']), D28p=A(F['D28p']), c33=A(F['c33']), c223=A(F['c223']), footw=[A(x) for x in F['footw']], Gam1=A(F['Gam1']),
               GH=[[A(x) for x in r_] for r_ in F['GH']], K={j: {k: A(x) for k, x in F['K'][j].items()} for j in range(3)}, outer=[A(x) for x in F['outer']],
               CAD=A(F['CAD']), qD=A(F['qD']), Din=[A(x) for x in F['Din']]))
for c_ in I2['cells']:
    cc = [c for c in cells if c['name'] == c_['name']][0]; c_['c2'] = A(cc['c2']); c_['c3'] = A(cc['c3'])
for a_, d_ in swd.items(): I2['sw'][a_] = {k: A(v_) for k, v_ in d_.items()}
for a_ in PHI: I2['Phi'][a_] = [A(x) for x in PHI[a_]]
I2['Phi']['late'] = I2['Phi']['56']
CRa = GCl.closure(I2, [A(b) for b in LEANC['Bh']])
OUT['notes']['crosscheck_g_closure_arb'] = dict(min_slack=lof(CRa['worst'][0]), at=[CRa['worst'][1], CRa['worst'][2]], agree_rel=abs(lof(CRa['worst'][0]) / float(RC['worst'][0]) - 1))

# ------------------------------------------------------------------------------------------------ output
for nm in ORDER: FIELDS[nm].pop('_q')
OUT['fields'] = {nm: FIELDS[nm] for nm in ORDER}
OUT['field_order'] = ORDER
OUT['cells'] = [dict(name=c['name'], sw=c['sw'], a=qdec(c['a']), b=qdec(c['b']), ufine=c['ufine'], zoneI_II=c['zoneI_II']) for c in cells]
OUT['gate_counts'] = {s: sum(1 for r in G.ROWS if r['status'] == s) for s in sorted(set(r['status'] for r in G.ROWS))}
OUT['args'] = C.args_block(dict(argv=ARGV, head=HEAD))
fails = [r['id'] for r in ROWS if r.get('status') == 'FAIL'] + [n['name'] for n in UX.NODES if n.get('ok') is False]
OUT['kill'] = dict(failures=fails, verdict='PASS' if not fails else 'KILL')
tmp = A_.out + '.tmp'
json.dump(OUT, open(tmp, 'w'), indent=1, sort_keys=True, default=str); os.replace(tmp, A_.out)
print('DONE min slack %.9f at %s; ufine rooms %s; fails %s' % (float(RC['worst'][0]), RC['worst'][1:], OUT['closure']['ufine_room'], fails))
print('Ghat:', [[qdec(x) for x in r_] for r_ in F['GH']], 'Z1R', qdec(Z1R), 'outer', [qdec(x) for x in F['outer']])
print('budget:', {j: (b['n_top_steps'], b['slack']) for j, b in BUD.items()}, 'fields', len(ORDER))
