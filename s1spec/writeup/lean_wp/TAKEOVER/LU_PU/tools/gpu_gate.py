#!/usr/bin/env python3
"""G-PU gate (LU_PLAN §3 G-PU row, §4 F-3): the Prop. U per-cell closure (UX:61-137) in EXACT RATIONALS from the literals
that Lean has (repo working tree: LemmaU/Spec.lean as patched, NumUHair*, NumUOuter, Glue/HairConsts, SA/Consts, Defs2Far,
HandOff), Lean-shaped (every sqrt by a decimal witness r with r^2 >= x checked exactly; sqrt(ln 2) from below via
Real.log_two_gt_d9).

  cd tools && python3 wd.py 800 ../logs/gpu_runN.log -- python3 -B gpu_gate.py --out ../out/gpu_gate_runN.json

What it does:
  (A) parse every literal from the Lean sources (sha256 recorded; Spec.lean asserted = patched aeded4f6);
  (B) cross-check each literal against u_export.json: Lean literal == export 'lit' exactly, and certified ball on the right side;
      derived literals (K_jk fold, c33, c223) re-derived from the Lean Kraw/Kz/W33/C_eta literals; GhatU (Spec) == lit_Ghat (NumUHair);
      Lean constants (hairK, abar, betabar, gU, H2thr, H3thr, BhFine) == export lean_constants;
  (C) sweeps: Lean grid / 4 lists / 4 tails parsed; lists nonincreasing, nonnegative; grid strictly increasing, contains all 18 y_c;
      closed sums (ln r <= (r - 1/r)/2) per y_c (u_sweeps.sweep_values, frozen);
  (D) Phi_j per y_c (replay_v2.py:98 formula) with witness square roots;
  (E) the frozen u_exact.closure (hash asserted) on the Lean literals: (R<2), (R2), theta(28), b-absorber, 19 x 3 (K2), U-fine;
      budget rows (3/2 + n (2/25)(1-eps) + reserve <= 2);
  (F) an independent named-witness transcription of UX:87-122 (this file, `centre_named`), required to agree with (E) EXACTLY
      (same fmpq B_j for every cell and level) -> the data model of the PUArith generator (out/gpu_cells.json);
  (G) the 'cellLit' route: cell data (Sigma_in, Sigma_E, Sigma_X, Sigma_rs2, Phi_j) rounded UP to n-digit decimals
      (n = 15, 12) and the closure redone; plus witness-digit sensitivity (witnesses at 15 / 16 / 17 / 18 digits).
Kill criterion: any FAIL row / node."""
import os, sys, json, re, argparse, hashlib, math
sys.dont_write_bytecode = True
UXDIR = '/home/claude/s1spec/step3nl_v4c_uexport/tools'
sys.path.insert(0, os.path.join(UXDIR, 'base')); sys.path.insert(1, UXDIR)


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


FROZEN = {'base/common.py': 'fea8cf80ea07b098ad45b42dadd75cb440dd53a4db61b72e13374be37609d13c',
          'u_sweeps.py': '0b7f53e0bf5419c010c6e56d500d168cfd4c2d977da115f597ec9083c95ae093',
          'u_exact.py': '5de89d72c205977f5a7de8ed36c76e21b1c3a26a8d4660f29b763592f5d8e8da'}
for f_, h_ in FROZEN.items(): assert sha(os.path.join(UXDIR, f_)) == h_, f_
from flint import arb, fmpq, ctx
from common import Q, A
import u_sweeps as SW
import u_exact as UX
ctx.prec = 200

ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True)
ap.add_argument('--export', default='/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json')
ARGS = ap.parse_args()
REPO = '/mnt/c/Users/micahw/hairclip'
H = REPO + '/lean/CWFlow/Hairclip/'
SRC = {k: H + v for k, v in dict(Spec='LemmaU/Spec.lean', NumUHair='LemmaU/NumUHair.lean', Sweeps='LemmaU/NumUHairSweeps.lean',
                                 NumUOuter='LemmaU/NumUOuter.lean', HairConsts='Glue/HairConsts.lean', SAConsts='SA/Consts.lean',
                                 Defs2Far='Defs2Far.lean', HandOff='HandOff.lean').items()}
SRCSHA = {k: sha(p) for k, p in SRC.items()}
SPEC_PATCHED = 'aeded4f60d1cf777aeb4dea42ce145c6e4b2a5a0e4efea771c6dbb18ee2f0823'
assert SRCSHA['Spec'] == SPEC_PATCHED, ('Spec.lean is not the patched version', SRCSHA['Spec'])
TXT = {k: open(p, encoding='utf-8').read() for k, p in SRC.items()}
E = json.load(open(ARGS.export)); EXSHA = sha(ARGS.export)

ROWS = []
def row(id_, what, ok, val=None, bound=None, d='up', note=''):
    r = dict(id=id_, what=what, status='PASS' if ok else 'FAIL', note=note)
    if val is not None: r['value'] = float(val)
    if bound is not None:
        r['bound'] = float(bound)
        if val is not None and val > 0 and bound > 0:
            r['room'] = float(bound / val) if d == 'up' else float(val / bound)
    ROWS.append(r); return ok

NUM = r'[0-9]+(?:\.[0-9]+)?(?:e-?[0-9]+)?'
# ---------------------------------------------------------------- (A) parse
def match_def(txt, name):
    """`def name : ℕ → ℝ` with `| i => lit` lines, or `def name : ℝ := lit`"""
    m = re.search(r'^def %s : ℝ := (%s)\s*$' % (re.escape(name), NUM), txt, re.M)
    if m: return Q(m.group(1))
    m = re.search(r'^def %s : ℕ → ℝ\n((?:  \| .*\n)+)' % re.escape(name), txt, re.M)
    assert m, name
    out = []
    for ln in m.group(1).splitlines():
        mm = re.match(r'  \| ([0-9_]+) => (%s)\s*$' % NUM, ln); assert mm, ln; out.append(Q(mm.group(2)))
    return out

LF = {}  # Lean literal per export field name (fmpq), plus direction
for m in re.finditer(r'^  ([A-Za-z0-9_]+) : Q\.\1 ≤ (%s)\s*$' % NUM, TXT['NumUHair'], re.M): LF[m.group(1)] = ('up', Q(m.group(2)))
for m in re.finditer(r'^  ([A-Za-z0-9_]+) : (%s) ≤ Q\.\1\s*$' % NUM, TXT['NumUHair'], re.M): LF[m.group(1)] = ('lo', Q(m.group(2)))
for m in re.finditer(r'^  ST_([A-Za-z]+) : SweepTail .* uYN (%s)\s*$' % NUM, TXT['NumUHair'], re.M): LF['ST_' + m.group(1)] = ('up', Q(m.group(2)))
LDER = {m.group(1): Q(m.group(2)) for m in re.finditer(r'^def lit_([A-Za-z0-9_]+) : ℝ := (%s)\s*$' % NUM, TXT['NumUHair'], re.M)}
mz = re.search(r'^def zone3Pad : List ℝ := \[(.*)\]', TXT['NumUHair'], re.M); ZPAD = [Q(x.strip()) for x in mz.group(1).split(',')]
# hairK
def hk(field):
    m = re.search(r'  %s := fun [jk] => match [jk] with\n((?:    \| .*\n)+)' % field, TXT['HairConsts']); assert m, field
    return [Q(re.match(r'    \| (?:[0-9_]+) => (%s)\s*$' % NUM, ln).group(1)) for ln in m.group(1).splitlines()]
LEANC = dict(Eh=hk('Eh'), Bh=hk('Bh'), C0=hk('C0'), C1=hk('C1'), BhFine=match_def(TXT['Spec'], 'BhFine'),
             abar=match_def(TXT['SAConsts'], 'abar'), betabar=match_def(TXT['SAConsts'], 'betabar'), g=match_def(TXT['Defs2Far'], 'gU'),
             H2=match_def(TXT['HandOff'], 'H2thr'), H3=match_def(TXT['HandOff'], 'H3thr'))
LEANC['H3'] = LEANC['H3'] + [LEANC['H3'][-1]]          # H3thr: | 0 => 2e-7 | _ => 1e-5
GHATU = {}
m = re.search(r'^def GhatU : ℕ → ℕ → ℝ\n((?:  \| .*\n)+)', TXT['Spec'], re.M)
for ln in m.group(1).splitlines():
    mm = re.match(r'  \| (\S+), (\S+) => (%s)\s*$' % NUM, ln); GHATU[(mm.group(1), mm.group(2))] = Q(mm.group(3))
def ghatU(j, k):
    for (a, b), v in GHATU.items():
        if (a == '_' or int(a) == j) and (b == '_' or int(b) == k): return v
Z1R_spec = match_def(TXT['Spec'], 'Z1R')
# sweeps
def lean_list(name):
    m = re.search(r'^def %s : List ℝ := \[(.*?)\]' % name, TXT['Sweeps'], re.M | re.S); assert m, name
    return [Q(x.strip()) for x in m.group(1).split(',') if x.strip()]
GRID = lean_list('uGrid'); SWL = {k: lean_list('SWlist_' + k) for k in ('inn', 'E', 'X', 'rs')}
YN = match_def(TXT['Sweeps'], 'uYN')
# NumUOuter: the outer literals live in NumUHair (outer_j); NumUOuter carries the kernel fields. Record the Delta bounds that
# QOuterDelta proves (DeltaOTrue_j_le) and check they are the NumUHair outer literals.
QOD = open(H + 'LemmaU/QOuterDelta.lean', encoding='utf-8').read(); SRCSHA['QOuterDelta'] = sha(H + 'LemmaU/QOuterDelta.lean')
DELTA_LE = {}
for m in re.finditer(r'theorem DeltaOTrue_([012])_le[^\n]*\n(?:.*\n){0,3}?.*DeltaOTrue \1 N bz z1 ≤ (%s)' % NUM, QOD):
    DELTA_LE[int(m.group(1))] = Q(m.group(2))

# ---------------------------------------------------------------- (B) cross-checks vs export
FL = E['fields']; nmis = []; nbad = []; LF_D = {}
for nm, f in FL.items():
    if nm not in LF:
        if nm in LDER: LF_D[nm] = ('up', LDER[nm])          # derived literal: a Lean `def lit_<nm>`
        else: nmis.append(nm); continue
    d, q = LF[nm] if nm in LF else LF_D[nm]
    if d != f['dir'] or q != Q(f['lit']): nbad.append(nm); continue
    enc = arb(f['arb_ball'])
    if (d == 'up' and not bool(arb(enc.upper()) <= A(q))) or (d == 'lo' and not bool(arb(enc.lower()) >= A(q))): nbad.append(nm)
row('LIT.fields', '%d export fields (%d NumUHair fields + %d derived `def lit_*`): Lean literal present, same direction, == export lit exactly, certified ball on the right side'
    % (len(FL), len(FL) - len(LF_D), len(LF_D)), not nmis and not nbad, note='missing %s; mismatched %s; derived %s' % (nmis[:10], nbad[:10], sorted(LF_D)))
extra = sorted(set(LF) - set(FL)); row('LIT.extra', 'NumUHair has no literal field outside the export', not extra, note=str(extra[:10]))
LC = E['lean_constants']; badc = []
for k in ('Eh', 'Bh', 'C0', 'C1', 'BhFine', 'H2', 'H3'):
    if [Q(x) for x in LC[k]] != LEANC[k]: badc.append(k)
for k in ('abar', 'betabar', 'g'):
    if Q(LC[k]) != LEANC[k]: badc.append(k)
row('LIT.leanconst', 'Lean constants (hairK Eh/Bh/C0/C1, Spec BhFine, SA abar/betabar, gU, H2thr, H3thr) == export lean_constants', not badc, note=str(badc))
L = {nm: v[1] for nm, v in LF.items()}
# derived literals
for j in range(3):
    for k in range(j + 1):
        row('LIT.Ghat_%d%d' % (j, k), 'Spec.GhatU %d %d == NumUHair.lit_Ghat_%d%d (== export field lit)' % (j, k, j, k),
            ghatU(j, k) == LDER['Ghat_%d%d' % (j, k)] == Q(FL['Ghat_%d%d' % (j, k)]['lit']))
SUPL = {0: Q(11, 100), 1: Q(267, 500)}; Kq = {j: {} for j in range(3)}; CUB = {}
for nm in L:
    if nm.startswith('Kraw_'): Kq[int(nm[5])][int(nm[6])] = L[nm]
for fo in E['notes']['K_fold']:
    j = fo['level']; nm = 'Kz_%d_%s' % (j, ''.join(str(x) for x in fo['cls'])); w = L[nm]
    for x in fo['sups']: w = w * SUPL[x]
    if isinstance(fo['into'], str):
        kk = tuple(int(c) for c in fo['into'].strip('cubic()').replace(' ', '').split(',')); CUB[kk] = CUB.get(kk, fmpq(0)) + w
    else:
        a_, b_ = fo['into']
        if a_ == b_: Kq[j][a_] = Kq[j].get(a_, fmpq(0)) + w
        else: Kq[j][a_] = Kq[j].get(a_, fmpq(0)) + w / 2; Kq[j][b_] = Kq[j].get(b_, fmpq(0)) + w / 2
KKEYS = sorted(k[2:] for k in LDER if k.startswith('K_'))
row('LIT.Kkeys', 'lit_K_jk keys == fold keys', sorted('%d%d' % (j, k) for j in Kq for k in Kq[j]) == KKEYS, note=str(KKEYS))
for j in range(3):
    for k, v in Kq[j].items():
        row('LIT.K_%d%d' % (j, k), 'Kraw + folded Kz (Lean literals, exact) <= lit_K_%d%d' % (j, k), v <= LDER['K_%d%d' % (j, k)], v, LDER['K_%d%d' % (j, k)])
row('LIT.c223', '(2,2,3) class <= lit_c223', CUB.get((2, 2, 3), fmpq(0)) <= LDER['c223'], CUB.get((2, 2, 3), fmpq(0)), LDER['c223'])
c33v = L['W33'] * L['C_eta'] / 3 + CUB.get((2, 2, 2), fmpq(0)) if 'W33' in L else LDER['W33'] * L['C_eta'] / 3 + CUB.get((2, 2, 2), fmpq(0))
row('LIT.c33', 'lit_W33 C_eta/3 + (2,2,2) class <= lit_c33', c33v <= LDER['c33'], c33v, LDER['c33'])
for nm in ('footw_1', 'footw_2', 'W33', 'c33', 'c223'):
    if nm in FL: row('LIT.der.' + nm, 'lit_%s == export field lit' % nm, LDER[nm] == Q(FL[nm]['lit']))
row('LIT.outer', 'QOuterDelta DeltaOTrue_j_le bounds == NumUHair outer_j literals (j = 0,1,2)',
    len(DELTA_LE) == 3 and all(DELTA_LE[j] == L['outer_%d' % j] for j in range(3)), note=str({j: str(v) for j, v in DELTA_LE.items()}))
row('LIT.zone3pad', 'NumUHair.zone3Pad[7] == Spec.Z1R == export zone3_pad Z1R', ZPAD[7] == Z1R_spec == Q(E['zone3_pad']['Z1R']))

# ---------------------------------------------------------------- (C) sweeps
Ex = E['sweeps']
row('SW.grid', 'Lean uGrid == export grid (%d points), strictly increasing, first 56, last uYN, contains the 18 y_c' % len(GRID),
    GRID == [Q(x) for x in Ex['grid']] and all(GRID[i] < GRID[i + 1] for i in range(len(GRID) - 1)) and GRID[0] == 56 and GRID[-1] == YN
    and all(y in GRID for y in SW.YC_LIST))
for k in SWL:
    v = SWL[k]; inc = sum(1 for i in range(len(v) - 1) if v[i + 1] > v[i])
    row('SW.list.' + k, 'SWlist_%s: %d values == export, all >= 0, nonincreasing (increases: %d)' % (k, len(v), inc),
        v == [Q(x) for x in Ex['G'][k]] and len(v) == len(GRID) - 1 and all(x >= 0 for x in v) and inc == 0)
    row('SW.tail.' + k, 'ST_%s Lean literal == export T' % k, L['ST_' + k] == Q(Ex['T'][k]))
cm_q = Q(1, 4) - LEANC['abar']
SWE = SW.sweep_values(GRID, SWL, {k: L['ST_' + k] for k in SWL}, cm_q)
SWD = {str(yc).replace('/', 'o'): dict(Sigma_in=d['inn'], Sigma_E=d['E'], Sigma_X=d['X'], Sigma_rs2=d['rs'], S_X=d['S_X']) for yc, d in SWE.items()}
okp = all(SWD[a][k] <= Q(x) <= SWD[a][k] * (1 + Q(1, 10 ** 14)) for a, d in Ex['per_yc_closed'].items() for k, x in d.items())
row('SW.closed', 'closed sums from the Lean lists reproduce the export per-y_c values (outward, to 1e-14)', okp)
YCQ = {str(yc).replace('/', 'o'): yc for yc in SW.YC_LIST}

# ---------------------------------------------------------------- (D) Phi
ABAR = LEANC['abar']; UMAX = Q(9, 100)
def Phi_exact(yc, sqf):
    t1 = ABAR * Q('1.0246') * UMAX / yc * sqf(L['D28phi28'] * L['int_W_em2s'])
    return [(t1 + L['cprime_%d' % j] * UMAX * L['exp_0p6'] * sqf(L['D28phi28']) / (4 * Q(28 ** 4)) * (Q(28) / yc) ** 2) / cm_q for j in range(3)]
PHI = {k: Phi_exact(yc, UX.sq_up) for k, yc in YCQ.items()}

# ---------------------------------------------------------------- (E) frozen closure on Lean literals
F = dict(Gam1=L['Gamma1_Theta'], D28p=L['D28phi28'], phi28=L['phi28'], ell_lo=L['ell1_lo'], L_max=L['L_max'], Lmax=L['L_max'], R=L['R_ratio'],
         c33=LDER['c33'], c223=LDER['c223'], GH=[[LDER['Ghat_%d%d' % (j, k)] for k in range(j + 1)] for j in range(3)],
         K={j: {k: LDER['K_%d%d' % (j, k)] for k in Kq[j]} for j in range(3)}, footw=[fmpq(0), LDER['footw_1'], LDER['footw_2']],
         outer=[L['outer_%d' % j] for j in range(3)], CAD=L['CA_D'], qD=L['qD'], Din=[L['Delta_in_%d' % j] for j in range(3)],
         deltaU=[L['deltaU_%d' % j] for j in range(3)])
CELLS = [dict(name=c['name'], sw=c['sw'], c2=L['c2_' + c['name']], c3=L['c3_' + c['name']], ufine=c['ufine'], zoneI_II=c['zoneI_II'],
              a=Q(c['a']), b=Q(c['b'])) for c in E['cells']]
row('CELLS', '18 present cells, contiguous [56, 253], U-fine cells exactly [150,159] and [159,168.67]',
    len(CELLS) == 18 and CELLS[0]['a'] == 56 and CELLS[-1]['b'] == 253 and all(CELLS[i]['b'] == CELLS[i + 1]['a'] for i in range(17))
    and [(c['a'], c['b']) for c in CELLS if c['ufine']] == [(Q(150), Q(159)), (Q(159), Q(16867, 100))]
    and all(c['sw'] == str(c['a']).replace('/', 'o') for c in CELLS))
UX.NODES.clear()
RC = UX.closure(F, LEANC, CELLS, SWD, PHI, 'gpu', record=True)
BUD = E['notes']['budget']
for j in range(3):
    b = BUD[str(j)]; ntop = sum(b['columns'].values()); e_ = Q(b['eps']); used = Q(3, 2) + ntop * Q(2, 25) * (1 - e_) + Q(b['reserve'])
    UX.node('gpu|level-%d budget 3/2 + %d (2/25)(1-%s) + %s <= 2' % (j, ntop, b['eps'], b['reserve']), used, Q(2))
    if j == 2: UX.node('gpu|level-2 budget reserve 2 - used >= 1/25', 2 - used, Q(1, 25), d='lo')
NODES_E = list(UX.NODES)

# ---------------------------------------------------------------- (F) named-witness transcription (generator data model)
def dec_up_n(x, n):
    """smallest n-significant-digit decimal r with r >= x (x fmpq > 0), exact integer arithmetic"""
    x = Q(x); p, q = int(x.p), int(x.q); assert p > 0
    e = len(str(p // q)) - 1 if p >= q else -len(str(q // p))       # 10^e <= x < 10^(e+2) roughly
    while Q(10) ** e > x if e >= 0 else Q(1, 10 ** (-e)) > x: e -= 1
    while (Q(10) ** (e + 1) if e + 1 >= 0 else Q(1, 10 ** (-(e + 1)))) <= x: e += 1
    s = e - (n - 1)                                                   # unit 10^s
    if s >= 0: m = -((-p) // (q * 10 ** s)); return Q(m) * Q(10) ** s
    m = -((-p * 10 ** (-s)) // q); return Q(m, 10 ** (-s))
def sqU(n):
    def f(x):
        if x == 0: return fmpq(0)
        r = UX.dec_up(A(x).sqrt(), n)
        assert r * r >= x; return r
    return f
def sqL(n):
    def f(x):
        r = UX.dec_lo(A(x).sqrt(), n); assert r > 0 and r * r <= x; return r
    return f

def closure_named(F, LC, cells, swd, phi, nd=18, cell_round=None):
    """UX:61-137 with named witnesses. cell_round: None or n -> cell data (Sigma_*, S_X, Phi) rounded up to n digits first"""
    sq, sl = sqU(nd), sqL(nd)
    p = Q('1.0246'); abar = LC['abar']; bbar = abar; g = LC['g']; KB = Q(1, 1000); LN2lo = Q('0.6931471803'); eps28 = Q(1, 28 ** 4)
    EH, C0, C1, Bh, H2, H3 = LC['Eh'], LC['C0'], LC['C1'], LC['Bh'], LC['H2'], LC['H3']
    cminus = Q(1, 4) - abar; cplus_b = Q(1, 4) + abar + bbar / 28; GH, K, D28p, dU = F['GH'], F['K'], F['D28p'], F['deltaU']
    W = {}                                           # global witnesses: name -> (radicand, r)
    def w(name, x, lo=False):
        r = sl(x) if lo else sq(x); W[name] = (x, r, 'lo' if lo else 'up'); return r
    Ek = [EH[j] + dU[j] + 2 * w('Ek%d' % j, EH[j] * dU[j]) for j in range(3)]
    surp = [(1 - 4 * abar) * g - GH[k][k] * D28p for k in range(3)]
    C1b = F['Gam1'] + 1; bden = cminus * KB - bbar * (C1b + KB / 28)
    rln2 = w('sqrt_ln2_lo', LN2lo, lo=True); rt2 = w('sqrt2', Q(2))
    G = dict(Ek=Ek, surp=surp, bden=bden, cplus_b=cplus_b, cminus=cminus, rln2=rln2, rt2=rt2)
    late_launch = [EH[j] * F['CAD'] + F['Din'][j] + 2 * w('late%d' % j, F['CAD'] * EH[j] * F['Din'][j]) + F['qD'] * 2 * Bh[j] for j in range(3)]
    rnd = (lambda x: dec_up_n(x, cell_round) if x > 0 else x) if cell_round else (lambda x: x)
    out = {}
    def centre(name, s0, launch, Ph0):
        s = {k: rnd(v) for k, v in s0.items()}; Ph = [rnd(x) for x in Ph0]; CW = {}
        def cw(nm, x):
            r = sq(x); CW[nm] = (x, r); return r
        J = eps28 * s['Sigma_E']; Dk = [s['S_X'] * C0[k] + C1[k] * s['Sigma_X'] for k in range(2)]
        x2a = J * Ek[2]; a_ = J * p ** 4 * dU[0]; x2b = Dk[0] + a_ + 2 * cw('x2b', Dk[0] * a_)
        X2 = min(x2a, x2b); b_ = J * p ** 6 * dU[0]; X3 = Dk[1] + b_ + 2 * cw('X3', Dk[1] * b_)
        X = {1: J * Ek[1], 2: X2, 3: X3}
        JF = J * Ek[2]; JG = 2 * (X3 + F['Lmax'] ** 2 * JF / 4); P2 = 2 * F['R'] * D28p * Ek[2]
        rP2 = cw('P2', P2); q34 = cw('q34b', cw('q34a', JF ** 3 * JG))
        S33 = F['c33'] * rP2 * (JF / rln2 + rt2 * q34)
        T223 = F['c223'] * cw('T1', P2 * (JF / LN2lo + 2 * cw('JFJG', JF * JG))) * cw('sX3', X3)
        B, parts = [], []
        for j in range(3):
            d = dict(launch=launch[j], inflow=cplus_b * s['Sigma_in'] * Ek[j],
                     rampE=sum((K[j][k] * J * Ek[k] for k in K[j] if k <= j), fmpq(0)),
                     rampX=sum((K[j][k] * X[k] for k in K[j] if k > j), fmpq(0)),
                     rs=s['Sigma_rs2'] * Ek[2] if j == 2 else fmpq(0), foot=F['footw'][j] * JF if j >= 1 else fmpq(0),
                     S33=S33 if j == 2 else fmpq(0), T223=T223 if j == 2 else fmpq(0),
                     coupling=sum((GH[j][k] * (J * Ek[k] + D28p * B[k] / surp[k]) for k in range(j)), fmpq(0)),
                     b=bbar * B[1] / bden if j == 2 else fmpq(0), outer=F['outer'][j])
            tot = sum(d.values(), fmpq(0)); r = cw('tot%d' % j, tot); B.append((r + Ph[j]) ** 2); parts.append(d)
        return dict(B=B, parts=parts, W=CW, X2branch='a' if x2a <= x2b else 'b', data=s, Phi=Ph, launch=launch)
    out['late'] = centre('late', swd['56'], late_launch, phi['56'])
    for c in cells:
        out[c['name']] = centre(c['name'], swd[c['sw']], [c['c2'] * H2[j] + c['c3'] * H3[j] for j in range(3)], phi[c['sw']])
    return out, W, G

NAMED, WG, GG = closure_named(F, LEANC, CELLS, SWD, PHI)
same = all(NAMED[n]['B'][j] == RC['out'][n][0][j] for n in NAMED for j in range(3))
row('XCHK.named', 'named-witness transcription == frozen u_exact.closure, B_j exactly (19 cells x 3 levels)', same)

# rooms table
def rooms(out, LC):
    T = {}
    for n, v in out.items():
        T[n] = dict(K2=[LC['Bh'][j] / v['B'][j] for j in range(3)])
        c = next((c for c in CELLS if c['name'] == n), None)
        if c and c['ufine']: T[n]['ufine'] = [LC['BhFine'][j] / v['B'][j] for j in range(3)]
    return T
def minroom(T, key):
    best = None
    for n, d in T.items():
        if key in d:
            for j in range(3):
                if best is None or d[key][j] < best[0]: best = (d[key][j], n, j)
    return best
def minroom_lvl(T, key, j):
    return min((d[key][j], n) for n, d in T.items() if key in d)
R0 = rooms(NAMED, LEANC)
for n, d in R0.items():
    for j in range(3):
        row('K2.%s.%d' % (n, j), 'centreB %d (%s) <= Bh_%d' % (j, n, j), d['K2'][j] >= 1, NAMED[n]['B'][j], LEANC['Bh'][j])
        if 'ufine' in d: row('UF.%s.%d' % (n, j), 'centreB %d (%s) <= BhFine_%d' % (j, n, j), d['ufine'][j] >= 1, NAMED[n]['B'][j], LEANC['BhFine'][j])

# ---------------------------------------------------------------- (G) cellLit rounding + witness digits
VAR = {}
for nd in (18, 17, 16, 15, 14):
    o, _, _ = closure_named(F, LEANC, CELLS, SWD, PHI if nd == 18 else {k: Phi_exact(yc, sqU(nd)) for k, yc in YCQ.items()}, nd=nd)
    T = rooms(o, LEANC); VAR['wit%d' % nd] = dict(K2=[minroom_lvl(T, 'K2', j) for j in range(3)], ufine=[minroom_lvl(T, 'ufine', j) for j in range(3)])
for cr in (15, 12, 9):
    o, _, _ = closure_named(F, LEANC, CELLS, SWD, PHI, nd=18, cell_round=cr)
    T = rooms(o, LEANC); VAR['cell%d' % cr] = dict(K2=[minroom_lvl(T, 'K2', j) for j in range(3)], ufine=[minroom_lvl(T, 'ufine', j) for j in range(3)])
OK15 = all(r[0] >= 1 for k in ('wit15', 'cell15') for key in ('K2', 'ufine') for r in VAR[k][key])
row('VAR.15', 'all (K2)/U-fine nodes still close with 15-digit witnesses, and with cell data rounded up to 15 digits', OK15)
# the generator route: cell data at 15 digits + witnesses at 18 digits must close (that is what PUArith will state)
OCL, WCL, _ = closure_named(F, LEANC, CELLS, SWD, PHI, nd=18, cell_round=15)
RCL = rooms(OCL, LEANC)
for n, d in RCL.items():
    for j in range(3):
        row('GEN.K2.%s.%d' % (n, j), 'cellLit route: centreB %d (cellLit %s) <= Bh_%d' % (j, n, j), d['K2'][j] >= 1, OCL[n]['B'][j], LEANC['Bh'][j])
        if 'ufine' in d: row('GEN.UF.%s.%d' % (n, j), 'cellLit route: centreB %d (cellLit %s) <= BhFine_%d' % (j, n, j), d['ufine'][j] >= 1, OCL[n]['B'][j], LEANC['BhFine'][j])
# data model for the generator
def qs(x): return str(x)
CELLJ = dict(globals=dict(Ek=[qs(x) for x in GG['Ek']], surp=[qs(x) for x in GG['surp']], bden=qs(GG['bden']),
                          witnesses={k: dict(radicand=qs(v[0]), r=qs(v[1]), dir=v[2]) for k, v in WCL.items()}),
             cells={n: dict(data={k: qs(x) for k, x in v['data'].items()}, Phi=[qs(x) for x in v['Phi']], launch=[qs(x) for x in v['launch']],
                            X2branch=v['X2branch'], B=[qs(x) for x in v['B']], B_float=[float(x) for x in v['B']],
                            witnesses={k: dict(radicand=qs(a), r=qs(b)) for k, (a, b) in v['W'].items()},
                            room_K2=[float(x) for x in RCL[n]['K2']], room_ufine=[float(x) for x in RCL[n].get('ufine', [])]) for n, v in OCL.items()})
# inputs (Lean literals) for the PUArith generator; exact closed sums as 25-digit upper decimals (for @cert tags)
CELLJ['inputs'] = dict(
    LEANC={k: ([qs(x) for x in v] if isinstance(v, list) else qs(v)) for k, v in LEANC.items()},
    F=dict(Gam1=qs(F['Gam1']), D28p=qs(F['D28p']), phi28=qs(F['phi28']), Lmax=qs(F['Lmax']), R=qs(F['R']), c33=qs(F['c33']),
           c223=qs(F['c223']), GH={'%d%d' % (j, k): qs(F['GH'][j][k]) for j in range(3) for k in range(j + 1)},
           K={'%d%d' % (j, k): qs(v) for j in F['K'] for k, v in F['K'][j].items()}, footw=[qs(x) for x in F['footw']],
           outer=[qs(x) for x in F['outer']], CAD=qs(F['CAD']), qD=qs(F['qD']), Din=[qs(x) for x in F['Din']],
           deltaU=[qs(x) for x in F['deltaU']], intW=qs(L['int_W_em2s']), exp06=qs(L['exp_0p6']),
           cprime=[qs(L['cprime_%d' % j]) for j in range(3)]),
    cells=[dict(name=c['name'], sw=c['sw'], yc=qs(YCQ[c['sw']]), c2=qs(c['c2']), c3=qs(c['c3']), ufine=c['ufine']) for c in CELLS],
    sweep_exact_up25={k: {kk: qs(dec_up_n(v, 25)) for kk, v in d.items()} for k, d in SWD.items()},
    Phi_exact_up25={k: [qs(dec_up_n(v, 25)) for v in vv] for k, vv in PHI.items()})
# fails
fails = [r['id'] for r in ROWS if r['status'] == 'FAIL'] + [n['name'] for n in NODES_E if n.get('ok') is False]
OUT = dict(what='G-PU gate: Prop. U per-cell closure in exact rationals from the Lean literals', rows=ROWS, nodes=NODES_E,
           rooms_exact={n: {k: [float(x) for x in v] for k, v in d.items()} for n, d in R0.items()},
           rooms_cellLit15={n: {k: [float(x) for x in v] for k, v in d.items()} for n, d in RCL.items()},
           min_K2=[(float(minroom_lvl(R0, 'K2', j)[0]), minroom_lvl(R0, 'K2', j)[1]) for j in range(3)],
           min_ufine=[(float(minroom_lvl(R0, 'ufine', j)[0]), minroom_lvl(R0, 'ufine', j)[1]) for j in range(3)],
           min_K2_cellLit15=[(float(minroom_lvl(RCL, 'K2', j)[0]), minroom_lvl(RCL, 'K2', j)[1]) for j in range(3)],
           min_ufine_cellLit15=[(float(minroom_lvl(RCL, 'ufine', j)[0]), minroom_lvl(RCL, 'ufine', j)[1]) for j in range(3)],
           variants={k: {kk: [(float(a), b) for a, b in vv] for kk, vv in v.items()} for k, v in VAR.items()},
           X2branch={n: v['X2branch'] for n, v in NAMED.items()}, babs=float(RC['babs']),
           kill=dict(failures=fails, verdict='PASS' if not fails else 'KILL'),
           args=dict(argv=sys.argv, python=sys.version.split()[0], flint=__import__('flint').__version__, prec=ctx.prec,
                     export=dict(path=ARGS.export, sha256=EXSHA), lean_sources={k: dict(path=SRC.get(k, H + 'LemmaU/QOuterDelta.lean'), sha256=v) for k, v in SRCSHA.items()},
                     frozen=FROZEN, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED',)}))
tmp = ARGS.out + '.tmp'; json.dump(OUT, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, ARGS.out)
cj = ARGS.out.replace('.json', '_cells.json'); json.dump(CELLJ, open(cj + '.tmp', 'w'), indent=1, sort_keys=True); os.replace(cj + '.tmp', cj)
print('G-PU: verdict %s; fails %s' % (OUT['kill']['verdict'], fails[:12]))
print('min K2 rooms', OUT['min_K2']); print('min U-fine rooms', OUT['min_ufine'])
print('cellLit15: K2', OUT['min_K2_cellLit15'], 'ufine', OUT['min_ufine_cellLit15'])
for k, v in OUT['variants'].items(): print(k, v)
