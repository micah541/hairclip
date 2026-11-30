#!/usr/bin/env python3
"""d1_replay_v3 (step3nl_v4c_d1export): copy of CONV_FIX2/replay/d1_replay_v2.py (bcc094c5...) whose 77 Num fields are REPLACED by the
certified literals of out/d1_export.json (sup_lit for F1, field() for F2-F7); everything else unchanged.  Writes only out/d1_tree_v3.json.

CONV_FIX2 v2 of WP23a_U0/tools/d1_replay.py (copy; the original is unchanged).  Changes (REVIEW_CONV R-1, R-2; Lean
ConvTrue.conv_true_unif, ConvCore3.conv_core3):
  * F5 sliver G: the chain's assembly_arb.sliver_G() (domain y in [14, 16.25 - 2.2490776515], NOT a valid value of the Lean
    hypothesis) is replaced by G on the restricted Lean domain sigma in [14 - eR, 16.25 - X0lo] for every chart shift
    c >= X0lo = 2.2490776505 (true reading, c = -sigma_tip >= tipLo):  G = sliver_G_dom(vmax(eR), ymax) with the verbatim cell
    arithmetic of step4/p2/v38/f12_sliver_v38.py (reimplemented here; that script runs its stage on import), eR the Lean literal
    (SA/Consts.lean).  Regression: the same code with f12's e_need reproduces the pinned f12_sliver.json F1.G_needed exactly
    (manifest_v38 stage 20 pin asserted); the field is max(G_needed(f12), G(eR)) (they differ only by eR - e_need ~ 7e-26).
  * mixed-shift factor: RHO = (1 + rhoR)(1 + 4.8e-12) (TR.kapMix; worst case of TR.mixK over the tip enclosure).
  Everything else is the v1 replay.  Writes only into CONV_FIX2/replay/out/.

WP-23a unit U0 / gate G0 (levels 0, 1): Python replay of the (A) chain's (D1) tree in the shape the Lean proof will use.

Read-only on the chain (imports C/t2_A/rigor/*.py and C/r3/r3_forcing.py unmodified; reads their out/*.json); writes only into
/home/claude/s1spec/writeup/lean_wp/WP23a_U0/out/.  No certified export stage is created (DESIGN_D1 §3.1 d1_export is NOT run).

Model of the Lean tree (DESIGN_D1 §0.2, §3.3):
  * leaves = the certified sup fields (F1 Fa/Fb, F2 ramp tables + infl/frm, F4 outer sups, F5 sliver G, F6 forcing, HF) and the
    existing SA/Consts.lean input literals (parsed from the Lean source).  Fields are evaluated at arb prec 200 with the chain's own
    cell machinery and then replaced by a 14-significant-digit decimal rounded OUTWARD (relative excess <= 1e-13).
  * ramp / outer sup fields are sups of sum_i c_i |D_i(t)| w(t) with Lean's derived coefficients c_i^L; the replay computes c_i^L,
    compares with the chain's c_i (both arb), and takes field^L = lit_up(chain table * (1 + delta)) (or (1 + delta)^2 for the
    squared Young tables), delta = max_i c_i^L.upper/c_i.upper - 1 (all c_i >= 0, so f^L <= (1+delta) f pointwise).
    This is what d1_export would certify directly (§3.1); here it is derived from the chain's certificate.
  * every derived node is computed with arb at prec 45 (outward, <= 2^-44 = 5.7e-14 relative per operation), which over-models Lean
    (exact rational arithmetic between literal nodes); named nodes are additionally replaced by outward 14-digit literals.
  * irrationals: ln 2 = Mathlib ball [0.6931471803, 0.6931471808] (Real.log_two_gt_d9 / lt_d9), pi = [3.141592, 3.141593]
    (Real.pi_gt_d6 / pi_lt_d6); other logs only through 1 - 1/x <= log x <= x - 1 (crude zones).
  * Ytilde values Yc, plateau1, plateau_O are the chain's dyadic points rounded up to 14 digits (they enter kappa^o and Ghat; the
    replay asserts Lean's coefficients stay below them).
Root checks (exact): gp_j^L.lower >= SAlit.gp_j, and F2, Dsrc, Ds, G10, kappa^o <= SAlit literals; retained >= rExp; D_window_const <= D.
Crude zone route (§2.5) evaluated separately; chain items R-6 (m-pattern, bc float) asserted.

Run (one process, nice 19, < 800 MB):
  cd /home/claude/s1spec/writeup/lean_wp/WP23a_U0 && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/d1_replay.py [--out out/d1_tree.json])
"""
import os, sys, json, math, re, hashlib, copy, argparse, platform, resource
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_d1export'
CH = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain'
C = CH + '/t2_A'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA'
ap = argparse.ArgumentParser(); ap.add_argument('--out', default=HERE + '/out/d1_tree_v3.json'); ap.add_argument('--export', default=HERE + '/out/d1_export.json')
ap.add_argument('--kapmix', default='48/10000000000000', help='v2: mixed-shift factor (TR.kapMix); 0 = diagnostic G-only run')
ap.add_argument('--ln2', default='d9', choices=['d9', 'd16'], help='d9: Mathlib Real.log_two_gt_d9/lt_d9 (width 5e-10); d16: a 16-digit enclosure (to be proved in Lean, R-5)')
CL = ap.parse_args()
EXP = json.load(open(CL.export))['fields']; SUBST = {}
sys.path.insert(0, C + '/rigor')
_argv = sys.argv
sys.argv = ['assembly_rep.py', '--hjw', C + '/out/hjw_rep.json', '--dprof', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json',
            '--chart', CH + '/n1/out/n1_chart_fin13v4c.json']
_cwd = os.getcwd()
import arlib as L                                     # noqa: E402
from arlib import WX, Q_, arb                          # noqa: E402
from flint import ctx                                  # noqa: E402  (A() below needs ctx)
import ramp_rep as RRM                                 # noqa: E402
import outer_L2 as OLM                                 # noqa: E402
import weights_t2 as WT                                # noqa: E402
import assembly_rep as AR                              # noqa: E402
os.chdir(_cwd); sys.argv = _argv
AS = AR.AS; R3 = AR.R3
assert L.CFG.VER == 'fin13v4c' and L.CFG.R3ON and L.CFG.R2ON

PREC_FIELD, PREC_TREE, SIG = 200, 45, 14
INPUTS = [C + '/out/weights_t2.json', C + '/out/ramp_rep.json', C + '/out/outer_L2.json', C + '/out/asm_design_N2ref.json',
          C + '/out/hjw_rep.json', C + '/out/A_interface.json', C + '/rigor/weights_t2.py', C + '/rigor/ramp_rep.py', C + '/rigor/outer_L2.py',
          C + '/rigor/assembly_rep.py', C + '/rigor/arlib.py', C + '/base_ibp/rigor/weights_exact.py', C + '/base_ibp/rigor/assembly_arb.py',
          C + '/base_ibp/rigor/tables_exact.pkl', CH + '/r3/r3_forcing.py', LEAN + '/Consts.lean', LEAN + '/Defs.lean',
          CH + '/n1/out/n1_chart_fin13v4c.json', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json']
F12J = '/home/claude/s1spec/step4/p2/out_v38/f12/f12_sliver.json'; F12PY = '/home/claude/s1spec/step4/p2/v38/f12_sliver_v38.py'
MANI = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
INPUTS += [CL.export, F12J, F12PY, MANI, '/home/claude/s1spec/writeup/lean_wp/WP23a_U0/tools/d1_replay.py',
           '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/ChartTrue.lean']

# ============================================================== literals
def fr_of(x):
    """exact Fraction of an exact arb point (upper/lower endpoints are exact)"""
    m, e = x.man_exp(); m, e = int(m), int(e)
    return Fr(m * 2**e) if e >= 0 else Fr(m, 2**(-e))
def A(q):
    """a rational literal as an arb ball of radius ~1e-60 (computed at prec 200 whatever the current precision)"""
    q = Fr(q); p = ctx.prec; ctx.prec = 200
    try: return arb(q.numerator) / arb(q.denominator)
    finally: ctx.prec = p
def le(x, y):
    """exact endpoint comparison x.upper <= y.lower (avoids the 30-bit radius rounding of a wide difference ball)"""
    return fr_of(x.upper()) <= fr_of(y.lower())
def _round(F, up, sig=SIG):
    if F == 0: return Fr(0)
    neg = F < 0; F = abs(F); up = up != neg
    e10 = _e10(F)
    sc = Fr(10)**(sig - 1 - e10); n = F * sc
    n = math.ceil(n) if up else math.floor(n)
    r = n / sc; return -r if neg else r
def lit_up(x): return _round(fr_of(x.upper()), True)
def lit_lo(x): return _round(fr_of(x.lower()), False)
def ball(lo, hi):
    lo, hi = A(lo), A(hi); return lo.union(hi)
def litz(x):
    """the two-sided literal enclosure [lit_lo, lit_up] (outward)"""
    return ball(lit_lo(x), lit_up(x))
def litu(x): return A(lit_up(x))
def _e10(F):
    e10 = math.floor(math.log10(F.numerator) - math.log10(F.denominator))
    while Fr(10)**e10 > F: e10 -= 1
    while Fr(10)**(e10 + 1) <= F: e10 += 1
    return e10
def dec(F):
    """exact decimal string of a literal Fraction with <= SIG significant digits (else p/q)"""
    F = Fr(F)
    if F == 0: return '0'
    e10 = _e10(abs(F)); n = abs(F) * Fr(10)**(SIG - 1 - e10)
    if n.denominator != 1: return '%d/%d' % (F.numerator, F.denominator)
    d = str(n.numerator); assert len(d) == SIG
    return '%s%s.%se%d' % ('-' if F < 0 else '', d[0], d[1:].rstrip('0') or '0', e10)
def rstr(x): return x.str(18, radius=True)
def fup(x): return float(x.upper())

NODES = {}; FIELDS = {}
def node(name, x, side='up', note=None):
    """register a named node and return its literal (outward) version"""
    if side == 'up': lv = lit_up(x); y = A(lv); ent = dict(side='up', lit=dec(lv))
    elif side == 'lo': lv = lit_lo(x); y = A(lv); ent = dict(side='lo', lit=dec(lv))
    else: lo, hi = lit_lo(x), lit_up(x); y = ball(lo, hi); ent = dict(side='two', lit=[dec(lo), dec(hi)])
    ent['raw'] = rstr(x)
    if note: ent['note'] = note
    NODES[name] = ent; return y
def field(name, x, src, side='up', extra=None):
    lv = lit_up(x) if side == 'up' else lit_lo(x)
    assert side == 'up' and name in EXP, ('field without a d1_export literal', name)
    SUBST[name] = dict(export_lit=EXP[name]['lit'], replay_own_lit=dec(lv)); lv = Fr(EXP[name]['lit']); y = A(lv)
    src = 'd1_export.json fields.%s (replay v2 own value %s)' % (name, dec(lit_up(x) if side == 'up' else lit_lo(x)))
    ent = dict(lit=dec(lv), raw=rstr(x), src=src, side=side)
    if extra: ent.update(extra)
    FIELDS[name] = ent; return y

# ============================================================== Lean input literals (SA/Consts.lean)
LC = {}
for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+\-]+)\s*$', open(LEAN + '/Consts.lean').read(), re.M):
    LC[m.group(1)] = Fr(m.group(2))
for k in ('gp0', 'gp1', 'F2_0', 'F2_1', 'Dsrc0', 'Dsrc1', 'Ds0', 'Ds1', 'G10', 'kap00', 'kap01', 'kap02', 'kap10', 'kap11', 'kap12',
          'J0', 'J1', 'J2', 'J4', 's0', 's1', 's2', 's4', 'kappaJ', 'peak', 'abar', 'betabar', 'c1W', 'chiR0', 'XR0', 'b22R', 'b32R',
          'b33R', 'db22R', 'epsR', 'rhoR', 'dW0', 'dWs0', 'chiC1'):
    assert k in LC, k
ALPHA1 = Fr(3, 20000); REXP = [Fr(1249, 1000), Fr(1249, 1000)]
LN2_LO, LN2_HI = (Fr('0.6931471803'), Fr('0.6931471808')) if CL.ln2 == 'd9' else (Fr('0.6931471805599453'), Fr('0.6931471805599454')); PI_LO, PI_HI = Fr('3.141592'), Fr('3.141593')
ctx.prec = PREC_FIELD
assert A(LN2_LO) < arb(2).log() < A(LN2_HI) and A(PI_LO) < arb.pi() < A(PI_HI)
LN2B = ball(LN2_LO, LN2_HI); PIB = ball(PI_LO, PI_HI)

# ============================================================== F1 fields: Fa_k, Fb_k (patched sup_rat_arb)
_orig_sup = WX.sup_rat_arb
_F1 = {}
def sup_lit(kind, k, M0q, N=600):
    key = (kind, k, Q_(M0q))
    if key not in _F1:
        p = ctx.prec; ctx.prec = PREC_FIELD
        try: v = _orig_sup(kind, k, Q_(M0q), N)
        finally: ctx.prec = p
        lv = lit_up(arb(v)); _bx = {Fr(11, 100): 'core', Fr(15, 100): 'seg', Fr(1, 2): 'O', Fr(1, 20): 'ramp'}.get(Fr(str(M0q)))
        nm = 'F1/%s/%s%d' % (_bx, kind, k) if _bx else None
        if nm in EXP:
            SUBST[nm] = dict(export_lit=EXP[nm]['lit'], replay_own_lit=dec(lv)); lv = Fr(EXP[nm]['lit'])
        _F1[key] = (v, A(lv), lv)
    return _F1[key][1]
F1_USED = set()
def at_eval_mode(mode, M0q, M1q, Uq):
    """chain mode: original sups, prec 200;  lean mode: literal F1 fields, prec 45"""
    if mode == 'chain':
        WX.sup_rat_arb = _orig_sup; p = ctx.prec; ctx.prec = PREC_FIELD
        try: return L.at_eval(Q_(M0q), Q_(M1q), Q_(Uq))
        finally: ctx.prec = p
    WX.sup_rat_arb = sup_lit
    try: return L.at_eval(Q_(M0q), Q_(M1q), Q_(Uq))
    finally: WX.sup_rat_arb = _orig_sup

def f1_needed(T, levels, orders_extra):
    """F1 symbols occurring in the At entries actually used at the given levels (+ extra (i,r) orders)"""
    Asym = L.asym(Q_(1, 20))[0]; used = set()
    for j in levels:
        for v in T[j].values():
            for (m, i, r) in v: used.add((i, r))
    used |= set(orders_extra); syms = set()
    for key in used:
        for lst in Asym[key].values():
            for c in lst: syms |= {str(s) for s in c.free_symbols}
    return sorted(used), sorted(syms)

# ============================================================== chain reference data
WRJ = L.load(C + '/out/weights_t2.json'); RRJ = L.load(C + '/out/ramp_rep.json')['res']; ORJ = L.load(C + '/out/outer_L2.json')
ASJ = L.load(C + '/out/asm_design_N2ref.json')['res']['tight']
T = WX.build_tables()
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); LOG.append(s); print(s, flush=True)

# ============================================================== chain item R-6 (a): m-pattern of Lemma A:lem:id (SA:150)
MPAT = {}
for j in (0, 1, 2):
    n = j + 2; bad = []
    for (a, b), mons in T[j].items():
        for (m, i, r) in mons:
            if m == 3 and (a, b) != (j, j + 1): bad.append(('m=3 off (j,j+1)', (a, b), (m, i, r)))
            if b == j + 1 and a < j and m > (1 if j == 2 else 2): bad.append(('(a,j+1) a<j', (a, b), (m, i, r)))
            if a == b == j + 1 and m > 2: bad.append(('top', (a, b), (m, i, r)))
    MPAT[str(j)] = dict(ok=not bad, bad=[str(x) for x in bad])
    assert not bad, ('m-pattern violated', j, bad)
say('R-6(a) m-pattern (m=3 only on (j,j+1); (a,j+1), a<j: m<=2 (lvl2: <=1); top (j+1,j+1): m<=2): asserted on tables_exact.pkl, levels 0,1,2:', MPAT)

# ============================================================== 1. weights replay (Lean mode, prec 45), levels 0, 1
ctx.prec = PREC_TREE
etap = A(Fr(15, 8)) / LN2B; M1r = A(Fr(52, 100))
HF = field('F4/HF', WRJ['outer_sups']['HF'], 'weights_t2.json outer_sups.HF (weights_t2.py:162-170, 1200 cells)')
WT.LN2 = LN2B; WT.PI = PIB                                # only used by Reg/alloc through etap (passed) and the zones below
ctx.prec = PREC_FIELD                                  # (Reg() runs the ORIGINAL sups: keep WX's sup cache at prec 200)
RC = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100')
RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
ctx.prec = PREC_TREE
for R_ in (RC, RS, RO):
    R_.At = at_eval_mode('lean', R_.M0q, R_.M1q, R_.Uq); R_.Ab = L.ab_honest(R_.At)
amin_c, amin_s, amin_o = RC.amin, RS.amin, RO.amin
amin_r = (1 + A(Fr(5, 100))**2)**-2
e28 = A(Fr(1, 28**4)); rtgt = A(Fr(5, 4)); dlo = A(Fr(1, 4))
def eps_(y): return y**-4
def chain_pt(x):                       # a chain dyadic point (exact double stored as arb), rounded up to 14 digits
    return A(lit_up(x))

W = {}                                  # Lean-mode weights per level
BCF = {}                                # chain item R-6 (b): bc float checks
for j in (0, 1):
    n = j + 2; CW = WRJ['levels'][str(j)]
    dC, dS, dO = RC.level(T, j), RS.level(T, j), RO.level(T, j)
    for d_, R_ in ((dC, RC), (dS, RS), (dO, RO)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
    CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
    YCc, uc, fw = WT.alloc(dC, CC, j, foot=(M1r, etap))
    YCc = {k: dC['YC'][k] + YCc[k] for k in range(n + 1)}; used_c = dC['used'] + uc
    bc_c = Fr(str(CW['core']['Bc']))                                  # chain rational (11/20, 9/20)
    ret_c = 2 - A(bc_c) - used_c / amin_c
    assert le(A(REXP[j]), ret_c), ('retained', j)
    Yc = chain_pt(CW['Ytilde']['Yc']); YSRC = {}
    if not le(YCc[j + 1], Yc):          # the ln 2 enclosure widens the foot part of YC[j+1] beyond the chain's 1e-12 cushion: Lean picks its own Yc
        Yc = A(lit_up(YCc[j + 1] * A(1 + Fr(1, 10**12)))); YSRC['Yc'] = 'lean (ln2 widening)'
    else: YSRC['Yc'] = 'chain point'
    node('w/%d/Yc' % j, Yc)
    Gc = WT.ghat(YCc, j, Yc, arb(0), arb(0), A(bc_c), amin_c)
    Gc = {k: node('w/%d/Ghat_core/%d' % (j, k), Gc[k]) for k in Gc}
    fw = node('w/%d/footw' % j, fw)
    YCs, us_, _ = WT.alloc(dS, CC, j, foot=(M1r, etap)); YCs = {k: dS['YC'][k] + YCs[k] for k in range(n + 1)}; used_s = dS['used'] + us_
    YCo, uo, _ = WT.alloc(dO, CO, j); YCo = {k: dO['YC'][k] + YCo[k] for k in range(n + 1)}; used_o = dO['used'] + uo
    ofoot = arb(0); Z1o = RO.M1
    for r, Wr in dO['L4'].items():
        mu = A(Fr(repr(float(((dO['YC'][r] + arb(1)) / (Z1o * Wr * Wr)).mid()))))
        YCo[r] += Z1o / 2 * mu * Wr * Wr; ofoot += Z1o / 2 * HF / mu
    assert dO['S33'] == 0
    ofoot = node('w/%d/outer_foot_N2' % j, ofoot)
    Yt1 = chain_pt(CW['Ytilde']['plateau1']); Yt2 = chain_pt(CW['Ytilde']['plateau_O'])
    if not (le(YCs[j + 1], Yt1) and le(Yc, Yt1)):
        Yt1 = A(lit_up(max(YCs[j + 1].upper(), Yc.upper()) * A(1 + Fr(1, 10**12)))); YSRC['plateau1'] = 'lean (ln2 widening)'
    else: YSRC['plateau1'] = 'chain point'
    YSRC['plateau_O'] = 'chain point (= chain fine sup of the [250,350] zone x(1+1e-12): needs a zone field, see zones)'
    assert le(Yt1, Yt2)
    node('w/%d/plateau1' % j, Yt1); node('w/%d/plateau_O' % j, Yt2); say('level %d Ytilde sources %s' % (j, YSRC))
    bc_s = Fr(str(CW['seg']['check']['bc'])); bc_o = Fr(str(CW['O']['Bc'])); bc_r = Fr(3, 2)
    rr = rtgt * amin_c; rreq_c = rr / amin_c; rreq_s = rr / amin_s
    avail_s = 2 - used_s / amin_s - rreq_s; avail_o = 2 - used_o / amin_o - dlo
    BCF['%d/seg' % j] = dict(chain_bc=str(bc_s), avail_lower=float(avail_s.lower()), ok=le(A(bc_s), avail_s))
    BCF['%d/O' % j] = dict(chain_bc=str(bc_o), avail_lower=float(avail_o.lower()), ok=le(A(bc_o), avail_o))
    say('bc check level %d: seg %s, O %s' % (j, BCF['%d/seg' % j], BCF['%d/O' % j]))
    # Lean's own rationals (R-6 b): 1e-6 grid strictly below the certified lower end of the available fraction
    if not BCF['%d/seg' % j]['ok']: bc_s = Fr(math.floor(fr_of(avail_s.lower()) * 10**6) - 1, 10**6)
    if not BCF['%d/O' % j]['ok']: bc_o = Fr(math.floor(fr_of(avail_o.lower()) * 10**6) - 1, 10**6)
    BCF['%d/seg' % j]['lean_bc'] = str(bc_s); BCF['%d/O' % j]['lean_bc'] = str(bc_o)
    assert le(A(bc_s), avail_s) and le(A(bc_o), avail_o), ('bc seg/O', j)
    Gs = WT.ghat(YCs, j, Yt1, arb(0), arb(0), A(bc_s), amin_s); Go = WT.ghat(YCo, j, Yt2, arb(0), arb(0), A(bc_o), amin_o)
    slack_r = node('w/%d/ramp_slack' % j, 2 - A(bc_r) - used_c / amin_r, side='lo')
    assert slack_r.lower() >= 0
    Gr = WT.ghat(YCc, j, Yc, arb(0), arb(0), A(bc_r), amin_r)
    Gr = {k: node('w/%d/Ghat_ramp/%d' % (j, k), Gr[k]) for k in Gr}
    node('w/%d/retained_core' % j, ret_c, side='lo'); node('w/%d/used_core' % j, used_c / amin_c)
    say("level %d data YC dS %s dO %s" % (j, {k: rstr(v) for k, v in dS["YC"].items()}, {k: rstr(v) for k, v in dO["YC"].items()}))
    W[j] = dict(n=n, dC=dC, dS=dS, dO=dO, CC=CC, CO=CO, YCc=YCc, used_c=used_c, Gc=Gc, Yc=Yc, YCs=YCs, used_s=used_s, YCo=YCo, used_o=used_o,
                Yt1=Yt1, Yt2=Yt2, Gs=Gs, Go=Go, bc_s=bc_s, bc_o=bc_o, bc_c=bc_c, rreq_c=rreq_c, rreq_s=rreq_s, fw=fw, ofoot=ofoot,
                slack_r=slack_r, Gr=Gr, ret_c=ret_c)
    say('level %d weights (Lean mode): Ghat_core %s footw %s retained %s ramp slack %s' % (j, {k: '%.12g' % fup(v) for k, v in Gc.items()},
        '%.6g' % fup(fw), '%.10g' % float(ret_c.lower()), '%.10g' % float(slack_r.lower())))

# ============================================================== 2. zones: (a) chain fine cells with the bc float asserted (R-6 b), (b) Lean crude route
def S_(t): return t**3 * (10 - 15 * t + 6 * t * t)
def S1_(t): return 30 * t * t * (1 - t)**2
def S2_(t): return 60 * t * (1 - t) * (1 - 2 * t)
def cellvals(Wj, j, t, ell, parts, pi, chi_crude=False, qmax=None):
    n = j + 2; YC = {k: arb(0) for k in range(n + 1)}; used = arb(0)
    for (dd_, C_, ft, side) in parts:
        if side == 'one': chi, q = arb(1), arb(0)
        elif chi_crude: chi, q = ball(0, 1), arb(0).union(qmax)
        else:
            th = pi / 2 * S_(t); qv = pi * abs(S1_(t)) / ell
            c_ = th.cos()**2 if side == 'a' else th.sin()**2
            chi = arb(0).union(arb(c_.upper())) if c_.lower() < 0 else c_; q = qv
        YC, used, _ = WT.alloc(dd_, C_, j, chi=chi, q=q, foot=ft, YC=YC, used=used)
        for k in range(n + 1): YC[k] = YC[k] + chi * dd_['YC'][k]
        used = used + chi * dd_['used']
    return YC, used
def zone_fine(Wj, j, ya, yb, parts, Ya, Yb, amin_z, rreq, rise, Gc, NC=64):
    """the chain's zone() (weights_t2.py:196-218) at Lean literals, prec 45, with the bc-float assert added (R-6 b)"""
    ell = (yb / ya).log(); worst = 0.0; okz = True; bcbad = 0; supY = arb(0); pi = arb.pi(); fails = []
    for i in range(NC):
        lo, hi = arb(i) / NC, arb(i + 1) / NC; t = lo.union(hi)
        YCt, used = cellvals(Wj, j, t, ell, parts, pi)
        if rise: Yt = Ya + (Yb - Ya) * S_(t); Ylo = Ya + (Yb - Ya) * S_(lo); Yp = abs(Yb - Ya) * abs(S1_(t)) / ell; Ypp = abs(Yb - Ya) * abs(S2_(t)) / ell**2
        else: Yt = Ylo = Yb; Yp = Ypp = arb(0)
        supY = max(supY, YCt[j + 1].upper())
        avail = 2 - used / amin_z - rreq
        bcq = Fr(math.floor(float(avail.lower()) * 10**6), 10**6)          # the chain's float step
        if not le(A(bcq), avail): bcbad += 1
        y = ya * (t * ell).exp(); G = WT.ghat(YCt, j, Yt, Yp, Ypp, A(bcq), amin_z)
        ok = le(YCt[j + 1], Ylo) and all(le(eps_(y) * G[k], e28 * Gc[k]) for k in range(j + 1))
        if not ok and len(fails) < 4: fails.append(dict(i=i, okY=le(YCt[j + 1], Ylo), Y=YCt[j + 1].str(20, radius=True), Ylo=Ylo.str(20, radius=True), dY=(YCt[j + 1] - Ylo).str(10),
                                                  g=[str(eps_(y) * G[k] - e28 * Gc[k]) for k in range(j + 1)]))
        okz = okz and ok
        worst = max(worst, max(float((eps_(y) * G[k] / (e28 * Gc[k])).upper()) for k in range(j + 1)))
    return dict(ok=okz, worst=worst, bc_float_cells_violating=bcbad, cells=NC, supY=float(supY), fails=fails)
def zone_crude(Wj, j, ya, yb, parts, Ya, Yb, amin_z, rreq, rise, Gc):
    """Lean crude route (DESIGN_D1 §2.5): one cell; chi, sqrt(chi) in [0,1]; q <= pi (15/8)/ell; |S'| <= 15/8, |S''| <= 6;
    ell >= 1 - ya/yb; eps <= eps(ya) (left end); single rational B_c from the zone's used bound."""
    ell_lo = 1 - ya / yb; qmax = A(PI_HI) * A(Fr(15, 8)) / ell_lo
    t = ball(0, 1)
    YCt, used = cellvals(Wj, j, t, None, parts, None, chi_crude=True, qmax=qmax)
    if rise: Yt = Yb; Yp = abs(Yb - Ya) * A(Fr(15, 8)) / ell_lo; Ypp = abs(Yb - Ya) * 6 / ell_lo**2; Ylo = Ya
    else: Yt = Ylo = Yb; Yp = Ypp = arb(0)
    avail = 2 - used / amin_z - rreq
    if avail.lower() <= 0: return dict(ok=False, why='budget', avail=float(avail.lower()))
    bcq = Fr(math.floor(fr_of(avail.lower()) * 10**6) - 1, 10**6); assert le(A(bcq), avail)
    G = WT.ghat(YCt, j, Yt, Yp, Ypp, A(bcq), amin_z)
    okG = all(le(eps_(ya) * G[k], e28 * Gc[k]) for k in range(j + 1))
    ratio = max(float((eps_(ya) * G[k] / (e28 * Gc[k])).upper()) for k in range(j + 1))
    okY = le(YCt[j + 1], Ylo)
    return dict(ok=okG and okY, okG=okG, okY=okY, ratio=ratio, Ycoef_sup=fup(YCt[j + 1]), Ytilde_min=float(Ylo.lower()), bc=str(bcq))
ZONES = {}
for j in (0, 1):
    Wj = W[j]; dC, dS, dO, CC, CO = Wj['dC'], Wj['dS'], Wj['dO'], Wj['CC'], Wj['CO']
    assert dC['S33'] == 0 and dS['S33'] == 0          # levels 0, 1: no S33 weight, so the [50,60] S33 rise uses the core data unchanged
    PA, PS, P2 = (dC, CC, (M1r, etap)), (dS, CC, (M1r, etap)), (dO, CO, None)
    spec = [('rise_40_50', 40, 50, [PA + ('one',)], Wj['Yc'], Wj['Yt1'], amin_c, Wj['rreq_c'], True),
            ('S33_50_60', 50, 60, [PA + ('one',)], Wj['Yt1'], Wj['Yt1'], amin_c, Wj['rreq_c'], False),
            ('rise_175_250', 175, 250, [PS + ('one',)], Wj['Yt1'], Wj['Yt2'], amin_s, Wj['rreq_s'], True),
            ('chi_250_350', 250, 350, [PS + ('a',), P2 + ('b',)], Wj['Yt2'], Wj['Yt2'], amin_s, Wj['rreq_s'], False)]
    zj = {}
    for nm, ya, yb, parts, Ya, Yb, am, rq, rise in spec:
        p = ctx.prec; ctx.prec = PREC_FIELD
        try: fine = zone_fine(Wj, j, A(ya), A(yb), parts, Ya, Yb, am, rq, rise, Wj['Gc'])
        finally: ctx.prec = p
        crude = zone_crude(Wj, j, A(ya), A(yb), parts, Ya, Yb, am, rq, rise, Wj['Gc'])
        if not rise and len(parts) == 2 and not crude['okY'] and all(not p_[0]['L4'] and p_[0]['S33'] == 0 for p_ in parts):
            # no localised identity at this level: YC_{j+1} = chi_a A + chi_b B with chi_a + chi_b = 1, so YC_{j+1} <= max(A, B) (convexity; Lean: one line)
            mx = max((p_[0]['YC'][j + 1] for p_ in parts), key=lambda v: fr_of(v.upper()))
            crude['convex_Ycheck'] = dict(ok=le(mx, Ya), max_piece=fup(mx), Ytilde=float(Ya.lower()))
            crude['ok'] = crude['okG'] and crude['convex_Ycheck']['ok']
        zj[nm] = dict(fine_chain_cells=fine, crude=crude)
        if not crude['ok'] and not crude['okY'] and crude['okG'] and 'convex_Ycheck' not in crude:
            # F3 fallback: the Ytilde check of this zone becomes a sup field over t in [0,1] of Lean's coefficient function (64 chain cells)
            fy = field('F3/zone_%d_%d/%d/Ycoef_sup' % (ya, yb, j), arb(fine['supY']) * A(1 + Fr(1, 10**15)), 'zone cells (weights_t2.py zone(), 64 cells), Lean literals; '
                       'sup_t of the z_{j+1}^2 coefficient', extra=dict(Ytilde=dec(lit_up(Yb)), fine_ok=fine['ok']))
            zj[nm]['F3_field'] = dict(ok=le(fy, Yb), sup=fup(fy), Ytilde=float(Yb.lower()), room=float(fr_of(Yb.lower()) / fr_of(fy.upper()) - 1))
            crude['ok_with_F3_field'] = zj[nm]['F3_field']['ok']
    # plateau (60,175] and O: single regions (as the chain), eps at the left end
    zj['plateau_60_175'] = dict(ok=all(le(eps_(A(60)) * Wj['Gs'][k], e28 * Wj['Gc'][k]) for k in range(j + 1)) and le(Wj['YCs'][j + 1], Wj['Yt1']),
                                ratio=max(float((eps_(A(60)) * Wj['Gs'][k] / (e28 * Wj['Gc'][k])).upper()) for k in range(j + 1)))
    zj['O_350_700'] = dict(ok=all(le(eps_(A(350)) * Wj['Go'][k], e28 * Wj['Gc'][k]) for k in range(j + 1)) and le(Wj['YCo'][j + 1], Wj['Yt2']),
                           ratio=max(float((eps_(A(350)) * Wj['Go'][k] / (e28 * Wj['Gc'][k])).upper()) for k in range(j + 1)),
                           Yo_over_Ytilde_O=float((Wj['YCo'][j + 1] / Wj['Yt2']).upper()))
    ZONES[str(j)] = zj
# R-6 (b) in CHAIN mode: the chain's own cells (chain F1 sups, exact ln 2 and pi, prec 200, chain Ytilde points and Ghat_core), bc float asserted
ctx.prec = PREC_FIELD
WT.LN2 = arb(2).log(); WT.PI = arb.pi()
_RCc = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100'); _RSc = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
_ROc = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
_etc = A(Fr(15, 8)) / arb(2).log()
CHAIN_BCF = {}
for j in (0, 1):
    CW = WRJ['levels'][str(j)]
    dC, dS, dO = _RCc.level(T, j), _RSc.level(T, j), _ROc.level(T, j)
    for d_, R_ in ((dC, _RCc), (dS, _RSc), (dO, _ROc)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
    CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
    Gcc = {int(k): arb(v.upper()) for k, v in CW['core']['Ghat'].items()}
    Yc_, Yt1_, Yt2_ = (arb(CW['Ytilde'][k].upper()) for k in ('Yc', 'plateau1', 'plateau_O'))
    rr_ = A(Fr(5, 4)) * _RCc.amin; rqc, rqs = rr_ / _RCc.amin, rr_ / _RSc.amin
    PA, PS, P2 = (dC, CC, (M1r, _etc)), (dS, CC, (M1r, _etc)), (dO, CO, None)
    zz = {}
    for nm, ya, yb, parts, Ya, Yb, am, rq, rise in [('rise_40_50', 40, 50, [PA + ('one',)], Yc_, Yt1_, _RCc.amin, rqc, True),
                                                     ('S33_50_60', 50, 60, [PA + ('one',)], Yt1_, Yt1_, _RCc.amin, rqc, False),
                                                     ('rise_175_250', 175, 250, [PS + ('one',)], Yt1_, Yt2_, _RSc.amin, rqs, True),
                                                     ('chi_250_350', 250, 350, [PS + ('a',), P2 + ('b',)], Yt2_, Yt2_, _RSc.amin, rqs, False)]:
        z_ = zone_fine(None, j, A(ya), A(yb), parts, Ya, Yb, am, rq, rise, Gcc)
        zz[nm] = dict(ok=z_['ok'], bc_float_cells_violating=z_['bc_float_cells_violating'], cells=z_['cells'], supY=z_['supY'],
                      supY_vs_chain_json=float(CW['transition%d' % (1 if ya < 100 else 2)]['rise' if rise else 'partition']['supY'].upper()))
    used_s = dS['used']; YCs, us_, _ = WT.alloc(dS, CC, j, foot=(M1r, _etc)); used_s = used_s + us_
    used_o = dO['used']; _, uo, _ = WT.alloc(dO, CO, j); used_o = used_o + uo
    av_s = 2 - used_s / _RSc.amin - rqs; av_o = 2 - used_o / _ROc.amin - A(Fr(1, 4))
    YCc_, uc_, _ = WT.alloc(dC, CC, j, foot=(M1r, _etc)); used_c = dC['used'] + uc_
    fr_c = 2 - A(Fr(5, 4)) - used_c / _RCc.amin
    zz['core_bc'] = dict(bc=str(CW['core']['Bc']), fr_lower=float(fr_c.lower()), ok_strict=le(A(Fr(str(CW['core']['Bc']))), fr_c),
                         exact_equality='fr = 2 - 5/4 - used/a_c with used/a_c = %s exactly (n Young products at 1/10 each)' % ('1/5' if j == 0 else '3/10'))
    zz['seg_bc'] = dict(bc=str(CW['seg']['check']['bc']), avail_lower=float(av_s.lower()), ok=le(A(Fr(str(CW['seg']['check']['bc']))), av_s))
    zz['O_bc'] = dict(bc=str(CW['O']['Bc']), avail_lower=float(av_o.lower()), ok_strict=le(A(Fr(str(CW['O']['Bc']))), av_o),
                      exact_equality='avail_O = 2 - used_o/a_o - 1/4 = %s exactly (used_o/a_o = %s: each Young product contributes DFRAC a_o)' % ('31/20' if j == 0 else '29/20', '1/5' if j == 0 else '3/10'))
    CHAIN_BCF[str(j)] = zz
    say('R-6(b) chain mode level %d: %s' % (j, zz))
WT.LN2 = LN2B; WT.PI = PIB
ctx.prec = PREC_TREE
for j in (0, 1):
    for nm, z in ZONES[str(j)].items(): say('level %d zone %-15s %s' % (j, nm, z))

# ============================================================== 3. ramp tables (F2): Lean coefficient excess delta per table
At_r_ch = at_eval_mode('chain', RRM.M0R, RRM.M1R, RRM.UR); Abr_ch = L.ab_honest(At_r_ch)
At_r_le = at_eval_mode('lean', RRM.M0R, RRM.M1R, RRM.UR); Abr_le = L.ab_honest(At_r_le)
def rel_excess(cl, cc):
    d = Fr(0)
    for a_, b_ in zip(cl, cc):
        if b_.upper() == 0: assert a_.upper() == 0; continue
        d = max(d, fr_of(a_.upper()) / fr_of(b_.upper()) - 1)
    return d
def scale_tab(tab, dlt, sq, name, src):
    out = {}
    for m, v in tab.items():
        f = (1 + dlt)**2 if sq else (1 + dlt)
        out[m] = field('%s/%s' % (name, m), arb(v.upper()) * A(f), src, extra=dict(delta=float(dlt), chain=rstr(v)))
    return out
def _cp(o):
    if isinstance(o, dict): return {k: _cp(v) for k, v in o.items()}
    if isinstance(o, list): return [_cp(v) for v in o]
    return o
RRL = _cp(RRJ); DELTAS = {}
for j in (0, 1):
    pc = ctx.prec; ctx.prec = PREC_FIELD
    jf_c, cls_c = RRM.level_terms(j, T, At_r_ch, Abr_ch, 'J')
    ctx.prec = PREC_TREE
    jf_l, cls_l = RRM.level_terms(j, T, At_r_le, Abr_le, 'J')
    ctx.prec = pc
    assert list(jf_c) == list(jf_l) and list(cls_c) == list(cls_l)
    Ghr_c = {int(k): v.upper() for k, v in WRJ['ramp'][str(j)]['Ghat'].items()}; YCr_c = {int(k): v.upper() for k, v in WRJ['ramp'][str(j)]['YC'].items()}
    # q tables: comps of jet-free pairs + Ghr[k] (eps om eta^2 weight) + YCr[j+1] (interpolation remainder, k = j)
    for k in range(j + 1):
        cl, cc = [], []
        for key in jf_c:
            tag, pr = key
            if tag != 'pairs': continue
            x, y = pr
            if x == y == k or k in pr:
                h = A(Fr(1, 2)) if not (x == y == k) else arb(1)
                cc += [c * h for c, _ in jf_c[key]]; cl += [c * h for c, _ in jf_l[key]]
        cc += [Ghr_c[k]] + ([YCr_c[j + 1]] if k == j else []); cl += [W[j]['Gr'][k]] + ([W[j]['YCc'][j + 1]] if k == j else [])
        dlt = rel_excess(cl, cc); DELTAS['q/%d/%d' % (j, k)] = float(dlt)
        RRL[str(j)]['q'][str(k)] = scale_tab(RRJ[str(j)]['q'][str(k)], dlt, False, 'F2/ramp/%d/q/%d' % (j, k), 'ramp_rep.json res.%d.q.%d (x(1+delta))' % (j, k))
    topc = jf_c.get(('top', (j + 1, j + 1)), []); topl = jf_l.get(('top', (j + 1, j + 1)), [])
    dlt = rel_excess([c for c, _ in topl], [c for c, _ in topc]); DELTAS['topJ/%d' % j] = float(dlt)
    RRL[str(j)]['topJ'] = scale_tab(RRJ[str(j)]['topJ'], dlt, False, 'F2/ramp/%d/topJ' % j, 'ramp_rep.json res.%d.topJ' % j)
    keys = [k for k in sorted(cls_c, key=lambda kv: (kv[0], kv[1], str(kv[2]))) if k[0] != 'top']
    assert len(keys) == len(RRJ[str(j)]['classes_J'])
    for key, ent in zip(keys, RRL[str(j)]['classes_J']):
        assert list(key[1]) == [int(x) for x in ent['I']], (key, ent['I'])
        dlt = rel_excess([e['c'] for e in cls_l[key]], [e['c'] for e in cls_c[key]]); DELTAS['cls/%d/%s' % (j, key[1])] = float(dlt)
        nm = 'F2/ramp/%d/cls%s' % (j, ''.join(str(x) for x in key[1]))
        ent['data'] = {kk: scale_tab(tb, dlt, False, nm + '/data/' + kk, 'ramp_rep.json classes_J data') for kk, tb in ent['data'].items()}
        if ent.get('young') is not None: ent['young'] = scale_tab(ent['young'], dlt, True, nm + '/young', 'ramp_rep.json classes_J young ((1+delta)^2)')
say('ramp coefficient excess delta (Lean / chain - 1):', {k: '%.2e' % v for k, v in DELTAS.items()})

# ============================================================== 4. assembly replay (D = inflow + ramp_comm + top + cls + extra), levels 0, 1
ctx.prec = PREC_FIELD
_infl = {}; _frm = {}
for j in (0, 1, 2):
    tb = AS.infl_tab(j)
    _infl[j] = {m: (field('F2/infl_tab/%d/%d' % (j, m), v, 'assembly_arb.infl_tab(%d) (1500 cells)' % j) if j < 2 else v) for m, v in tb.items()}
_frmt = AS.frm_tab(400); _frm = {m: field('F2/frm_tab/%d' % m, v, 'assembly_arb.frm_tab(400)') for m, v in _frmt.items()}
# ---- v2: F5 on the restricted Lean domain (R-1), true reading (c >= X0lo)
def _pin_of(path_rel):
    hits = []
    def walk(o):
        if isinstance(o, dict):
            if o.get('path') == path_rel and 'sha256' in o: hits.append(o['sha256'])
            for v in o.values(): walk(v)
        elif isinstance(o, list):
            for v in o: walk(v)
    walk(json.load(open(MANI))); return set(hits)
_f12sha = hashlib.sha256(open(F12J, 'rb').read()).hexdigest()
assert _pin_of('p2/out_v38/f12/f12_sliver.json') == {_f12sha}, 'f12_sliver.json is not the manifest_v38 pin'
_F12 = json.load(open(F12J))['F1']
_f12src = open(F12PY).read()
assert "X0LO = '2.2490776505'" in _f12src and "needed=((Dq('16.25') - (XL + 14 - e_need))/6, Dq('16.25') - XL)," in _f12src
def _g_ders():                                    # verbatim f12_sliver_v38.g_ders
    import sympy as sp
    v = sp.Symbol('v'); h = v**4*(35 - 84*v + 70*v**2 - 20*v**3); g = 1/(1 - h)
    return [sp.lambdify(v, sp.diff(g, v, m), modules=[{}]) for m in range(4)]
def _sliver_G_dom(vmax, ymax, nsub=64, der=None):  # verbatim f12_sliver_v38.sliver_G_dom
    der = der or _g_ders(); sup = {m: arb(0) for m in range(4)}
    for c in range(nsub):
        ball_ = (vmax*c/nsub).union(vmax*(c + 1)/nsub)
        for m in range(4):
            val = abs(der[m](ball_)).upper() if m else abs(der[0](ball_) - 1).upper()
            val = val/6**m if m else val
            if val > sup[m]: sup[m] = val
    S2 = {0: {0: 1}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}}
    G = {0: sup[0]}
    for i in (1, 2, 3): G[i] = sum((arb(S2[i][m])*ymax**m*sup[m] for m in S2[i]), arb(0))
    return G
def _Dq(s):
    f = Fr(str(s)); return arb(f.numerator)/arb(f.denominator)
def _fup(x):
    f = float(x.upper()); return f if arb(f) >= x.upper() else math.nextafter(f, math.inf)
_pc = ctx.prec; ctx.prec = 200                     # f12_sliver_v38 runs at ctx.prec = 200
_der = _g_ders(); _XL = _Dq('2.2490776505')
assert A(Fr('2.2490776505')) <= A(Fr(22490776505754, 10**13)), 'X0lo <= tipLo'
_e_need = _Dq(repr(json.load(open(CH + '/n1/out/n1_chart_fin13v4c.json'))['ramp']['e']))
_Gneed = _sliver_G_dom((_Dq('16.25') - (_XL + 14 - _e_need))/6, _Dq('16.25') - _XL, 64, _der)
assert [_fup(_Gneed[i]) for i in range(4)] == _F12['G_needed'], 'reimplementation does not reproduce f12 G_needed'
_eRL = A(LC['eR']); EDIFF = float(LC['eR'] - Fr(repr(json.load(open(CH + '/n1/out/n1_chart_fin13v4c.json'))['ramp']['e'])))
say('v2 eR(Lean) - e_need(n1 ramp.e) = %.3e' % EDIFF)
_GL = _sliver_G_dom((_Dq('16.25') - (_XL + 14 - _eRL))/6, _Dq('16.25') - _XL, 64, _der)
ctx.prec = _pc
GSL = {}
for i in range(4):
    g_ = A(max(Fr(_F12['G_needed'][i]), fr_of(_GL[i].upper())))
    GSL[i] = field('F5/sliver_G/%d' % i, g_, 'v2: max(f12_sliver.json F1.G_needed, sliver_G_dom on sigma in [14 - eR(Lean), 16.25 - X0lo]) (64 v-cells)',
                   extra=dict(G_needed_f12=_F12['G_needed'][i], G_leanDomain=_fup(_GL[i]), G_old_chain=_F12['G_old'][i]))
say('v2 F5 G (restricted Lean domain):', {i: FIELDS['F5/sliver_G/%d' % i]['lit'] for i in range(4)},
    ' ratio to G_old:', ['%.9f' % (float(fr_of(GSL[i].upper())) / _F12['G_old'][i]) for i in range(4)])
FE2 = {j: field('F6/Feps2/%d' % j, R3.feps2(j, 14, 700, 28, A(ALPHA1)), 'r3_forcing.feps2(j,14,700,28,alpha_1) (400 cells)') for j in (0, 1)}
FE2[2] = R3.feps2(2, 14, 700, 28, A(ALPHA1))                  # level 2: not a 23a field (only keeps assemble() running)
Iint_raw = arb(28) * ((arb(700)**(2 * AS.P - 1) - arb(14)**(2 * AS.P - 1)) / (2 * AS.P - 1))
IINT = field('F6/I_int', Iint_raw, '28 int_14^700 y^(2p-2) dy (assembly_rep.py:131)')
ctx.prec = PREC_TREE
# Lean input literals
lJ = [A(LC['J0']), A(LC['J1']), A(LC['J2'])]; lS = [A(LC['s0']), A(LC['s1']), A(LC['s2'])]; kJ = A(LC['kappaJ'])
AS.J = [x * (1 + kJ) for x in lJ] + [arb(0)]; AS.SL = lS + [arb(0)]; AS.J4 = A(LC['J4']) * (1 + kJ); AS.SJ4 = A(LC['s4'])
AS.ABAR = A(LC['abar']); AS.BETA = A(LC['betabar']); AS.AL = A(ALPHA1); AS.SQ = A(LC['peak']); AS.C1W = A(LC['c1W']); AS.LN2 = LN2B
AS.infl_tab = lambda j, n=1500: _infl[j]; AS.frm_tab = lambda n=400: _frm
R3.feps2 = lambda j, ya, yb, yref, alpha1, n=400: FE2[j]
lW = [A(LC['dW%d' % m] + LC['dWs%d' % m]) for m in range(4)]
AR.DP = dict(AR.DP, W=lW)                                      # Lean dWram (sum of the [14,28] table and the two slivers)
KAPMIX = Fr(CL.kapmix)                                       # v2: TR.kapMix = 48/10^13 (mixed-shift table factor, R-2)
assert CL.kapmix != '48/10000000000000' or KAPMIX == Fr(48, 10**13)
AR.CHC = dict(AR.CHC, RHO=(1 + A(LC['rhoR'])) * (1 + A(KAPMIX)), X=[A(LC['XR%d' % m]) for m in range(4)],
              BK={0: {}, 1: {}, 2: {2: A(LC['b22R'])}, 3: {2: A(LC['b32R']), 3: A(LC['b33R'])}}, B22=A(LC['b22R']), DB22=A(LC['db22R']), EPS=A(LC['epsR']))
AR.GH = {j: ({k: W[j]['Gc'][k] for k in W[j]['Gc']} if j < 2 else AR.GH[j]) for j in range(3)}
AR.SLACK = {j: (W[j]['slack_r'] if j < 2 else AR.SLACK[j]) for j in range(3)}
AR.FOOTW = {j: (W[j]['fw'] if j < 2 else AR.FOOTW[j]) for j in range(3)}
AR.W33 = {0: arb(0), 1: arb(0), 2: AR.W33[2]}
AR.RR = {k: (RRL[k] if k in ('0', '1') else RRJ[k]) for k in RRJ}
HO = [arb(0)] * 3
RA = AR.assemble(HO, GSL)
TARG = {}
def target(name, val, lit, rel):
    """rel '<=': val.upper <= lit;  '>=': val.lower >= lit.  margin = lit/val (or val/lit), exact"""
    if rel == '<=':
        v = fr_of(val.upper()); ok = v <= lit; mg = (lit / v) if v > 0 else None
    else:
        v = fr_of(val.lower()); ok = v >= lit; mg = v / lit
    TARG[name] = dict(ok=ok, replay=('%.15e' % float(v)), lit=dec(lit),
                      rel=rel, margin=None if mg is None else ('%.12f' % float(mg)), room_over_1=None if mg is None else '%.3e' % float(mg - 1))
    return ok
REG = {}
def reg(name, mine, chain):
    """FC-2 regression replay vs chain: relative difference (replay upper vs chain upper)"""
    a_, b_ = fr_of(mine.upper()), fr_of(chain.upper())
    if abs(b_) < Fr(1, 10**250) and abs(a_) < Fr(1, 10**250): REG[name] = 'both 0'; return
    REG[name] = '%.3e' % float((a_ - b_) / b_)
def reg_lo(name, mine, chain):
    a_, b_ = fr_of(mine.lower()), fr_of(chain.lower())
    REG[name] = '%.3e' % float((a_ - b_) / b_)
for j in (0, 1):
    inf = RA['info'][j]; pa = RA['parts'][j]; ci = ASJ['info'][j]; cp = ASJ['parts'][j]
    gp = node('asm/%d/gp' % j, RA['gp'][j], side='lo')
    D_ = node('asm/%d/D' % j, inf['D']); Dc = node('asm/%d/D_window_const' % j, inf['D_window_const']); Dsl = node('asm/%d/D_window_slope' % j, inf['D_window_slope'])
    for k in ('inflow', 'ramp_comm', 'top', 'cls', 'foot', 'extra'):
        node('asm/%d/%s' % (j, k), pa[k]); reg('asm/%d/%s' % (j, k), pa[k], cp[k])
    reg_lo('asm/%d/gp(lower)' % j, RA['gp'][j], ASJ['gp'][j])
    for k in ('D', 'D_window_const', 'D_window_slope'): reg('asm/%d/%s' % (j, k), inf[k], ci[k])
    for c_r, c_c in zip(inf['classes'], ci['classes']):
        assert c_r['I'] == c_c['I']; reg('asm/%d/class%s(%s|%s)' % (j, c_r['I'], c_r.get('route'), c_c.get('route')), c_r['cost'], c_c['cost'])
    assert (inf['D_window_const'] - inf['D']).upper() <= 0
    target('gp%d' % j, RA['gp'][j], LC['gp%d' % j], '>=')
    target('Dsrc%d' % j, inf['D'], LC['Dsrc%d' % j], '<=')
    target('Ds%d' % j, inf['D_window_slope'], LC['Ds%d' % j], '<=')
    target('D_window_const%d<=Dsrc%d' % (j, j), inf['D_window_const'], LC['Dsrc%d' % j], '<=')
    # forcing (R3 form), with the F6 literals (I_int, Feps2) and the Lean inputs
    r0 = R3.r0_honest(AS.BETA, AS.AL, AS.ABAR, AS.ABAR)
    F2 = (r0 * AS.P**j * IINT.sqrt() + FE2[j].sqrt())**2
    node('forc/%d/F2' % j, F2); reg('forc/%d/F2' % j, F2, ci['F2'])
    target('F2_%d' % j, F2, LC['F2_%d' % j], '<=')
    target('retained%d>=rExp' % j, W[j]['ret_c'], REXP[j], '>=')
target('G10', W[1]['Gc'][0], LC['G10'], '<=')
reg('w/1/Ghat_core/0', W[1]['Gc'][0], WRJ['levels']['1']['core']['Ghat']['0'])
for j in (0, 1):
    for k in range(j + 1): reg('w/%d/Ghat_core/%d' % (j, k), W[j]['Gc'][k], WRJ['levels'][str(j)]['core']['Ghat'][str(k)])
    reg('w/%d/footw' % j, W[j]['fw'], WRJ['levels'][str(j)]['core']['footw']) if fup(W[j]['fw']) > 0 else None
    reg_lo('w/%d/ramp_slack(lower)' % j, W[j]['slack_r'], WRJ['levels'][str(j)]['ramp']['slack'])

# ============================================================== 5. outer annulus kappa^o (levels 0, 1)
At_o_ch = at_eval_mode('chain', OLM.M0o, OLM.M1o, OLM.Uo); At_o_le = at_eval_mode('lean', OLM.M0o, OLM.M1o, OLM.Uo)
a_o = (1 + A(Fr(1, 2))**2)**-2
SUPRHO = field('F4/outer/sup_rho', ORJ['sups']['rho'], 'outer_L2.json sups.rho')
for j in (0, 1):
    pc = ctx.prec; ctx.prec = PREC_FIELD; cls_c = OLM.level_classes(j, T, At_o_ch); ctx.prec = PREC_TREE; cls_l = OLM.level_classes(j, T, At_o_le); ctx.prec = pc
    keys = sorted(cls_c, key=lambda kv: str(kv)); CJ = ORJ['res'][str(j)]; assert len(keys) == len(CJ['classes'])
    kap = {k: arb(0) for k in range(3)}
    for key, ent in zip(keys, CJ['classes']):
        I = key[0]; assert list(I) == [int(x) for x in ent['I']]
        dlt = rel_excess([e['c'] for e in cls_l[key]], [e['c'] for e in cls_c[key]]); nm = 'F4/outer/%d/cls%s' % (j, ''.join(str(x) for x in I))
        if ent['tool'] == 'T2':
            s = field(nm + '/sup_w', arb(ent['sup_w'].upper()) * A(1 + dlt), 'outer_L2.json classes sup_w (x(1+delta))', extra=dict(delta=float(dlt)))
            x, y = I
            if x == y: kap[x] += s
            else:
                mu = ent['mu'].mid(); kap[x] += s * mu / 2; kap[y] += s / (2 * mu)
        elif ent['tool'] == 'T3':
            s = field(nm + '/sup_w2_over_Theta', arb(ent['sup_w2_over_Theta'].upper()) * A((1 + dlt)**2), 'outer_L2.json classes sup_w2/Theta (x(1+delta)^2)', extra=dict(delta=float(dlt)))
            dl = A(Fr(round(float(ent['delta'].mid()) * 10**9), 10**9)); assert ent['delta'].overlaps(dl); kap[I[0]] += s / (4 * dl * a_o)
        else: raise SystemExit('outer tool %s at level %d' % (ent['tool'], j))
    kap[j] += W[j]['Yt2'] * SUPRHO                     # interpolation remainder, Ytilde_O = plateau_O
    kap[2] += W[j]['ofoot']                          # outer foot (L4, level 1)
    used = sum((e['delta'] for e in CJ['classes'] if e['tool'] == 'T3'), arb(0)); assert le(used, dlo)
    for k in range(3):
        node('outer/%d/kappa/%d' % (j, k), kap[k]); reg('outer/%d/kappa/%d' % (j, k), kap[k], CJ['kappa'][k]) if fup(CJ['kappa'][k]) > 0 else None
        target('kap%d%d' % (j, k), kap[k], LC['kap%d%d' % (j, k)], '<=')

# ============================================================== 5b. F7 profile bounds (weights_t2.py:127 asserts), as fields
ctx.prec = PREC_FIELD
for y_, lim in ((60, Fr(1, 20)), (350, Fr(8, 100)), (700, Fr(162, 1000))):
    u_ = L.U_of_y(y_); f_ = field('F7/U(alpha1,%d)' % y_, u_, 'arlib.U_of_y(%d) = 1.3056 alpha_1 %d^p (weights_t2.py:127 assert)' % (y_, y_))
    target('F7_U%d<=%s' % (y_, dec(lim)), u_, lim, '<=')
ctx.prec = PREC_TREE

# ============================================================== 6. F1 fields actually needed (levels 0, 1)
ord_used, syms = f1_needed(T, (0, 1), [(2, 2), (1, 2), (0, 2)])
boxes = {'core': Fr(11, 100), 'seg': Fr(15, 100), 'O': Fr(1, 2), 'ramp': Fr(1, 20)}
for bn, M0 in boxes.items():
    for s_ in [x for x in syms if x.startswith('f')]:
        kind, k = s_[1], int(s_[2:])
        v, l, lv = _F1[(kind, k, Q_(M0))]
        FIELDS['F1/%s/%s%d' % (bn, kind, k)] = dict(lit=dec(lv), raw=rstr(v), side='up',
                                                   src='weights_exact.sup_rat_arb(%r,%d,%s) (600 cells), sup_{|p|<=M0}|d^k %s|' % (kind, k, M0, '(1+p^2)^-2' if kind == 'a' else '-3p(1+p^2)^-3'))

# ============================================================== output
F7T = [k for k in TARG if k.startswith('F7_')]
lvl = {'0': F7T + [k for k in TARG if k in ('gp0', 'Dsrc0', 'Ds0', 'D_window_const0<=Dsrc0', 'F2_0', 'retained0>=rExp', 'kap00', 'kap01', 'kap02')],
       '1': F7T + [k for k in TARG if k in ('gp1', 'Dsrc1', 'Ds1', 'D_window_const1<=Dsrc1', 'F2_1', 'retained1>=rExp', 'G10', 'kap10', 'kap11', 'kap12')]}
G0 = {j: all(TARG[k]['ok'] for k in ks) for j, ks in lvl.items()}
crude_ok = {j: {nm: (z['crude']['ok'] if 'crude' in z else z['ok']) for nm, z in ZONES[j].items()} for j in ZONES}
crude_or_F3_ok = {j: {nm: (z['crude'].get('ok_with_F3_field', z['crude']['ok']) if 'crude' in z else z['ok']) for nm, z in ZONES[j].items()} for j in ZONES}
out = dict(
    export_substitution=SUBST, export_sha256=hashlib.sha256(open(CL.export, 'rb').read()).hexdigest(),
    what='d1_replay_v3: replay v2 with the 77 Num fields from d1_export.json. CONV_FIX2 v2 (G on restricted Lean domain, RHO x (1+4.8e-12)) of the WP-23a U0 replay of the (D1) tree, levels 0,1 (Lean-shaped: 14-digit outward literals, arb prec 45 tree, Mathlib ln2/pi)',
    model=dict(prec_field=PREC_FIELD, prec_tree=PREC_TREE, literal_sig_digits=SIG, ln2=[str(LN2_LO), str(LN2_HI)], pi=[str(PI_LO), str(PI_HI)]),
    targets=TARG, targets_by_level=lvl, G0_targets=G0, zones=ZONES, zones_crude_ok=crude_ok, zones_crude_or_F3_ok=crude_or_F3_ok, mpattern=MPAT, bc_float_chain_mode=CHAIN_BCF, bc_lean_mode=BCF,
    regression_FC2_rel=REG, ramp_deltas=DELTAS, nodes=NODES, fields=FIELDS,
    F1_needed=dict(orders=[str(x) for x in ord_used], symbols=syms, boxes={k: str(v) for k, v in boxes.items()}),
    args=dict(argv=['d1_replay_v3.py'] + sys.argv[1:], python=sys.version.split()[0], platform=platform.platform(),
              env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE', 'V36_VER', 'V36_R3', 'V36_R2')},
              inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in INPUTS + [os.path.abspath(__file__)]}),
    log=LOG)
assert set(SUBST) == set(EXP) == set(FIELDS), ('substitution incomplete', sorted(set(EXP) - set(SUBST)), sorted(set(FIELDS) ^ set(EXP)))
for _nm in FIELDS: assert Fr(FIELDS[_nm]['lit']) == Fr(EXP[_nm]['lit']), _nm
say('d1_export substitution: %d fields (F1 via sup_lit, F2-F7 via field); all tree fields = export literals' % len(SUBST))
tmp = CL.out + '.tmp'; json.dump(out, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, CL.out)
for k, v in TARG.items(): say('target %-26s %-3s ok=%s replay %s lit %s margin %s' % (k, v['rel'], v['ok'], v['replay'], v['lit'], v['margin']))
say('G0 targets:', G0, ' crude zones:', crude_ok, ' crude or F3 field:', crude_or_F3_ok)
say('FC-2 max |rel| replay vs chain: %.3e (%s)' % max((abs(float(v)), k) for k, v in REG.items() if v != 'both 0'))
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, file=sys.stderr)
print('wrote', CL.out)
