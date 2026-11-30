#!/usr/bin/env python3
"""d1_export_L2c (tag v4c_d1export_L2c): Lean-shaped level-2 tree of Lemma S(A) (D1) and the certified export of its Num fields.

L2c = copy of step3nl_v4c_d1export_L2b/tools/l2tree.py (backup tools/l2tree_pre_L2c.py) with route ROUTE_OUT2 §2 (option 1, Micah):
the level-2 outer IBP class weights carry the Leibniz factor 4**p of eps = e^{-4s} (outer_L2.py:100 omits it; ramp_rep.py:132 form),
the free outer parameters are mu02 = 131/20, mu12 = 463/100, delta_(2,4) = 423/10000, chain mu = 131/1000, delta_T5 = 93/10^7 (exact),
and T5 is ONE sup of the combined function (new field F4/outer/2/T5comb; outer_L2.py:210 used a sum of sups).  Regression references
for the changed class fields: step3nl_v4c_outer2_addendum/out/outer2_addendum.json (chain tables, same cells).  Export mode asserts that
every field except the five 4**p class fields (and the new T5comb) equals d1_export_L2b.json (eba872f0).
Outputs: out/d1_export_L2c.json (export), out/d1_tree_L2c_v6.json (replay).

(L2b header follows.)

L2b = copy of step3nl_v4c_d1export_L2/tools/l2tree.py (backup tools/l2tree_pre_L2b.py) with review R_L2S R-2 (§2 F-2): the side-b S33
weight on [250,350] is continuous (w_S for t <= 4/5, linear in s to w_O at t = 1, w_b' = 5(w_O - w_S)/log(7/5) on the rise) in the S33
products, half (H3) (full g incl. sqrt(chi2) w_b') and half (H4); the F3 field = side a as before + side b w-independent quadratic form
+ K_g g(t)^2; the [250,350] one-cell B_c re-picked with w_b in [w_S, w_O]. Export mode asserts every other field equals d1_export_L2.json.
Outputs: out/d1_export_L2b.json (export), out/d1_tree_L2b_v5.json (replay).


Spec: writeup/lean_wp/WP23b_DESIGN/DESIGN_L2.md (§1 kill check: [250,350] on the SEGMENT route with the six outer-foot halves; §2 replay;
§3 fields; §4 U0, E).  Approved by Micah (relayed by the coordinator).  New directory only; read-only on everything else.

Modes
  --mode u0      U0 gate (G0'): build the level-2 tree in the shape the Lean proof will use and check the 10 level-2 targets
                 (gp2, Dsrc2, Ds2, F2_2, G20, G21, kap20, kap21, kap22 + D_window_const2 <= Dsrc2) against SA/Consts.lean.  Every level-2
                 sup field is certified on cells with LEAN's coefficient lists (the lists this stage exports), rounded outward to 14 digits;
                 every level-2 node (weights, Ghat, slack, foot, kappa) is an outward 14-digit literal of a prec-45 arb computation with Lean
                 inputs (F1 literals, Consts literals, ln 2 enclosure of --ln2).  Writes out/u0/u0_<ln2>.json.  No export is written.
  --mode export  the same computation; requires every target to pass; writes out/d1_export_L2.json (fields with function, comps,
                 comps_sha256, raw, lit, arb_ball, regression vs chain, @cert tag) with the replayed tree under key 'tree'.
  --mode replay  replay v4: the same tree with every level-2 field REPLACED by the literal of --export (asserted equal to the recomputed
                 literal), all targets rechecked.  Writes out/d1_tree_L2_v4.json.
Levels 0, 1 come from lib/d1_replay_v3.py (byte copy of step3nl_v4c_d1export/d1_replay_v3.py, run unmodified by runpy; its 77 fields are the
d1_export.json literals); this script adds level 2 and re-runs the chain assembly with Lean level-2 inputs (levels 0, 1 asserted unchanged).

Lean-mode choices at level 2 (all safe-side; listed in the output 'model'):
  * B_c rationals: chain's where they lie strictly below the certified available fraction, else floor(avail*1e6 - 1)/1e6;
  * mu of the O-plateau outer-foot AM-GM splits: exact rational points of the chain's formulas (any mu > 0 is admissible);
  * outer reserve shares (T3 delta, chain mu and delta_T5) and T2 mu: the chain's rationals, recovered exactly;
  * Ytilde values Yc, plateau1, plateau_O: chain points rounded up to 14 digits unless a Lean coefficient exceeds them (then 1e-12 above);
  * [250,350] z_3^2 coefficient: segment data on side b + the six outer-foot base halves (DESIGN_L2 §1, form [hand], as WP23b l2_kill.py);
  * ramp/outer sup fields: Lean coefficient lists (merged per basis function, 14-digit outward), certified on the chain's cells (arb prec 200,
    exact ln 2 / pi in basis functions and weights).
Run (one process, nice 19, < 800 MB):
  cd /home/claude/s1spec/step3nl_v4c_d1export_L2c && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/l2tree.py --mode u0 [--ln2 d9|d16])
"""
import os, sys, json, math, hashlib, argparse, platform, resource, runpy, copy, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
T0 = time.time()
HERE = '/home/claude/s1spec/step3nl_v4c_d1export_L2c'
OLDX = '/home/claude/s1spec/step3nl_v4c_d1export_L2b/out/d1_export_L2b.json'   # previous export (L2c: all fields but the 4**p outer classes must agree)
OLDX_SHA = 'eba872f0b2ab9af05db68124ec001bb3ee900fe4c1d9626151b89a5633939c77'
ADD = '/home/claude/s1spec/step3nl_v4c_outer2_addendum/out/outer2_addendum.json'  # addendum certificate (chain-table references)
ADD_SHA = 'e7f369c2614eed7b5c5f9fe22c4eb978ca820535ea887994e65659c162fcc299'
F2RISE = '/home/claude/s1spec/writeup/lean_wp/R_L2S/out/f2_rise_N512.json'     # review's chain-mode scan (regression reference)
ap = argparse.ArgumentParser()
ap.add_argument('--mode', choices=['u0', 'export', 'replay'], default='u0')
ap.add_argument('--ln2', choices=['d9', 'd16'], default='d9')
ap.add_argument('--export', default=HERE + '/out/d1_export_L2c.json')
ap.add_argument('--out', default=None)
ap.add_argument('--nc3', type=int, default=512)
CLA = ap.parse_args()
BASE = HERE + '/lib/d1_replay_v3.py'
BASE_SRC = '/home/claude/s1spec/step3nl_v4c_d1export/d1_replay_v3.py'
EXP01 = '/home/claude/s1spec/step3nl_v4c_d1export/out/d1_export.json'
CH = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain'; C = CH + '/t2_A'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
MANI = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
KILL = '/home/claude/s1spec/writeup/lean_wp/WP23b_DESIGN/out/l2_kill.json'
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
assert sha(BASE) == sha(BASE_SRC) == '53e9394c63f4fbf3978bf85aa7e6f1bcbf0fbde43e1539735e564d7d8259f11b', 'lib/d1_replay_v3.py is not the d1_export replay'
assert sha(EXP01) == 'b0851f5bb37866ca70a830ff09fa3129ed35610bae70493796069f912cd638d1', 'level-0/1 export changed'
OUTDEF = {'u0': HERE + '/out/u0/u0_%s.json' % CLA.ln2, 'export': HERE + '/out/d1_export_L2c.json', 'replay': HERE + '/out/d1_tree_L2c_v6.json'}
OUTP = os.path.abspath(CLA.out or OUTDEF[CLA.mode]); assert OUTP.startswith(HERE + '/out/'), 'writes only into out/'
os.makedirs(os.path.dirname(OUTP), exist_ok=True); os.makedirs(HERE + '/out/work', exist_ok=True)
SUBX = json.load(open(CLA.export))['fields'] if CLA.mode == 'replay' else None

# ====================================================================== levels 0, 1: the d1_export replay (unmodified, runpy)
_argv = sys.argv; _so = sys.stdout
sys.argv = [BASE, '--out', HERE + '/out/work/base_tree_%s_%s.json' % (CLA.mode, CLA.ln2), '--ln2', CLA.ln2, '--export', EXP01]
sys.stdout = open(HERE + '/out/work/base_replay_%s_%s.log' % (CLA.mode, CLA.ln2), 'w')
try: G = runpy.run_path(BASE, run_name='__main__')
finally: sys.stdout.close(); sys.stdout = _so; sys.argv = _argv
g = G
L, WX, WT, RRM, OLM, AR, AS, R3 = (sys.modules[m] for m in ('arlib', 'weights_exact', 'weights_t2', 'ramp_rep', 'outer_L2', 'assembly_rep', 'assembly_arb', 'r3_forcing'))
from flint import arb, ctx                                   # noqa: E402
A, fr_of, lit_up, lit_lo, dec, _round, le, ball, rstr = (g[k] for k in ('A', 'fr_of', 'lit_up', 'lit_lo', 'dec', '_round', 'le', 'ball', 'rstr'))
Q_ = L.Q_; T = g['T']; LC = g['LC']; LN2B, PIB = g['LN2B'], g['PIB']; etap, M1r = g['etap'], g['M1r']
RC, RS, RO = g['RC'], g['RS'], g['RO']; W = g['W']; WRJ, RRJ, ORJ = g['WRJ'], g['RRJ'], g['ORJ']
PF, PT = 200, 45; SIG = 14
RA01 = g['RA']; TARG01 = g['TARG']
assert all(v['ok'] for v in TARG01.values()), 'base replay levels 0/1 not all ok'
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); LOG.append(s); print(s, flush=True)
say('base replay (levels 0/1, ln2 %s): %d targets ok; %.1fs' % (CLA.ln2, len(TARG01), time.time() - T0))
def fup_d(x):
    u = fr_of(x.upper()); f = float(u)
    if Fr(f) < u: f = math.nextafter(f, math.inf)
    assert Fr(f) >= u; return f
def lit_coef(x): return _round(fr_of(abs(x).upper()), True)
def merge(comps):
    acc = {}
    for c, k in comps: acc[k] = acc.get(k, arb(0)) + abs(c)
    return [(int(k[0]), int(k[1]), lit_coef(v)) for k, v in sorted(acc.items(), key=lambda kv: (int(kv[0][0]), int(kv[0][1])))]
def comps_json(ml): return [[m, q, dec(c)] for (m, q, c) in ml]
def comps_arb(ml): return [(A(c), (m, q)) for (m, q, c) in ml]
def canon(o): return json.dumps(o, sort_keys=True, separators=(',', ':'))
def ratpt(x):
    """an exact rational point inside/next to the ball (admissible free parameter: any value > 0)"""
    v = Fr(repr(float(x.mid()))); assert v > 0; return A(v)
OUTREL = 'step3nl_v4c_d1export_L2c/out/d1_export_L2c.json'

# ====================================================================== field registry
EXPORT = {}; NODES = {}; SUBST = {}
def lean_name(n):
    p = n.split('/')
    if p[0] == 'F1': return 'NumFabL2.%s_%s' % (p[1], p[2])
    if p[0] == 'F2' and p[1] == 'ramp': return 'NumRamp2.%s' % '_'.join(p[3:])
    if p[0] == 'F2': return 'NumRampAux2.%s' % '_'.join(p[1:])
    if p[0] == 'F3': return 'NumZone2.Ycoef_%s_lvl2' % p[1].split('_', 1)[1]
    if p[0] == 'F4' and p[1] == 'outer' and p[2] == '2': return 'NumOuter2.%s' % '_'.join(p[3:])
    if p[0] == 'F4': return 'NumOuter2.%s' % '_'.join(p[1:]).replace('outer_', '')
    if p[0] == 'F6': return 'NumForc2.%s' % '_'.join(p[1:])
    raise KeyError(n)
def field(name, x, function, comps=None, chain=None, chain_src=None, tol=Fr(1, 10**9), tol_note=None, two_sided=False, extra=None, comps_raw=None):
    """register a certified upper-bound field; returns its literal as an arb (the value the Lean tree uses)"""
    raw = fup_d(x); lit = _round(Fr(raw), True)
    cj = comps_raw if comps_raw is not None else (comps_json(comps) if comps is not None else None)
    spec = dict(function=function, comps=cj)
    ent = dict(lean_field=lean_name(name), family=name.split('/')[0], raw=raw, lit=dec(lit), arb_ball=x.str(30, radius=True), dir='up', kind='c',
               function=function, comps=cj, comps_sha256=hashlib.sha256(canon(spec).encode()).hexdigest())
    if chain is not None:
        cu = fr_of(chain.upper()); ru = fr_of(x.upper()); rel = (ru - cu)/cu if cu != 0 else Fr(0)
        ok = (abs(rel) <= tol) if two_sided else (Fr(0) <= rel <= tol)
        ent['regression'] = dict(chain=chain.str(20, radius=True), chain_src=chain_src, rel_raw_minus_chain='%.4e' % float(rel), tol='%.0e' % float(tol),
                                 rule=('|rel| <= tol' if two_sided else 'chain <= raw <= chain (1 + tol)') + (' -- ' + tol_note if tol_note else ''), ok=ok)
        assert ok, ('regression', name, float(rel))
    ent['cert_tag'] = '@cert file=%s key=fields/%s/raw raw=%r lit=%s dir=up kind=c' % (OUTREL, name, raw, ent['lit'])
    if extra: ent.update(extra)
    assert Fr(raw) >= fr_of(x.upper()) and lit >= Fr(raw) and lit >= 0
    assert name not in EXPORT, name
    if SUBX is not None:
        assert name in SUBX, ('field missing in the export', name)
        assert Fr(SUBX[name]['lit']) == lit and SUBX[name]['comps_sha256'] == ent['comps_sha256'], ('export literal/comps differ', name, SUBX[name]['lit'], dec(lit))
        lit = Fr(SUBX[name]['lit']); SUBST[name] = SUBX[name]['lit']
    EXPORT[name] = ent; return A(lit)
def node(name, x, side='up'):
    if side == 'up': lv = lit_up(x); y = A(lv); NODES[name] = dict(side='up', lit=dec(lv), raw=rstr(x))
    else: lv = lit_lo(x); y = A(lv); NODES[name] = dict(side='lo', lit=dec(lv), raw=rstr(x))
    return y

# ====================================================================== F1 orders needed at level 2 (new symbols: orders >= 4)
EX01 = json.load(open(EXP01))['fields']
BOX = {'core': Fr(11, 100), 'seg': Fr(15, 100), 'O': Fr(1, 2), 'ramp': Fr(1, 20)}
Asym = L.asym(Q_(1, 20))[0]; ords = set()
for (a, b), mons in T[2].items():
    for (m, i, r) in mons:
        for u in range(3): ords.add((i, r + u))
assert max(r for _, r in ords) <= 6
syms = set()
for key in ords:
    for lst in Asym[key].values():
        for c in lst: syms |= {str(s) for s in c.free_symbols}
F1NEW = sorted((s_[1], int(s_[2:])) for s_ in syms if s_.startswith('f') and int(s_[2:]) >= 4)
say('F1 symbols at level 2 (orders incl. Leibniz u <= 2):', sorted(syms), ' new (order >= 4):', F1NEW)
ctx.prec = PF
for bn, M0 in BOX.items():
    for kind, k in F1NEW:
        ctx.prec = PF; v = arb(g['_orig_sup'](kind, k, Q_(str(M0)), 600))
        y = field('F1/%s/%s%d' % (bn, kind, k), v, 'sup_{|p| <= %s} |d^%d/dp^%d %s| (weights_exact.sup_rat_arb, 600 cells)' % (M0, k, k, '(1+p^2)^-2' if kind == 'a' else '-3p(1+p^2)^-3'),
                  chain=v, chain_src='weights_exact.sup_rat_arb (same call)', tol=Fr(0))
        g['_F1'][(kind, k, Q_(str(M0)))] = (v, y, Fr(EXPORT['F1/%s/%s%d' % (bn, kind, k)]['lit']) if SUBX is None else Fr(SUBX['F1/%s/%s%d' % (bn, kind, k)]['lit']))
for bn, M0 in BOX.items():                                    # orders <= 3: the level-0/1 export literals (already in the replay's cache)
    for kind in 'ab':
        for k in range(4): assert g['_F1'][(kind, k, Q_(str(M0)))][2] == Fr(EX01['F1/%s/%s%d' % (bn, kind, k)]['lit'])
ctx.prec = PT
am = g['at_eval_mode']
for R_ in (RC, RS, RO): R_.At = am('lean', R_.M0q, R_.M1q, R_.Uq); R_.Ab = L.ab_honest(R_.At)
At_r_le = am('lean', RRM.M0R, RRM.M1R, RRM.UR); Abr_le = L.ab_honest(At_r_le)
At_o_le = am('lean', OLM.M0o, OLM.M1o, OLM.Uo)
FSUP_R = {'a1': (g['_F1'][('a', 1, Q_('1/20'))][1], g['_F1'][('a', 2, Q_('1/20'))][1]), 'b0': (g['_F1'][('b', 0, Q_('1/20'))][1], g['_F1'][('b', 1, Q_('1/20'))][1])}
FSUP_O = {'a1': (g['_F1'][('a', 1, Q_('1/2'))][1], g['_F1'][('a', 2, Q_('1/2'))][1]), 'b0': (g['_F1'][('b', 0, Q_('1/2'))][1], g['_F1'][('b', 1, Q_('1/2'))][1])}

# ====================================================================== HS (outer foot) field
ctx.prec = PF; LNX = arb(2).log(); HSv = arb(0)
for i in range(1200):                                         # weights_t2.py:161-171 verbatim (HS part)
    t = (arb(i)/1200).union(arb(i + 1)/1200); y = 350*(t*LNX).exp(); eo = y**-4*28/y
    e1 = -WT.S1_(t)/LNX; e2_ = -WT.S2_(t)/LNX**2
    u2 = 2*900*t**4*(1 - t)/((1 + 3*t + 6*t*t)*LNX**2) + 2*e2_ - 2*WT.KAP*e1
    HSv = max(HSv, (eo*u2*u2).upper())
HS = field('F4/HS', arb(HSv), 'sup_{t in [0,1]} eps om (2*900 t^4 (1-t)/((1+3t+6t^2) log2^2) - 2 S\'\'(t)/log2^2 + 10 S\'(t)/log2)^2, y = 350*2^t (h_s^2 = eps om (((eta_o^2)\'\' - 5 (eta_o^2)\')/eta_o)^2; weights_t2.py:161-171, 1200 cells)',
           chain=WRJ['outer_sups']['HS'], chain_src='weights_t2.json outer_sups.HS', tol=Fr(1, 10**30), two_sided=True, tol_note='same computation; chain JSON point radius 5e-324')
HF = g['HF']                                                  # level-0/1 export field F4/HF
ctx.prec = PT

# ====================================================================== alloc in arb (FINDING: weights_t2.alloc multiplies the sympy Rationals Q_(3,2), Q_(1,2) of
# its S33 products by arb; sympy returns a 15-digit sympy Float, which arb then reads as an exact decimal: those YC/used contributions (levels >= 2
# only, S33 = 0 at levels 0, 1) are rounded to ~15 digits, not outward).  alloc_arb = weights_t2.alloc verbatim with those two constants as arb.
def alloc_arb(data, C, j, chi=arb(1), q=arb(0), foot=None, YC=None, used=None):
    n = j + 2; M1 = data['M1']; fw = arb(0)
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt())
    YC = YC if YC is not None else {k: arb(0) for k in range(n + 1)}; used = [used if used is not None else arb(0)]
    def prod(c, a, x, b, y, key):
        ar, br, am = C[key]
        if x == n: a, x, b, y, ar, br = b, y, a, x, br, ar
        if y == n:
            d = A(WT.DFRAC)*am/(br*br); used[0] += d*b*b; YC[x] += c*c*a*a/(4*d)
        else:
            mu = br/ar; YC[x] += c*mu*a*a/2; YC[y] += c*b*b/(2*mu)
    for r, W_ in data['L4'].items():
        Wc = W_*sc
        prod(3, Wc, r, M1*sc, 3, ('L4', r, 3)); prod(1, Wc, r, M1*(WT.KAP*sc + q), 2, ('L4', r, 'k'))
        if foot is not None:
            assert r < n
            M1r_, etap_ = foot; cf = 2*M1r_*etap_; Wr = C[('foot', r)]; D_ = A(WT.DEL[3] if r == 3 else WT.DEL[2])
            YC[r] += cf*D_*Wc*Wc/Wr; fw += cf*Wr/(4*D_)
    if data['S33'] > 0:
        w = data['S33']; gq = (WT.KAP*sc + q)*w + sc*data.get('S33p', arb(0)); wz = sc*w; X3 = M1*sc; X2 = M1*(WT.KAP*sc + q)
        h32, h12 = A(Fr(3, 2)), A(Fr(1, 2))
        prod(h32, X3, 3, gq, 3, ('S33', 33)); prod(h32, X3, 3, wz, 4, ('S33', 34))
        prod(h12, X2, 2, gq, 3, ('S33', 23)); prod(h12, X2, 2, wz, 4, ('S33', 24))
        if foot is not None:
            M1r_, etap_ = foot; cf = M1r_*etap_; gr = C[('S33', 'foot3')]; D_ = A(WT.DEL[3])
            YC[3] += cf*D_*gq*gq/gr; fw += cf*gr/(4*D_)
            dl = C[('S33', 'foot4')]; used[0] += dl*wz*wz; fw += cf*cf/(4*dl)
    for k in YC: assert isinstance(YC[k], arb), ('non-arb coefficient', k, type(YC[k]))
    assert isinstance(used[0], arb) and isinstance(fw, arb)
    return YC, used[0], fw
# ====================================================================== 1. level-2 weights, Lean mode (weights_t2.py main(), j = 2)
j = 2; n = 4; CW = WRJ['levels']['2']
R2Q = Fr(1, 1000); amin_c, amin_s, amin_o = RC.amin, RS.amin, RO.amin; amin_r = g['amin_r']; e28 = g['e28']; dlo = g['dlo']
dC, dS, dO = RC.level(T, j), RS.level(T, j), RO.level(T, j)
for d_, R_ in ((dC, RC), (dS, RS), (dO, RO)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
FLOATDIAG = {}
for nm_, dd_, C_, ft_ in (('core', dC, CC, (M1r, etap)), ('seg', dS, CC, (M1r, etap)), ('O', dO, CO, None)):
    ya_, ua_, fa_ = alloc_arb(dd_, C_, j, foot=ft_); yb_, ub_, fb_ = WT.alloc(dd_, C_, j, foot=ft_)
    rr_ = [float(abs(fr_of(yb_[k].mid()) - fr_of(ya_[k].mid()))/fr_of(abs(ya_[k]).upper())) for k in range(n + 1) if ya_[k].upper() > 0]
    inside = all(ya_[k].overlaps(arb(yb_[k].mid())) for k in range(n + 1))
    FLOATDIAG[nm_] = dict(max_rel_mid_diff='%.3e' % max(rr_), chain_mid_inside_arb_ball=bool(inside), types=sorted(set(type(v).__name__ for v in yb_.values())))
say('FINDING check: weights_t2.alloc (chain) vs alloc_arb at level 2, Lean inputs:', FLOATDIAG)
YCc, uc, fw = alloc_arb(dC, CC, j, foot=(M1r, etap)); YCc = {k: dC['YC'][k] + YCc[k] for k in range(n + 1)}; used_c = dC['used'] + uc
bc_c = Fr(CW['core']['Bc']); ret_c = 2 - A(bc_c) - used_c/amin_c
CHK = {}
CHK['retained2>=r2'] = dict(ok=le(A(R2Q), ret_c), retained_lower=float(ret_c.lower()), r2=str(R2Q), bc_c=str(bc_c))
assert CHK['retained2>=r2']['ok']
YSRC = {}
def chain_pt(x): return A(lit_up(x))
Yc = chain_pt(CW['Ytilde']['Yc'])
if not le(YCc[3], Yc): Yc = A(lit_up(YCc[3]*A(1 + Fr(1, 10**12)))); YSRC['Yc'] = 'lean (ln2 widening)'
else: YSRC['Yc'] = 'chain point'
Yc = node('w/2/Yc', Yc)
Gc = WT.ghat(YCc, j, Yc, arb(0), arb(0), A(bc_c), amin_c); Gc = {k: node('w/2/Ghat_core/%d' % k, Gc[k]) for k in Gc}
fw = node('w/2/footw', fw); W33 = node('w/2/W33', dC['S33'])
YCs, us_, _ = alloc_arb(dS, CC, j, foot=(M1r, etap)); YCs = {k: dS['YC'][k] + YCs[k] for k in range(n + 1)}; used_s = dS['used'] + us_
YCo, uo, _ = alloc_arb(dO, CO, j); YCo = {k: dO['YC'][k] + YCo[k] for k in range(n + 1)}; used_o = dO['used'] + uo
KAP = WT.KAP; Z1o = RO.M1; ofoot = arb(0); MU = {}
for r, Wr in dO['L4'].items():
    mu = ratpt((dO['YC'][r] + 1)/(Z1o*Wr*Wr)); MU['L4/%d' % r] = mu
    YCo[r] += Z1o/2*mu*Wr*Wr; ofoot += Z1o/2*HF/mu
assert dO['S33'].lower() > 0
wO = dO['S33']; gO = KAP*wO
mu = ratpt((dO['YC'][3] + 1)/(Z1o*gO*gO)); MU['S33/g'] = mu; YCo[3] += Z1o/4*mu*gO*gO; ofoot += Z1o/4*HF/mu
dlF = A(WT.FOOT_RES)*amin_o/(wO*wO); cF = Z1o/2; ores = dlF*wO*wO; ofoot += cF*cF*HF/(4*dlF)
c3 = wO/6*3*Z1o; mu3 = ratpt((dO['YC'][3] + 1)/c3); MU['S33/hs3'] = mu3; YCo[3] += c3/2*mu3; ofoot += c3/2*HS/mu3
c2 = wO/6*KAP*Z1o; mu2 = ratpt((dO['YC'][2] + 1)/c2); MU['S33/hs2'] = mu2; YCo[2] += c2/2*mu2; ofoot += c2/2*HS/mu2
ofoot += wO/6*Z1o*(HS*HF).sqrt()
ofoot = node('w/2/outer_foot_N2', ofoot); ores_o = node('w/2/outer_foot_reserve', ores/amin_o)
Yt1 = chain_pt(CW['Ytilde']['plateau1']); Yt2 = chain_pt(CW['Ytilde']['plateau_O'])
if not (le(YCs[3], Yt1) and le(Yc, Yt1)):
    Yt1 = A(lit_up(max(YCs[3].upper(), Yc.upper())*A(1 + Fr(1, 10**12)))); YSRC['plateau1'] = 'lean (ln2 widening)'
else: YSRC['plateau1'] = 'chain point'
YSRC['plateau_O'] = 'chain point (zone [250,350] by the F3 field, segment route + halves)'
assert le(Yt1, Yt2) and le(YCo[3], Yt2)
Yt1 = node('w/2/plateau1', Yt1); Yt2 = node('w/2/plateau_O', Yt2)
rreq_c = A(R2Q); rreq_s = A(R2Q)*amin_c/amin_s
avail_s = 2 - used_s/amin_s - rreq_s; avail_o = 2 - used_o/amin_o - dlo
BC = {}
def pick_bc(name, chain_bc, avail):
    ok = le(A(chain_bc), avail) and fr_of(A(chain_bc).upper()) < fr_of(avail.lower())
    bc = chain_bc if ok else Fr(math.floor(fr_of(avail.lower())*10**6) - 1, 10**6)
    assert le(A(bc), avail); BC[name] = dict(chain=str(chain_bc), lean=str(bc), avail_lower=float(avail.lower())); return bc
bc_s = pick_bc('seg', Fr(str(CW['seg']['check']['bc'])), avail_s); bc_o = pick_bc('O', Fr(CW['O']['Bc']), avail_o)
Gs = WT.ghat(YCs, j, Yt1, arb(0), arb(0), A(bc_s), amin_s); Go = WT.ghat(YCo, j, Yt2, arb(0), arb(0), A(bc_o), amin_o)
bc_r = Fr(137, 100); assert Fr(CW['ramp']['Bc']) == bc_r
slack_r = node('w/2/ramp_slack', 2 - A(bc_r) - used_c/amin_r, side='lo'); assert slack_r.lower() >= 0
Gr = WT.ghat(YCc, j, Yc, arb(0), arb(0), A(bc_r), amin_r); Gr = {k: node('w/2/Ghat_ramp/%d' % k, Gr[k]) for k in Gr}
node('w/2/retained_core', ret_c, side='lo'); node('w/2/used_core', used_c/amin_c)
REGW = {}
def regw(nm, mine, ch):
    a_, b_ = fr_of(mine.upper()), fr_of(ch.upper()); REGW[nm] = '%.3e' % float((a_ - b_)/b_) if b_ else 'chain 0'
for k in range(3): regw('Ghat_core/%d' % k, Gc[k], CW['core']['Ghat'][str(k)]); regw('Ghat_ramp/%d' % k, Gr[k], CW['ramp']['Ghat'][str(k)])
regw('footw', fw, CW['core']['footw']); regw('W33', W33, CW['core']['S33']); regw('outer_foot_N2', ofoot, CW['O']['outer_foot_N2'])
regw('YCo3', YCo[3], CW['O']['YC']['3']); regw('YCs3', YCs[3], CW['seg']['YC']['3']); regw('YCc3', YCc[3], CW['core']['YC']['3'])
REGW['ramp_slack(lower)'] = '%.3e' % float((fr_of(slack_r.lower()) - fr_of(CW['ramp']['slack'].lower()))/fr_of(CW['ramp']['slack'].lower()))
say('level 2 weights (Lean mode): Ghat_core %s footw %.10g W33 %.10g slack %.10g retained %.6g ofoot %.6g | Ytilde %s | bc %s' % (
    {k: '%.12g' % float(v.upper()) for k, v in Gc.items()}, float(fw.upper()), float(W33.upper()), float(slack_r.lower()), float(ret_c.lower()), float(ofoot.upper()), YSRC, BC))
say('level 2 weights vs chain (rel):', REGW)

# ====================================================================== 2. zones (Lean routes)
PI_HI = g['PI_HI']; S_, S1_ = WT.S_, WT.S1_
def zone_crude_gen(ya, yb, parts, Ya, Yb, amin_z, rreq, rise, halves_b=False, s33rise=None, s33b=None):
    """one-cell crude route: chi, sqrt(chi) in [0,1], q <= pi (15/8)/ell (ell >= 1 - ya/yb); single rational B_c; optional halves on side b
    and the [50,60] S33 weight rise (S33 in [w_c, w_s], S33' <= |w_s - w_c| (15/8)/ell)."""
    ya, yb = A(ya), A(yb); ell_lo = 1 - ya/yb; qmax = A(PI_HI)*A(Fr(15, 8))/ell_lo
    YC = {k: arb(0) for k in range(n + 1)}; used = arb(0); z4 = arb(0)
    for (dd_, C_, ft, side) in parts:
        if s33rise is not None:
            dd_ = dict(dd_); wc_, ws_ = s33rise; dd_['S33'] = wc_.union(ws_); dd_['S33p'] = arb(0).union(abs(ws_ - wc_)*A(Fr(15, 8))/ell_lo)
        if s33b is not None and side == 'b':                  # R-2 (L2b): side-b S33 weight w_b in [w_S, w_O], w_b' in [0, 5 (w_O - w_S)/ell]
            dd_ = dict(dd_); wlo_, whi_ = s33b; dd_['S33'] = wlo_.union(whi_); dd_['S33p'] = arb(0).union(5*abs(whi_ - wlo_)/ell_lo)
        if side == 'one': chi, q = arb(1), arb(0)
        else: chi, q = ball(0, 1), arb(0).union(qmax)
        YC, used, _ = alloc_arb(dd_, C_, j, chi=chi, q=q, foot=ft, YC=YC, used=used)
        for k in range(n + 1): YC[k] = YC[k] + chi*dd_['YC'][k]
        used = used + chi*dd_['used']
        if side == 'b' and halves_b: YC, z4 = halves(dd_, chi, q, YC)
    if rise: Yt = Yb; Yp = abs(Yb - Ya)*A(Fr(15, 8))/ell_lo; Ypp = abs(Yb - Ya)*6/ell_lo**2; Ylo = Ya
    else: Yt = Ylo = Yb; Yp = Ypp = arb(0)
    avail = 2 - (used + z4)/amin_z - rreq
    if avail.lower() <= 0: return dict(ok=False, why='budget', avail=float(avail.lower()))
    bcq = Fr(math.floor(fr_of(avail.lower())*10**6) - 1, 10**6); assert le(A(bcq), avail)
    Gz = WT.ghat(YC, j, Yt, Yp, Ypp, A(bcq), amin_z)
    okG = all(le(ya**-4*Gz[k], e28*Gc[k]) for k in range(j + 1))
    ratio = max(float((ya**-4*Gz[k]/(e28*Gc[k])).upper()) for k in range(j + 1))
    okY = le(YC[j + 1], Ylo)
    return dict(ok=okG and okY, okG=okG, okY=okY, rate_ratio=ratio, Ycoef_sup=float(YC[j + 1].upper()), Ytilde_min=float(Ylo.lower()), bc=str(bcq),
                avail_lower=float(avail.lower()), z4_half_over_amin=float((z4/amin_z).upper()))
def halves(dd, chi, q, YC):
    """the six outer-foot base halves on side b (DESIGN_L2 §1, form [hand]; WP23b l2_kill.py halves()); mu fixed at O = the O-plateau rationals"""
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt()); mr = dd['M1']/Z1o
    for r in dO['L4']: YC[r] = YC[r] + Z1o/2*MU['L4/%d' % r]*chi*dd['L4'][r]**2
    w = dd['S33']; gg = (KAP*sc + q)*w + sc*dd.get('S33p', arb(0))     # R-2 (L2b): full g = (kap sqrt(chi2) + q) w_b + sqrt(chi2) w_b' in (H3)
    YC[3] = YC[3] + Z1o/4*MU['S33/g']*gg*gg
    z4 = dlF*chi*w*w
    YC[3] = YC[3] + (dO['YC'][3] + 1)/2*chi*mr*mr
    YC[2] = YC[2] + (dO['YC'][2] + 1)/2*(sc + q/KAP)**2*mr*mr
    return YC, z4
PA, PS, P2 = (dC, CC, (M1r, etap)), (dS, CC, (M1r, etap)), (dO, CO, None)
PSb = (dS, CO, None)                                          # segment data on side b with the O constants (L(iii)), Lean route
wc, ws = dC['S33'], dS['S33']; assert ws.lower() > wc.upper()
ZON = {}
ZON['rise_40_50'] = zone_crude_gen(40, 50, [PA + ('one',)], Yc, Yt1, amin_c, rreq_c, True)
ZON['S33_50_60'] = zone_crude_gen(50, 60, [PA + ('one',)], Yt1, Yt1, amin_c, rreq_c, False, s33rise=(wc, ws))
ZON['rise_175_250'] = zone_crude_gen(175, 250, [PS + ('one',)], Yt1, Yt2, amin_s, rreq_s, True)
ZON['chi_250_350_seg_halves'] = zone_crude_gen(250, 350, [PS + ('a',), PSb + ('b',)], Yt2, Yt2, amin_s, rreq_s, False, halves_b=True, s33b=(ws, dO['S33']))
ZON['plateau_60_175'] = dict(ok=all(le(A(60)**-4*Gs[k], e28*Gc[k]) for k in range(j + 1)) and le(YCs[3], Yt1),
                             rate_ratio=max(float((A(60)**-4*Gs[k]/(e28*Gc[k])).upper()) for k in range(j + 1)))
ZON['O_350_700'] = dict(ok=all(le(A(350)**-4*Go[k], e28*Gc[k]) for k in range(j + 1)) and le(YCo[3], Yt2),
                        rate_ratio=max(float((A(350)**-4*Go[k]/(e28*Gc[k])).upper()) for k in range(j + 1)), Yo_over_Ytilde_O=float((YCo[3]/Yt2).upper()))
for k_, v_ in ZON.items(): say('level 2 zone %-24s %s' % (k_, v_))

# ---- F3: [250,350] z_3^2 coefficient, segment route + halves (L2b, review R_L2S F-2/R-2): side-b S33 weight w_b continuous on P2:
#      w_b = w_S for t <= 4/5, w_S + (w_O - w_S)(5t - 4) on [4/5, 1]; w_b' = 5 (w_O - w_S)/log(7/5) on (4/5, 1], 0 before.
#      side a: as in d1_export_L2 (segment data + P1 constants + ramp foot; quadratic form in (sqrt chi, q), foot part / log 2).
#      side b: its w-INDEPENDENT quadratic form in (sqrt chi_b, q) + K_g g(t)^2, g = (kap sqrt chi_b + q) w_b + sqrt chi_b w_b',
#      K_g = (3/2)/(2 mu33) + (1/2)/(2 mu23) + Z1 mu_g/4 (the three g^2 products: S33 (3,3), S33 (2,3) at the O constants, half (H3)).
assert WT.KAP == 5
def fside(dd, C_, hasfoot, hb, chi, q, e):
    chi, q = A(chi), A(q); YC = {k: arb(0) for k in range(n + 1)}
    YC, used, _ = alloc_arb(dd, C_, j, chi=chi, q=q, foot=(M1r, A(e)) if hasfoot else None, YC=YC)
    for k in range(n + 1): YC[k] = YC[k] + chi*dd['YC'][k]
    if hb: YC, _ = halves(dd, chi, q, YC)
    return YC[3]
ctx.prec = PF
wSb, wOb = dS['S33'], dO['S33']; DWb = wOb - wSb; assert DWb.lower() > 0
def _mu(key): ar_, br_, _ = CO[key]; return br_/ar_
KG = A(Fr(3, 2))/(2*_mu(('S33', 33))) + A(Fr(1, 2))/(2*_mu(('S33', 23))) + Z1o/4*MU['S33/g']
def fside_b(chi, q, w, wp):
    AA = lambda x: x if isinstance(x, arb) else A(x)
    dd = dict(dS); dd['S33'] = AA(w); dd['S33p'] = AA(wp)
    return fside(dd, CO, False, True, chi, q, 0)
def gfun(sc, q, w, wp): return (KAP*sc + q)*w + sc*wp
DEC3 = {}
for s, hf in (('a', True), ('b', False)):
    ctx.prec = PF
    if s == 'a': f = lambda chi, q, e: fside(dS, CC, True, False, chi, q, e)
    else: f = lambda chi, q, e: fside_b(chi, q, wSb, 0) - KG*gfun(A(chi).sqrt(), A(q), wSb, 0)**2   # w-independent part
    A0, C0 = f(1, 0, 0), f(0, 1, 0); B0 = f(1, 1, 0) - A0 - C0
    if hf:
        A1 = f(1, 0, 1) - A0; C1 = f(0, 1, 1) - C0; B1 = f(1, 1, 1) - A0 - B0 - C0 - A1 - C1
    else: A1 = B1 = C1 = arb(0)
    for chi, q, e in ((Fr(1, 4), Fr(3), Fr(0)), (Fr(9, 10), Fr(3, 10), Fr(27, 10)), (Fr(1, 100), Fr(7), Fr(1)), (Fr(1, 2), Fr(1, 2), Fr(1, 2)), (Fr(3, 7), Fr(11, 5), Fr(13, 6))):
        ee = e if hf else 0; sc = A(chi).sqrt(); rq = (A0 + A(ee)*A1)*A(chi) + (B0 + A(ee)*B1)*sc*A(q) + (C0 + A(ee)*C1)*A(q)**2
        if s == 'a':
            lhs = f(chi, q, ee); rhs = rq
            assert abs(lhs - rhs).upper() <= abs(lhs).upper()*A(Fr(1, 10**9)), ('F3 quadratic-form decomposition', s, chi, q, e, lhs, rhs)
        else:                                                  # side b: full cell function at several (w, w') = quadratic form + K_g g^2
            for wv, wpv in ((wSb, arb(0)), (wOb, arb(0)), (wSb + DWb/3, 5*DWb/(A(350)/A(250)).log()), (wOb, 5*DWb/(A(350)/A(250)).log()), (2*wOb, A(Fr(7, 3)))):
                lhs = fside_b(chi, q, wv, wpv); rhs = rq + KG*gfun(sc, A(q), wv, wpv)**2
                assert abs(lhs - rhs).upper() <= abs(lhs).upper()*A(Fr(1, 10**9)), ('F3 side-b decomposition', chi, q, wv, wpv, lhs, rhs)
    for nm_, v in (('A', A0), ('B', B0), ('C', C0), ('A1', A1), ('B1', B1), ('C1', C1)):
        zero_b = s == 'b' and nm_ in ('B', 'C') and v.contains(0) and abs(v).upper() <= 1e-6    # side b: the (sqrt chi, q) cross and q^2 parts
        # are all in K_g g^2 (exact 0 up to cancellation radius); the literal |v|^+ >= v is kept (safe side, sqrt chi q, q^2 >= 0)
        assert isinstance(v, arb) and v.upper() >= 0 and (zero_b or fr_of(v.lower()) >= -fr_of(abs(v).upper())*Fr(1, 10**9) - Fr(1, 10**25)), ('negative F3 coefficient', s, nm_, v)
    DEC3[s] = dict(A=lit_coef(A0), Af=lit_coef(A1*A(Fr(15, 8))), B=lit_coef(B0), Bf=lit_coef(B1*A(Fr(15, 8))), C=lit_coef(C0), Cf=lit_coef(C1*A(Fr(15, 8))))
    say('F3 side %s: %s' % (s, {k: dec(v) for k, v in DEC3[s].items()}))
assert KG.lower() > 0
DEC3['g'] = dict(Kg=lit_coef(KG), wS=lit_coef(wSb), dW=lit_coef(DWb))
say('F3 side b g-part: K_g %s (arb %s), w_S %s, w_O - w_S %s (w_O %s)' % (dec(DEC3['g']['Kg']), KG.str(15), dec(DEC3['g']['wS']), dec(DEC3['g']['dW']), wOb.str(15)))
ctx.prec = PF
PI = arb.pi(); LN2 = arb(2).log(); ELL = (A(350)/A(250)).log()
def clip01(x): return arb(0).union(arb(x.upper())) if x.lower() < 0 else x
T45 = Fr(4, 5)
def wb_cell(t, wS_, dW_, tq=None):
    """w_b, w_b' on a t-ball (w_b' = 0 for t <= 4/5); tq = the exact rational point when t is a point (decides the side of 4/5 exactly)"""
    if tq is not None:
        return wS_ + dW_*A(max(Fr(0), 5*tq - 4)), (arb(0) if tq <= T45 else 5*dW_/ELL)
    u = 5*t - 4
    if fr_of(u.upper()) <= 0: r = arb(0)
    elif fr_of(u.lower()) >= 0: r = u
    else: r = arb(0).union(arb(u.upper()))
    wp1 = 5*dW_/ELL
    if fr_of(t.upper()) <= T45: wp = arb(0)
    elif fr_of(t.lower()) > T45: wp = wp1
    else: wp = arb(0).union(wp1)
    return wS_ + dW_*r, wp
def Yfun(t, tq=None):
    th = PI/2*S_(t); ca, sa = clip01(th.cos()), clip01(th.sin()); q = PI*abs(S1_(t))/ELL; v = arb(0)
    for s, sc in (('a', ca), ('b', sa)):
        d = DEC3[s]; v += (A(d['A']) + A(d['Af'])/LN2)*sc*sc + (A(d['B']) + A(d['Bf'])/LN2)*sc*q + (A(d['C']) + A(d['Cf'])/LN2)*q*q
    gd = DEC3['g']; wl, wpl = wb_cell(t, A(gd['wS']), A(gd['dW']), tq)
    v += A(gd['Kg'])*gfun(sa, q, wl, wpl)**2
    return v
def ysup3(NC):
    best = arb(0); arg = None
    for i in range(NC):
        v = Yfun((arb(i)/NC).union(arb(i + 1)/NC))
        if v.upper() > best: best = v.upper(); arg = i
    return arb(best), arg
best3, arg3 = ysup3(CLA.nc3); reg64, _ = ysup3(64)
PTMAX = max((Yfun(A(Fr(kk, 2000)), Fr(kk, 2000)) for kk in range(2001)), key=lambda v: fr_of(v.upper())); assert le(PTMAX, best3)   # point values (diagnostic: how tight the cell cover is)
# fidelity vs the direct cell function (alloc with exact etap, exact w_b, w_b', prec 200) at 201 points
ctx.prec = PF; _etx = A(Fr(15, 8))/LN2; PTS = []
for kk in range(201):
    t = A(Fr(kk, 200)); th = PI/2*S_(t); ca, sa = clip01(th.cos()**2), clip01(th.sin()**2); q = PI*abs(S1_(t))/ELL
    wv, wpv = wb_cell(t, wSb, DWb, Fr(kk, 200)); ddb = dict(dS); ddb['S33'] = wv; ddb['S33p'] = wpv
    YC = {k: arb(0) for k in range(n + 1)}
    YC, _, _ = alloc_arb(dS, CC, j, chi=ca, q=q, foot=(M1r, _etx), YC=YC)
    YC, _, _ = alloc_arb(ddb, CO, j, chi=sa, q=q, foot=None, YC=YC)
    for k in range(n + 1): YC[k] = YC[k] + ca*dS['YC'][k] + sa*dS['YC'][k]
    YC, _ = halves(ddb, sa, q, YC)
    mine = Yfun(t, Fr(kk, 200)); rel = (fr_of(mine.upper()) - fr_of(YC[3].upper()))/fr_of(YC[3].upper())
    assert mine.upper() >= YC[3].lower() and abs(rel) <= Fr(1, 10**10), ('F3 point fidelity', kk, float(rel))
    PTS.append(float(rel))
KJ = json.load(open(F2RISE)); assert KJ['N'] == 512
k512 = KJ['rows']['lin/t0=4/5']['supY']
y3 = field('F3/zone_250_350/2/Ycoef_sup', best3,
           ('level 2, y in [250,350], t = log(y/250)/log(7/5): sup_{t in [0,1]} sum_{s=a,b} (A_s + Af_s/log 2) chi_s(t) + (B_s + Bf_s/log 2) sqrt(chi_s(t)) q(t) '
            '+ (C_s + Cf_s/log 2) q(t)^2 + Kg g(t)^2, g = (5 sqrt(chi_b(t)) + q(t)) wb(t) + sqrt(chi_b(t)) wb1(t), wb = wS + dW max(0, 5t - 4), '
            'wb1 = 0 for t <= 4/5 and 5 dW/log(7/5) for t > 4/5, '
            'chi_a = cos^2(pi/2 S(t)), chi_b = sin^2(pi/2 S(t)), q = pi |S\'(t)|/log(7/5), S = t^3(10-15t+6t^2); '
            'side a = segment data + P1 constants + ramp foot; side b = SEGMENT data + P2 (O) constants + the six outer-foot base halves (DESIGN_L2 §1) '
            'with the continuous side-b S33 weight w_b (R_L2S F-2): its w-independent quadratic form (row b) + Kg g^2 (row g); '
            'comps = [side, A, Af, B, Bf, C, Cf] for a, b and [g, Kg, wS, dW]; %d cells' % CLA.nc3),
           comps_raw=[[s, dec(DEC3[s]['A']), dec(DEC3[s]['Af']), dec(DEC3[s]['B']), dec(DEC3[s]['Bf']), dec(DEC3[s]['C']), dec(DEC3[s]['Cf'])] for s in ('a', 'b')]
                     + [['g', dec(DEC3['g']['Kg']), dec(DEC3['g']['wS']), dec(DEC3['g']['dW'])]],
           extra=dict(cells=CLA.nc3, argmax_cell=arg3, Ytilde_O_lit=NODES['w/2/plateau_O']['lit'], sup_64_cells=reg64.str(15), max_at_2001_points=PTMAX.str(15),
                      point_fidelity_201=dict(rel_min='%.3e' % min(PTS), rel_max='%.3e' % max(PTS)), Kg_arb=KG.str(20), wS_arb=wSb.str(20), wO_arb=wOb.str(20),
                      review_f2_rise_512=dict(value=k512, src='writeup/lean_wp/R_L2S/out/f2_rise_N512.json rows.lin/t0=4/5.supY (chain-mode data, exact mu)')))
Y3room = fr_of(Yt2.lower())/fr_of(y3.upper()) - 1
EXPORT['F3/zone_250_350/2/Ycoef_sup']['Ytilde_check'] = dict(ok=le(y3, Yt2), room='%.4e' % float(Y3room))
assert le(y3, Yt2)
say('F3 [250,350] lvl2 (seg+halves, w_b rise from t=4/5): %d cells %s (argmax cell %s), 64 cells %s, max over 2001 points %s, review chain-mode 512 %.10g; Ytilde_O %s room %.4f; point fidelity rel [%.2e, %.2e]' % (
    CLA.nc3, best3.str(15), arg3, reg64.str(12), PTMAX.str(12), k512, NODES['w/2/plateau_O']['lit'], float(Y3room), min(PTS), max(PTS)))
ctx.prec = PT

# ====================================================================== 3. ramp level 2 (Lean coefficient lists on the chain's 1200 ramp cells)
ctx.prec = PF
D_, D3_ = RRM.build_D(); NR = int(L.load(C + '/out/ramp_rep.json')['N']); ctx.prec = PF
CR = RRM.Cells(NR, D_, D3_)
RAMPFN = ('sup_{t in [0,1]} (sum_(m,q) c_mq |D[m,q](t)|) * eps om y^(2M-1)/W(y + 2.2490776515), y = 14*2^t, eps = y^-4, om = 28/y, '
          'W(x) = (1+x^2)^-2, D[m,q] = (d/ds - 1)^q rem_m (ramp_rep.build_D; Ls = log 2 symbolic)')
PLAINFN = 'sup_{t in [0,1]} sum_(m,q) c_mq |D[m,q](t)| (per eps om; ramp_rep.sup_plain, chain cells), y = 14*2^t, D[m,q] = (d/ds - 1)^q rem_m (log 2 symbolic)'
YOUNGFN = ('sup_{t in [0,1]} ((sum_(m,q) c_mq |D3[m,q](t)|)/(10 - 15t + 6t^2))^2 eps om y^(2M-1)/W(y + 2.2490776515), D3 = D/t^3 (polynomial), y = 14*2^t')
R2c = RRJ['2']; RL2 = g['_cp'](R2c)
ctx.prec = PT
jf_J, cls_J = RRM.level_terms(2, T, At_r_le, Abr_le, 'J')
jf_I, cls_I = RRM.level_terms(2, T, At_r_le, Abr_le, 'IBP')
ctx.prec = PF
def tabd(d): return {str(m): v for m, v in d.items()}
for k in range(j + 1):
    cl = []
    for key in jf_J:
        tag, pr = key
        if tag != 'pairs': continue
        x, y = pr
        if x == y == k: cl += list(jf_J[key])
        elif k in pr: cl += [(c*A(Fr(1, 2)), kk) for c, kk in jf_J[key]]
    ml = merge(cl); ca = comps_arb(ml); gG = lit_coef(Gr[k]); yC = lit_coef(YCc[3]) if k == j else Fr(0)
    tb = {}
    for m in RRM.STIR[k]:
        best = arb(0)
        for i in range(CR.N):
            v = (CR.prof(i, ca)*CR.cw[i][m] + (A(gG)*CR.G[i] + (A(yC)*CR.rho[i] if k == j else 0))*CR.cy[i][m]).upper()
            if v > best: best = v
        nm = 'F2/ramp/2/q/%d/%d' % (k, m)
        fn = RAMPFN.replace('sup_{t', 'q-table k=%d, M=%d: sup_{t' % (k, m)) + ('; plus extra(t) y^(2M-1)/W with extra = Ghat %s * eps om S(t)^2%s'
             % (dec(gG), (' + YC %s * eps om |(S^2)\'\'/log2^2 - 10 (S^2)\'/log2|/2' % dec(yC)) if k == j else ''))
        tb[str(m)] = field(nm, arb(best), fn, comps=ml, chain=R2c['q'][str(k)][str(m)], chain_src='ramp_rep.json res.2.q.%d.%d' % (k, m),
                           tol_note='Lean coefficients (F1 literals, d9 ln 2 through the foot) >= chain', extra=dict(extra_coefs=dict(Ghat=dec(gG), YC=dec(yC))))
    RL2['q'][str(k)] = tb
c0 = jf_I.get(('top', (j, n)), []); c2 = jf_I.get(('top', (j, j)), [])
ml0, ml2 = merge(c0), merge(c2)
tabY = RRM.sup_tab(CR, comps_arb(ml0), j, 'young'); tab2 = RRM.sup_tab(CR, comps_arb(ml2), j)
RL2['topY'] = {str(m): field('F2/ramp/2/topY/%d' % m, arb(v), 'top pair IBP Young part (c0 = cutoff coefficient of z_2 z_4), M=%d: ' % m + YOUNGFN, comps=ml0,
                             chain=R2c['topY'][str(m)], chain_src='ramp_rep.json res.2.topY.%d' % m, tol=Fr(2, 10**9), tol_note='squared table') for m, v in tabY.items()}
RL2['top2'] = {str(m): field('F2/ramp/2/top2/%d' % m, arb(v), "top pair IBP 1/2 c'' jet-free part, M=%d: " % m + RAMPFN, comps=ml2,
                             chain=R2c['top2'][str(m)], chain_src='ramp_rep.json res.2.top2.%d' % m) for m, v in tab2.items()}
def ramp_classes(cls, tagsel, chainlist, pref):
    keys = [kk for kk in sorted(cls, key=lambda kv: (kv[0], kv[1], str(kv[2]))) if kk[0] == tagsel]
    assert len(keys) == len(chainlist), (pref, len(keys), len(chainlist))
    out = []
    for key, ent in zip(keys, chainlist):
        tag, I, ft = key; assert list(I) == [int(x) for x in ent['I']] and ft == ent['ft'], (key, ent['I'], ent['ft'])
        lst = cls[key]; ml = merge([(e['c'], e['k']) for e in lst]); ca = comps_arb(ml)
        nm = 'F2/ramp/2/%s%s%s' % (pref, ''.join(str(x) for x in I), ft or ''); e2 = g['_cp'](ent)
        if ent['handler'] == 'pair':
            x, y = I
            e2['data'] = {}
            for kk, tb in ent['data'].items():
                tab = RRM.sup_tab(CR, ca, int(kk))
                e2['data'][kk] = {str(m): field('%s/data/%s/%d' % (nm, kk, m), arb(v), 'class %s data k=%s M=%d: ' % (list(I), kk, m) + RAMPFN, comps=ml,
                                                chain=tb[str(m)], chain_src='ramp_rep.json res.2.classes_%s[I=%s].data.%s.%d' % ('J' if tagsel == 'pairs' else 'IBP', list(I), kk, m)) for m, v in tab.items()}
            if ent.get('young') is not None:
                tab = RRM.sup_tab(CR, ca, x, 'young')
                e2['young'] = {str(m): field('%s/young/%d' % (nm, m), arb(v), 'class %s young M=%d: ' % (list(I), m) + YOUNGFN, comps=ml, chain=ent['young'][str(m)],
                                             chain_src='ramp_rep.json res.2.classes_J[I=%s].young.%d' % (list(I), m), tol=Fr(2, 10**9), tol_note='squared table') for m, v in tab.items()}
        elif ent['handler'] == 'phi':
            e2['sup_w'] = field(nm + '/sup_w', arb(RRM.sup_plain(CR, ca)), 'class %s (phi, %s): ' % (list(I), tag) + PLAINFN, comps=ml, chain=ent['sup_w'],
                                chain_src='ramp_rep.json res.2.classes_%s[I=%s].sup_w' % ('J' if tagsel == 'pairs' else 'IBP', list(I)))
        elif ent['handler'] == 'ibp223':
            dcomps = []
            for e in lst:
                tj = RRM.top_jet(e['i'], e['R'], e['X']); assert tj == ft
                f_, fp = FSUP_R[tj]; m, q = e['k']
                dcomps += [(e['c_nof']*f_, (m, q + 1)), (e['c_nof']*f_*4, (m, q)), (e['c_nof']*fp*A(RRM.M1R), (m, q))]
            mld = merge(dcomps)
            e2['sup_dw'] = field(nm + '/sup_dw', arb(RRM.sup_plain(CR, comps_arb(mld))), 'class %s (ibp223, %s, top jet %s) sup |kappa\'|/(eps om): ' % (list(I), tag, ft) + PLAINFN
                                 + '; c_mq = merged |c| f_sup (D[m,q+1] + 4 D[m,q]) + |c| f\'_sup M1R D[m,q] (ramp_rep.py ibp223, F1 ramp-box literals)', comps=mld,
                                 chain=ent['sup_dw'], chain_src='ramp_rep.json res.2.classes_%s[I=%s,ft=%s].sup_dw' % ('J' if tagsel == 'pairs' else 'IBP', list(I), ft))
        else: raise SystemExit('ramp handler %s' % ent['handler'])
        out.append(e2)
    return out
RL2['classes_J'] = ramp_classes(cls_J, 'pairs', R2c['classes_J'], 'cls')
RL2['classes_IBP'] = ramp_classes(cls_I, 'top', R2c['classes_IBP'], 'top')
say('F2 ramp level 2: %d fields' % sum(1 for k in EXPORT if k.startswith('F2/ramp/2/')))
# ---- infl_tab(2), C_eta
ctx.prec = PF
INFL2 = {m: field('F2/infl_tab/2/%d' % m, v, 'infl_tab(2) M=%d: sup_{t in [0,1]} |(S^2)\'(t)/log 2 * om| y^(2M-1)/W(y + 2.2490776515), y = 14*2^t (assembly_arb.infl_tab, 1500 cells)' % m)
         for m, v in g['_infl'][2].items()}
ctx.prec = PF; LCE = arb(2).log(); best = arb(0)
for i in range(4000):                                         # weights_exact.py:334-340 verbatim
    t = (arb(i)/4000).union(arb(i + 1)/4000); Sv = t**3*(10 - 15*t + 6*t**2); S1 = 30*t**2 - 60*t**3 + 30*t**4; S2 = 60*t - 180*t**2 + 120*t**3
    v = abs(-5*Sv*S1/LCE + S1**2/(LCE*LCE) + Sv*S2/(LCE*LCE)).upper()
    if v > best: best = v
CETA = field('F2/C_eta', arb(best), 'C_eta = sup_{t in [0,1]} |-5 S S\'/log 2 + S\'^2/log^2 2 + S S\'\'/log^2 2| (weights_exact.py:334-340, 4000 cells)',
             chain=AS.CE, chain_src='weights_exact.json C_eta (assembly_arb.CE)', tol=Fr(1, 10**30), two_sided=True, tol_note='same computation')
ctx.prec = PT

# ====================================================================== 4. outer annulus, level 2 (Lean coefficient lists on outer_L2 cells)
ctx.prec = PF
Do, DEo, D3o = OLM.build(); NO = int(ORJ['N']); ctx.prec = PF; CO_ = OLM.Cells(NO, Do, DEo, D3o)
OS = ORJ['sups']
def osup(nm, fn_, key, desc):
    return field('F4/outer/%s' % nm, arb(CO_.sup(lambda i: CO_.aux[i][key]*CO_.eo[i])), desc, chain=OS[fn_],
                 chain_src='outer_L2.json sups.%s' % fn_, tol=Fr(1, 10**15), two_sided=True, tol_note='same cell computation; differences <= 1e-16 from ball radius rounding order')
SUP_E1 = osup('sup_e1', 'e1', 'e1', 'sup_{t in [0,1]} eps om |(e/(eps om))\' - 5 e/(eps om)|, e/(eps om) = t(1-t)^4 (s-derivative, log 2 symbolic), y = 350*2^t (outer_L2.Cells aux e1, 1200 cells)')
SUP_E2 = osup('sup_e2_over_theta', 'e2', 'e2', 'sup_{t in [0,1]} eps om (1-t)^5 (= e^2/theta_*, e = eps om t(1-t)^4, theta_* = eps om t^2(1-t)^3), y = 350*2^t (outer_L2.Cells aux e2)')
SUP_TQ = osup('sup_thetaQ', 'thetaQ', 'thQ', 'sup_{t in [0,1]} eps om t^4/(1+3t+6t^2)^2 (= theta_*^2/(Theta eps om); outer_L2.Cells aux thQ)')
SUP_T2 = osup('sup_theta_pp', 'theta_pp', 'th2', 'sup_{t in [0,1]} |(eps om theta_*)\'\'|, theta_*/(eps om) = t^2(1-t)^3 (s-derivatives, log 2 symbolic; outer_L2.Cells aux th2)')
SUPRHO = g['SUPRHO']                                          # level-0/1 export field F4/outer/sup_rho
OUTFN = 'sup_{t in [0,1]} (sum_(m,q) c_mq |Do[m,q](t)|) eps om, y = 350*2^t, Do[m,q] = (d/ds - 1)^q rem_m of eta_o^2 = (1-S)^2 (outer_L2.build; log 2 symbolic)'
ENVFN = 'sup_{t in [0,1]} sum_(m,q) c_mq |DoE[m,q](t)|, DoE = Do/(t(1-t)^4) (polynomial; outer_L2.supEnv: K with |w| <= K e, e = eps om t(1-t)^4)'
# L2c: outer_L2.level_classes verbatim except the eps-derivative factor 4**p (ramp_rep.py:132 form; ROUTE_OUT2 §1)
def level_classes_4p(j, T_, At):
    n = j + 2; cls = {}
    for (a, b), mons in T_[j].items():
        if (a, b) == (n, n): continue
        if j < 2 or b <= j: wts = [((a, b), 0, Q_(1))]; route = 'direct'
        elif a == b: wts = [((j, n), 0, Q_(1)), ((j, j), 2, Q_(1, 2))]; route = 'P(i): IBP top pair'
        elif a == j: wts = [((j, j), 1, Q_(1, 2))]; route = 'P(i): IBP (j,j+1)'
        else: wts = [((a, j), 1, Q_(1)), ((a + 1, j), 0, Q_(1))]; route = 'T4: one IBP'
        for (m, i, r), co in mons.items():
            if m == 0: continue
            if route == 'T4: one IBP': assert m <= 1, ('T4 needs c in C^1', j, (a, b), m)
            for pr, d, v in wts:
                for p, q, u, mult in OLM.leib(d):
                    R = r + u; c0 = A(v*mult*4**p*co); assert c0 >= 0
                    for X, val in At[(i, R)].items():
                        I, fac = OLM.fold(list(pr) + list(X))
                        ft = RRM.top_jet(i, R, X) if sorted(I) == [2, 2, 3] and X == (3,) else None
                        cls.setdefault((I, ft), []).append(dict(c=c0*val*fac, c_nof=c0*fac, k=(m, q), i=i, R=R, X=X, pr=pr, src=(a, b), route=route))
    return cls
assert sha(ADD) == ADD_SHA, 'addendum certificate changed'
ADJ = json.load(open(ADD)); assert ADJ['all_ok']
def _ball(s_):
    mid, rad = s_.strip('[]').split('+/-'); return A(Fr(mid.strip())) + arb(0, float(rad))
ADS = {k: _ball(v['ball']) for k, v in ADJ['class_sups_with4p'].items()}
OPAR = {k: Fr(v) for k, v in ADJ['params'].items()}
assert OPAR == dict(mu02=Fr(131, 20), mu12=Fr(463, 100), dl24=Fr(423, 10000), mu=Fr(131, 1000), dlT5=Fr(93, 10**7)), OPAR
ctx.prec = PT; cls_o = level_classes_4p(2, T, At_o_le); ctx.prec = PF
keys_o = sorted(cls_o, key=lambda kv: str(kv)); CJ = ORJ['res']['2']; assert len(keys_o) == len(CJ['classes'])
a_o = (1 + A(Fr(1, 2))**2)**-2; Z1O = OLM.Z1
kap = {k: arb(0) for k in range(3)}; chainA = arb(0); T3used = arb(0); OCL = []
def envsup(ca):
    def f_(i):
        tot = arb(0)
        for c, k in ca:
            b = CO_.BE[i][k]
            if b is None: return None
            tot += c*b
        return tot
    return CO_.sup(f_)
for key, ent in zip(keys_o, CJ['classes']):
    I, ft = key; assert list(I) == [int(x) for x in ent['I']] and ft == ent['ft']
    lst = cls_o[key]; ml = merge([(e['c'], e['k']) for e in lst]); ca = comps_arb(ml); nm = 'F4/outer/2/cls%s%s' % (''.join(str(x) for x in I), ft or '')
    akey = str(tuple(I)) if ft is None else str((tuple(I), ft))
    if tuple(I) in ((0, 2), (1, 2), (2, 2), (2, 3), (2, 2, 2)):      # L2c: 4**p classes -> addendum (chain tables) is the regression reference
        ent = dict(ent); ref_ = ADS[akey]
        for kk in ('sup_w', 'K'): 
            if kk in ent: ent[kk] = ref_
        ADDREF = 'outer2_addendum.json class_sups_with4p[%s] (chain tables, 4**p)' % akey
    else: ADDREF = None
    tool = ent['tool']; rec = dict(I=list(I), ft=ft, tool=tool)
    if tool == 'T2':
        s = field(nm + '/sup_w', arb(CO_.sup(lambda i: sum((c*CO_.B[i][k] for c, k in ca), arb(0))*CO_.eo[i])), 'class %s (T2): ' % list(I) + OUTFN, comps=ml,
                  chain=ent['sup_w'], chain_src=ADDREF or 'outer_L2.json res.2.classes[I=%s].sup_w' % list(I))
        x, y = I
        if x == y: kap[x] += s
        else:
            muf = {(0, 2): OPAR['mu02'], (1, 2): OPAR['mu12']}[tuple(I)]; mu = A(muf); rec['mu'] = str(muf); kap[x] += s*mu/2; kap[y] += s/(2*mu)      # L2c: re-chosen mu (ROUTE_OUT2)
    elif tool == 'T3':
        def f3(i):
            tot = arb(0)
            for c, k in ca:
                b = CO_.B3[i][k]
                if b is None: return None
                tot += c*b
            return (tot/CO_.aux[i]['p3'])**2*CO_.eo[i]
        s = field(nm + '/sup_w2_over_Theta', arb(CO_.sup(f3)), ('class %s (T3): sup_{t in [0,1]} ((sum_(m,q) c_mq |Do3[m,q](t)|)/(1+3t+6t^2))^2 eps om, Do3 = Do/(1-t)^3, y = 350*2^t') % list(I),
                  comps=ml, chain=ent['sup_w2_over_Theta'], chain_src='outer_L2.json res.2.classes[I=%s].sup_w2_over_Theta' % list(I), tol=Fr(2, 10**9), tol_note='squared table')
        assert tuple(I) == (2, 4); dl = OPAR['dl24']; rec['delta'] = str(dl)                                     # L2c: re-chosen T3 share
        kap[I[0]] += s/(4*A(dl)*a_o); T3used += A(dl)
    elif I == (2, 3):
        K = field(nm + '/K', arb(envsup(ca)), 'class [2, 3] (envelope): ' + ENVFN, comps=ml, chain=ent['K'], chain_src=ADDREF)
        chainA += K
    elif I == (2, 2, 2):
        K = field(nm + '/K', arb(envsup(ca)), 'class [2, 2, 2] (T6, theta = K e): ' + ENVFN, comps=ml, chain=ent['K'], chain_src=ADDREF)
        kap[2] += Z1O*K*SUP_E1; chainA += 2*Z1O*K
    elif I == (2, 2, 3):
        dcomps = []
        for e in lst:
            assert RRM.top_jet(e['i'], e['R'], e['X']) == ft
            f_, fp = FSUP_O[ft]; m, q = e['k']; assert m + q <= 2
            dcomps += [(e['c_nof']*f_, (m, q + 1)), (e['c_nof']*f_*4, (m, q)), (e['c_nof']*fp*A(OLM.M1o), (m, q))]
        mld = merge(dcomps)
        Kp = field(nm + '/Kprime', arb(envsup(comps_arb(mld))), 'class [2, 2, 3] (T7, top jet %s) K\' with |kappa\'| <= K\' e: ' % ft + ENVFN
                   + '; c_mq = merged |c| f_sup (D[m,q+1] + 4 D[m,q]) + |c| f\'_sup M1o D[m,q] (outer_L2.py T7, F1 O-box literals)', comps=mld,
                   chain=ent['Kprime'], chain_src='outer_L2.json res.2.classes[I=[2,2,3],ft=%s].Kprime' % ft)
        kap[2] += Z1O*Kp/3*SUP_E1; chainA += 2*Z1O*Kp/3
    else: raise SystemExit('outer tool %s' % tool)
    OCL.append(rec)
kap[2] += Yt2*SUPRHO; kap[2] += ofoot
chn = CJ['chain']
muq = OPAR['mu']; dlq = OPAR['dlT5']                                     # L2c: re-chosen chain mu, delta_T5 (ROUTE_OUT2)
assert a_o.overlaps(A(Fr(16, 25)))
def _t5c(i): return CO_.aux[i]['thQ']*CO_.eo[i]/(4*A(dlq)*a_o) + CO_.aux[i]['th2']*CO_.eo[i]/2
T5C = field('F4/outer/2/T5comb', arb(CO_.sup(_t5c)), 'T5 (Lemma tools on O, as stated: one sup of the sum): sup_{t in [0,1]} eps om (t^4/(1+3t+6t^2)^2/(4 delta_T5 a_o) + |(eps om theta_*)\'\'/(eps om)|/2), '
            'delta_T5 = 93/10^7, a_o = 16/25, theta_*/(eps om) = t^2(1-t)^3, y = 350*2^t (outer_L2.Cells aux thQ, th2; 1200 cells)',
            chain=_ball(ADJ['T5_combined']['ball']), chain_src='outer2_addendum.json T5_combined', tol=Fr(1, 10**15), two_sided=True, tol_note='same cell computation')
dcost = chainA*(A(muq)/2*T5C + SUP_E2/(2*A(muq))); kap[2] += dcost
used_res = T3used + chainA*A(muq)*A(dlq)/2 + ores_o
CHK['outer_reserve'] = dict(ok=le(used_res, A(Fr(1, 4))), used_upper=float(used_res.upper()), delta_o='1/4', chain_used=float(CJ['reserve']['used'].upper()))
assert CHK['outer_reserve']['ok']
KAP2 = {k: node('outer/2/kappa/%d' % k, kap[k]) for k in range(3)}
say('outer level 2 (Lean): kappa %s chainA %.10g (chain %.10g) mu %s delta_T5 %s reserve used %.6f' % ({k: '%.12g' % float(v.upper()) for k, v in KAP2.items()},
    float(chainA.upper()), float(chn['A'].upper()), muq, dlq, float(used_res.upper())))
say('F4 outer level 2: %d fields' % sum(1 for k in EXPORT if k.startswith('F4/')))
ctx.prec = PT

# ====================================================================== 5. forcing F6, assembly at level 2
ctx.prec = PF
R3J = json.load(open(CH + '/r3/r3_forcing.json'))
def arbstr(s_):
    mid, rad = s_.strip('[]').split('+/-'); return A(Fr(mid.strip())) + arb(0, float(rad))
FE22 = field('F6/Feps2/2', g['FE2'][2], 'Feps2_2 = certified upper bound of int_14^700 (28/y) |d_s^2 R_eps|^2 dy/y at alpha_1 = 3/20000 (r3_forcing.feps2, 400 geometric cells)',
             chain=arbstr(R3J['levels']['2']['Feps2']), chain_src='r3_forcing.json levels.2.Feps2 (15-digit print)', tol=Fr(1, 10**13), two_sided=True, tol_note='chain value printed with 15 digits')
ctx.prec = PT
g['_infl'][2] = INFL2; g['FE2'][2] = FE22
AS.CE = CETA
ctx.prec = PF
srch = AR.DP['sup_ramp'][2]; srl = A(LC['dR2'] + LC['chiR2'])         # exact rational sum of the two Lean literals
CHK['sup_ramp2_lean>=chain'] = dict(ok=fr_of(srch.upper()) <= LC['dR2'] + LC['chiR2'], chain=float(srch.upper()), lean=float(srl.upper()), src='SA/Consts.lean dR2 + chiR2')
assert CHK['sup_ramp2_lean>=chain']['ok'], (srch.str(30, radius=True), str(LC['dR2'] + LC['chiR2']))
ctx.prec = PT
AR.DP = dict(AR.DP, sup_ramp=[AR.DP['sup_ramp'][0], AR.DP['sup_ramp'][1], srl, AR.DP['sup_ramp'][3]])
AR.GH = {0: AR.GH[0], 1: AR.GH[1], 2: Gc}
AR.SLACK = {0: AR.SLACK[0], 1: AR.SLACK[1], 2: slack_r}; AR.FOOTW = {0: AR.FOOTW[0], 1: AR.FOOTW[1], 2: fw}
AR.W33 = {0: AR.W33[0], 1: AR.W33[1], 2: W33}
AR.RR = dict(AR.RR); AR.RR['2'] = RL2
N2 = [A(Fr(1, 10)), A(Fr(2, 10)), A(5)]
AR.OUTER = dict(AR.OUTER); AR.OUTER[2] = sum((KAP2[k]*N2[k] for k in range(3)), arb(0)).upper()
ctx.prec = PT
RA = AR.assemble(g['HO'], g['GSL'])
for jj in (0, 1):                                             # levels 0, 1 unchanged by the level-2 substitutions
    for k_ in ('D', 'D_window_const', 'D_window_slope'): assert RA['info'][jj][k_].mid() == RA01['info'][jj][k_].mid() and RA['info'][jj][k_].rad() == RA01['info'][jj][k_].rad(), (jj, k_)
    assert RA['gp'][jj].mid() == RA01['gp'][jj].mid()
say('levels 0, 1 of the re-run assembly identical to the base replay (D, D_window, gp)')
TG = {}
def target(name, val, lit, rel):
    if rel == '<=': v = fr_of(val.upper()); ok = v <= lit; mg = lit/v if v > 0 else None
    else: v = fr_of(val.lower()); ok = v >= lit; mg = v/lit
    TG[name] = dict(ok=ok, replay='%.15e' % float(v), lit=dec(lit), rel=rel, margin=None if mg is None else '%.15f' % float(mg),
                    room_over_pad=None if mg is None else '%.4f' % float((mg - 1)*10**9))
    say('target %-24s %s replay %.15e lit %s room/pad %s %s' % (name, rel, float(v), dec(lit), TG[name]['room_over_pad'], 'PASS' if ok else 'FAIL'))
    return ok
inf = RA['info'][2]; pa = RA['parts'][2]
target('gp2', RA['gp'][2], LC['gp2'], '>=')
target('Dsrc2', inf['D'], LC['Dsrc2'], '<=')
target('Ds2', inf['D_window_slope'], LC['Ds2'], '<=')
target('D_window_const2<=Dsrc2', inf['D_window_const'], LC['Dsrc2'], '<=')
r0 = R3.r0_honest(AS.BETA, AS.AL, AS.ABAR, AS.ABAR); F2 = (r0*AS.P**2*g['IINT'].sqrt() + FE22.sqrt())**2
target('F2_2', F2, LC['F2_2'], '<=')
target('G20', Gc[0], LC['G20'], '<='); target('G21', Gc[1], LC['G21'], '<=')
for k in range(3): target('kap2%d' % k, KAP2[k], LC['kap2%d' % k], '<=')
ALLOK = all(v['ok'] for v in TG.values()) and all(c['ok'] for c in CHK.values())
ZOK = {k: (v.get('ok') if k != 'chi_250_350_seg_halves' else (v.get('okG') and v.get('avail_lower', -1) > 0)) for k, v in ZON.items()}
ZOK['chi_250_350_Ycoef_F3'] = EXPORT['F3/zone_250_350/2/Ycoef_sup']['Ytilde_check']['ok']
if not ZON['S33_50_60']['ok']: say('NOTE: [50,60] crude route fails:', ZON['S33_50_60'])
parts = {k: float(pa[k].upper()) for k in ('inflow', 'ramp_comm', 'top', 'cls', 'foot', 'S33', 'extra')}; parts['Phi'] = float(inf['Phi'].upper())
parts['classes'] = [dict(I=c['I'], tag=c['tag'], handler=c['handler'], route=c.get('route'), cost=float(c['cost'].upper())) for c in inf['classes']]
parts['deltas'] = {k: str(v) for k, v in inf['deltas'].items()}
say('level-2 parts:', json.dumps({k: v for k, v in parts.items() if k != 'classes'}))
say('ALL LEVEL-2 TARGETS + CHECKS:', 'PASS' if ALLOK else 'FAIL', '| zones:', ZOK)

# ====================================================================== records
def _pins():
    P = {}
    def walk(o):
        if isinstance(o, dict):
            if isinstance(o.get('path'), str) and isinstance(o.get('sha256'), str):
                p = o['path'] if o['path'].startswith('/') else '/home/claude/s1spec/step4/' + o['path']
                P.setdefault(os.path.normpath(p), set()).add(o['sha256'])
            for v in o.values(): walk(v)
        elif isinstance(o, list):
            for v in o: walk(v)
    walk(json.load(open(MANI))); return P
PINS = _pins()
INPUTS = [BASE, BASE_SRC, EXP01, F2RISE, OLDX, ADD, MANI, LEAN + '/SA/Consts.lean', LEAN + '/SA/Defs.lean', LEAN + '/SAD1/ChartTrue.lean',
          C + '/out/weights_t2.json', C + '/out/ramp_rep.json', C + '/out/outer_L2.json', C + '/out/asm_design_N2ref.json', C + '/out/hjw_rep.json',
          C + '/out/A_interface.json', CH + '/r3/r3_forcing.json', CH + '/n1/out/n1_chart_fin13v4c.json', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json',
          '/home/claude/s1spec/step4/p2/out_v38/f12/f12_sliver.json', '/home/claude/s1spec/step4/p2/v38/f12_sliver_v38.py', os.path.abspath(__file__)]
if CLA.mode == 'replay': INPUTS.append(os.path.abspath(CLA.export))
for mn, mo in sorted(sys.modules.items()):
    f = getattr(mo, '__file__', None)
    if f and (f.startswith('/home/claude/s1spec/') or f.startswith('/mnt/c/')) and os.path.abspath(f) not in INPUTS: INPUTS.append(os.path.abspath(f))
for extra_ in (C + '/base_ibp/rigor/tables_exact.pkl', C + '/base_ibp/rigor/weights_exact.json', C + '/base_ibp/lemmaS_F10p_M0.52.json', C + '/base_ibp/rigor/cap_F10p.json'):
    if extra_ not in INPUTS: INPUTS.append(extra_)
INPUTS = sorted(set(INPUTS)); inp = {}; pinned = {}; unpinned = []
for p in INPUTS:
    h = sha(p); inp[p] = h; ps = PINS.get(os.path.normpath(p))
    if ps: assert h in ps, ('input does not match its manifest_v38 pin', p, h, ps); pinned[p] = h
    else: unpinned.append(p)
FAM = {}
for k in EXPORT: FAM[k.split('/')[0]] = FAM.get(k.split('/')[0], 0) + 1
say('fields: %d %s; inputs %d (pinned %d, unpinned %d)' % (len(EXPORT), FAM, len(inp), len(pinned), len(unpinned)))
model = dict(prec_field=PF, prec_tree=PT, literal_sig_digits=SIG, ln2=[str(g['LN2_LO']), str(g['LN2_HI'])], pi=[str(g['PI_LO']), str(g['PI_HI'])], kapMix=str(g['KAPMIX']),
             bc=BC, bc_core=str(bc_c), bc_ramp=str(bc_r), mu_O_plateau={k: str(fr_of(v.mid())) for k, v in MU.items()}, Ytilde_sources=YSRC,
             outer_shares=dict(classes=OCL, chain_mu=str(muq), chain_delta_T5=str(dlq), mu02=str(OPAR['mu02']), mu12=str(OPAR['mu12']), delta_24=str(OPAR['dl24']),
                               source='ROUTE_OUT2 §2 / step3nl_v4c_outer2_addendum', T5='combined sup field F4/outer/2/T5comb', leibniz='4**p in level_classes_4p'), sup_ramp2='SA/Consts.lean dR2 + chiR2',
             F3_route='[250,350]: side b = segment data + O constants + six outer-foot base halves (DESIGN_L2 §1, [hand]), continuous side-b S33 weight w_b rising linearly in s from t = 4/5 (R_L2S F-2/R-2): w-independent quadratic form + K_g g^2')
args = dict(argv=['tools/l2tree.py'] + sys.argv[1:], python=sys.version.split()[0], platform=platform.platform(),
            env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE', 'V36_VER', 'V36_R3', 'V36_R2')},
            flint=getattr(sys.modules['flint'], '__version__', '?'), inputs=inp)
tree = dict(targets=TG, checks=CHK, zones=ZON, zones_ok=ZOK, parts=parts, nodes=NODES, weights_vs_chain=REGW, all_ok=ALLOK, model=model)
if CLA.mode == 'export': assert ALLOK and all(ZOK.values()), 'export refused: a target, check or zone fails'
# L2c: every field except the five 4**p outer class fields must equal the d1_export_L2b field (cert_tag path normalised); new field T5comb
assert sha(OLDX) == OLDX_SHA, 'previous export changed'
NEWF = ['F4/outer/2/T5comb']
OLDF = json.load(open(OLDX))['fields']; assert set(OLDF) | set(NEWF) == set(EXPORT) and not set(OLDF) & set(NEWF), ('field set differs', sorted(set(OLDF) ^ set(EXPORT)))
OLDREL = 'step3nl_v4c_d1export_L2b/out/d1_export_L2b.json'; SAME = []; DIFF = []
for k_ in sorted(set(EXPORT) - set(NEWF)):
    e_ = json.loads(json.dumps(EXPORT[k_], sort_keys=True)); e_['cert_tag'] = e_['cert_tag'].replace('file=' + OUTREL, 'file=' + OLDREL, 1)
    (SAME if canon(e_) == canon(OLDF[k_]) else DIFF).append(k_)
EXPCH = sorted('F4/outer/2/%s' % x for x in ('cls02/sup_w', 'cls12/sup_w', 'cls22/sup_w', 'cls23/K', 'cls222/K'))
assert DIFF == EXPCH, ('fields other than the 4**p outer classes changed (STOP)', DIFF)
tree['vs_d1_export_L2b'] = dict(export=OLDX, export_sha256=OLDX_SHA, identical_fields=len(SAME), changed=DIFF, new=NEWF,
                                rule='field dict equal after replacing the cert_tag file path; only the five 4**p outer class fields may change; T5comb new')
say('vs d1_export_L2b: %d fields identical (cert_tag path normalised), changed: %s, new: %s' % (len(SAME), DIFF, NEWF))
if CLA.mode == 'replay':
    assert set(SUBST) == set(SUBX), ('substitution incomplete', sorted(set(SUBX) ^ set(SUBST)))
    tree['export_substitution'] = dict(n=len(SUBST), export=os.path.abspath(CLA.export), export_sha256=sha(CLA.export))
    say('replay v4: %d level-2 fields substituted from %s (all literal and comps_sha256 equal)' % (len(SUBST), CLA.export))
out = dict(what='d1_export_L2c (tag v4c_d1export_L2c; ROUTE_OUT2: outer level-2 4**p, re-chosen parameters, combined T5; on L2b) mode %s: Lean-shaped level-2 (D1) tree%s' % (CLA.mode, ' and certified level-2 Num fields' if CLA.mode == 'export' else ''),
           fields=EXPORT if CLA.mode != 'replay' else None, families=FAM, tree=tree,
           pins=dict(manifest=MANI, manifest_sha256=sha(MANI), pinned=pinned, unpinned=unpinned), args=args, log=LOG)
tmp = OUTP + '.tmp'; json.dump(out, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, OUTP)
print('maxrss MB %.0f  time %.0fs' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, time.time() - T0), file=sys.stderr)
print('wrote', OUTP)
