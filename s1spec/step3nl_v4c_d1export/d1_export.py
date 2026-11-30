#!/usr/bin/env python3
"""d1_export (tag v4c_d1export): certified export of the 77 Num fields of the Lean (D1) tree, levels 0 and 1.

Approved by Micah (Nov 27, 2026) as a new certified stage.  Spec: writeup/lean_wp/WP23a_U0/U0_REPORT.md §5, WP23a_DESIGN/DESIGN_D1.md §3.1,
with the corrections of writeup/lean_wp/R_CONV/REVIEW_CONV.md (R-1, R-2) and CONV_FIX2/LOG.md (true chart reading c = -sigma_tip, G only where
W.Y >= 14 via f12 G_needed, mixed-shift factor; Real.log 2 kept symbolic).

What is certified (python-flint arb, outward rounding; every field is an UPPER bound, dir=up):
  F1 (32)  sup_{|p|<=M0} |d^k a|, |d^k b| (a = (1+p^2)^-2, b = -3p(1+p^2)^-3), k <= 3, M0 in {11/100, 3/20, 1/2, 1/20}: weights_exact.sup_rat_arb (600 cells).
  F2 (25)  inner-ramp sup tables recomputed on the chain's 1200 ramp cells (ramp_rep.Cells, tenc, sup_tab, unmodified) with LEAN's coefficient
           lists: the coefficients of the replay's Lean-mode tree (F1 literals + SA/Consts.lean literals, arb prec 45), merged per basis function
           D[m,q] and rounded OUTWARD to 14 significant digits.  Those literal lists are exported (with sha256) and define the Lean function; the
           Lean side must prove (true coefficient) <= (literal), entry by entry.  The basis D[m,q] and all weights keep ln 2 symbolic (evaluated
           with the exact arb ln 2).  infl_tab(0), infl_tab(1), frm_tab(400): assembly_arb (no coefficients).
  F3 (1)   level-1 [250,350] z_2^2 coefficient: Y(t) = sum_{s=a,b} (A_s + Af_s/log 2) chi_s(t) + B_s sqrt(chi_s(t)) q(t) + C_s q(t)^2,
           chi_a = cos^2(pi/2 S(t)), chi_b = sin^2(pi/2 S(t)), q(t) = pi |S'(t)| / log(7/5)  (log 2, pi, log(7/5) symbolic).  The coefficients
           (A, Af, B, C) are the exact quadratic-form decomposition of weights_t2.alloc (checked on test points) at the Lean-mode tree, rounded
           outward to 14 digits.  Certified on NC3 cells of [0,1] with exact pi, ln 2.
  F4 (9)   HF (weights_t2.py:162-170 loop, verbatim, 1200 cells); sup_rho (outer_L2.Cells); 7 outer class sups recomputed on the chain's 1200 outer
           cells (outer_L2.Cells, unmodified) with Lean's merged literal coefficient lists.
  F5 (4)   sliver G_i on the restricted Lean domain (REVIEW_CONV R-1): max(f12 G_needed (pinned), G on sigma in [14 - eR(Lean), 16.25 - X0lo]).
  F6 (3)   Feps2_j = r3_forcing.feps2(j,14,700,28,alpha_1) (j = 0,1; 400 cells); I_int = 28 int_14^700 y^(2p-2) dy (closed form, arb).
  F7 (3)   U(alpha_1, y) = 1.3056 alpha_1 y^p, y = 60, 350, 700 (arlib.U_of_y).
Per field: raw = smallest double >= certified upper end; lit = 14-significant-digit decimal >= raw (outward); @cert tag (numerics_table.py format);
regression chain <= raw <= chain (1 + tol) where the chain has the same quantity; margin vs the literals of the U0 replay (v1) and CONV_FIX2 replay (v2).

Reuse: imports lib/d1_replay_v2.py (byte copy of CONV_FIX2/replay/d1_replay_v2.py, sha asserted) for the Lean-mode tree (it writes only
out/work/); the chain modules ramp_rep, outer_L2, weights_t2, assembly_arb, r3_forcing, arlib, weights_exact are imported unmodified.
Inputs are sha256-asserted against step4/p2/out_v38/FINAL_manifest_v38.json where pinned; the unpinned ones are listed in the output.
Writes only into /home/claude/s1spec/step3nl_v4c_d1export/out/.

Run (one process, nice 19, < 800 MB):
  cd /home/claude/s1spec/step3nl_v4c_d1export && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B d1_export.py [--out out/d1_export.json])
"""
import os, sys, json, math, hashlib, argparse, platform, resource
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_d1export'
ap = argparse.ArgumentParser(); ap.add_argument('--out', default=HERE + '/out/d1_export.json'); ap.add_argument('--nc3', type=int, default=512)
CLA = ap.parse_args()
OUTD = os.path.dirname(os.path.abspath(CLA.out)); assert OUTD.startswith(HERE + '/out'), 'writes only into out/'
CH = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain'; C = CH + '/t2_A'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA'
MANI = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
RPSRC = '/home/claude/s1spec/writeup/lean_wp/CONV_FIX2/replay/d1_replay_v2.py'
RPCOPY = HERE + '/lib/d1_replay_v2.py'
TREE_V1 = '/home/claude/s1spec/writeup/lean_wp/WP23a_U0/out/d1_tree.json'
TREE_V2 = '/home/claude/s1spec/writeup/lean_wp/CONV_FIX2/replay/out/d1_tree_v2.json'

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
assert sha(RPCOPY) == sha(RPSRC) == 'bcc094c5ecfee0ecb7dca209519166eeb97f7cec8804007665126924ba35c92a', 'lib/d1_replay_v2.py is not the CONV_FIX2 replay'

# ------------------------------------------------------------------ manifest pins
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

# ------------------------------------------------------------------ grab the ORIGINAL chain functions before the replay patches them
sys.path.insert(0, C + '/rigor')
_argv = sys.argv
sys.argv = ['assembly_rep.py', '--hjw', C + '/out/hjw_rep.json', '--dprof', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json',
            '--chart', CH + '/n1/out/n1_chart_fin13v4c.json']
_cwd = os.getcwd()
import arlib as L                                      # noqa: E402
import assembly_rep as AR                              # noqa: E402
os.chdir(_cwd); sys.argv = _argv
AS = AR.AS; R3 = AR.R3; WX = L.WX
ORIG = dict(infl_tab=AS.infl_tab, frm_tab=AS.frm_tab, feps2=R3.feps2, sup_rat_arb=WX.sup_rat_arb)

# ------------------------------------------------------------------ the Lean-mode tree (replay v2, unmodified copy); its own output goes to out/work/
sys.path.insert(0, HERE + '/lib')
os.makedirs(OUTD + '/work', exist_ok=True)
sys.argv = ['d1_replay_v2.py', '--out', OUTD + '/work/d1_tree_v2_reimport.json']
_so = sys.stdout; sys.stdout = open(OUTD + '/work/replay_v2_reimport.log', 'w')
try:
    import d1_replay_v2 as RP                         # noqa: E402
finally:
    sys.stdout.close(); sys.stdout = _so; sys.argv = _argv
assert AS.infl_tab is not ORIG['infl_tab'] and R3.feps2 is not ORIG['feps2']            # (the replay patched them; we use ORIG)
import ramp_rep as RRM                                  # noqa: E402
import outer_L2 as OLM                                  # noqa: E402
import weights_t2 as WT                                 # noqa: E402
from flint import arb, ctx                              # noqa: E402
A, fr_of, dec, _round = RP.A, RP.fr_of, RP.dec, RP._round
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); LOG.append(s); print(s, flush=True)

# regression of the re-imported replay against the CONV_FIX2 production tree (everything but the args block)
_t2 = json.load(open(TREE_V2)); _ri = json.load(open(OUTD + '/work/d1_tree_v2_reimport.json'))
for k in ('targets', 'fields', 'nodes', 'zones', 'regression_FC2_rel', 'ramp_deltas', 'bc_lean_mode', 'bc_float_chain_mode'):
    assert _t2[k] == _ri[k], ('re-imported replay differs from CONV_FIX2 d1_tree_v2.json', k)
say('re-imported replay v2 == CONV_FIX2 d1_tree_v2.json (targets, fields, nodes, zones, FC-2, deltas, bc): OK')
T1 = json.load(open(TREE_V1))['fields']; T2F = _t2['fields']

# ------------------------------------------------------------------ helpers
PF = 200
def fup_d(x):
    """smallest double >= x.upper() (exact Fraction)"""
    u = fr_of(x.upper()); f = float(u)
    if Fr(f) < u: f = math.nextafter(f, math.inf)
    assert Fr(f) >= u; return f
def lit_of_double(f):
    return _round(Fr(f), True)
def canon(o): return json.dumps(o, sort_keys=True, separators=(',', ':'))
def lit_coef(x):
    """Lean coefficient literal: 14-digit outward upper bound of |x| (Fraction)"""
    return _round(fr_of(abs(x).upper()), True)
def merge(comps):
    """[(arb c, (m,q))] -> sorted [(m, q, literal Fraction)] with literal >= sum of |c| over the same (m, q)"""
    acc = {}
    for c, k in comps: acc[k] = acc.get(k, arb(0)) + abs(c)
    return [(int(k[0]), int(k[1]), lit_coef(v)) for k, v in sorted(acc.items(), key=lambda kv: (int(kv[0][0]), int(kv[0][1])))]
def comps_json(ml): return [[m, q, dec(c)] for (m, q, c) in ml]
def comps_arb(ml): return [(A(c), (m, q)) for (m, q, c) in ml]

EXPORT = {}; REL = '/home/claude/'
OUTREL = os.path.relpath(os.path.abspath(CLA.out), '/home/claude')
def lean_name(n):
    p = n.split('/')
    if p[0] == 'F1': return 'NumFab.%s_%s' % (p[1], p[2])
    if p[0] == 'F2' and p[1] == 'ramp': return 'NumRamp%s.%s' % (p[2], '_'.join(p[3:]))
    if p[0] == 'F2' and p[1] == 'infl_tab': return 'NumRampAux.infl_%s_%s' % (p[2], p[3])
    if p[0] == 'F2' and p[1] == 'frm_tab': return 'NumRampAux.frm_%s' % p[2]
    if p[0] == 'F3': return 'NumZone.Ycoef_250_350_lvl1'
    if n == 'F4/HF': return 'NumOuter.HF'
    if n == 'F4/outer/sup_rho': return 'NumOuter.sup_rho'
    if p[0] == 'F4': return 'NumOuter%s.%s_%s' % (p[2], p[3], p[4])
    if p[0] == 'F5': return 'NumSliver.G%s' % p[2]
    if p[0] == 'F6': return 'NumForc.%s' % ('_'.join(p[1:]))
    if p[0] == 'F7': return 'NumUprof.U_%s' % n.split(',')[1].rstrip(')')
    raise KeyError(n)
def export(name, x, function, comps=None, chain=None, chain_src=None, tol=Fr(1, 10**11), tol_note=None, two_sided=False, extra=None):
    raw = fup_d(x); lit = lit_of_double(raw)
    spec = dict(function=function, comps=comps_json(comps) if comps is not None else None)
    ent = dict(lean_field=lean_name(name), family=name.split('/')[0], raw=raw, lit=dec(lit), arb_ball=x.str(30, radius=True), dir='up', kind='c',
               function=function, comps=spec['comps'], comps_sha256=hashlib.sha256(canon(spec).encode()).hexdigest())
    if chain is not None:
        cu = fr_of(chain.upper()); ru = fr_of(x.upper()); rel = (ru - cu) / cu
        ok = (abs(rel) <= tol) if two_sided else (Fr(0) <= rel <= tol)
        ent['regression'] = dict(chain=chain.str(20, radius=True), chain_src=chain_src, rel_raw_minus_chain='%.4e' % float(rel), tol='%.0e' % float(tol),
                                 rule=('|rel| <= tol' if two_sided else 'chain <= raw <= chain (1 + tol)') + (' -- ' + tol_note if tol_note else ''), ok=ok)
        assert ok, ('regression', name, float(rel))
    for tag, T in (('v1', T1), ('v2', T2F)):
        if name in T:
            ul = Fr(T[name]['lit'])
            ent['U0_%s_lit' % tag] = T[name]['lit']; ent['margin_vs_U0_%s' % tag] = '%.15f' % float(ul / lit) if lit > 0 else None
            ent['room_vs_U0_%s' % tag] = '%.3e' % float(ul / lit - 1) if lit > 0 else None
    ent['cert_tag'] = '@cert file=%s key=fields/%s/raw raw=%r lit=%s dir=up kind=c' % (OUTREL, name, raw, ent['lit'])
    if extra: ent.update(extra)
    assert Fr(raw) >= fr_of(x.upper()) and lit >= Fr(raw) and lit >= 0
    EXPORT[name] = ent; return A(lit)

# ================================================================== F1 (32): sup_rat_arb, exact
ctx.prec = PF
BOX = {'core': Fr(11, 100), 'seg': Fr(15, 100), 'O': Fr(1, 2), 'ramp': Fr(1, 20)}
for n in sorted(k for k in T2F if k.startswith('F1/')):
    _, bn, s = n.split('/'); kind, k = s[0], int(s[1:])
    ctx.prec = PF; v = arb(ORIG['sup_rat_arb'](kind, k, L.Q_(str(BOX[bn])), 600))
    rv, lv, llv = RP._F1[(kind, k, L.Q_(str(BOX[bn])))]
    export(n, v, 'sup_{|p| <= %s} |d^%d/dp^%d %s| (weights_exact.sup_rat_arb, 600 cells)' % (BOX[bn], k, k, '(1+p^2)^-2' if kind == 'a' else '-3p(1+p^2)^-3'),
           chain=arb(rv), chain_src='weights_exact.sup_rat_arb (same call; the replay F1 literal %s)' % dec(llv), tol=Fr(0))
    if Fr(EXPORT[n]['lit']) != llv: say('F1 note: %s export lit %s != replay lit %s (the replay rounded arb(v) at prec 45 first: its literal is one 14th digit higher)' % (n, EXPORT[n]['lit'], dec(llv)))
say('F1: %d fields' % sum(1 for k in EXPORT if k.startswith('F1/')))

# ================================================================== F2 ramp tables (20): Lean coefficient lists on the chain's 1200 ramp cells
RRJ = RP.RRJ; T = RP.T; W = RP.W
ctx.prec = PF
D_, D3_ = RRM.build_D(); NR = int(L.load(C + '/out/ramp_rep.json')['N']); ctx.prec = PF
CR = RRM.Cells(NR, D_, D3_)
say('ramp cells built: N =', NR)
RAMPFN = ('sup_{t in [0,1]} (sum_(m,q) c_mq |D[m,q](t)|) * eps om y^(2M-1)/W(y + 2.2490776515), y = 14*2^t, eps = y^-4, om = 28/y, '
          'W(x) = (1+x^2)^-2, D[m,q] = (d/ds - 1)^q rem_m (ramp_rep.build_D; Ls = log 2 symbolic)')
for j in (0, 1):
    ctx.prec = RP.PREC_TREE
    jf_l, cls_l = RRM.level_terms(j, T, RP.At_r_le, RP.Abr_le, 'J')
    ctx.prec = PF
    R = RRJ[str(j)]
    for k in range(j + 1):
        cl = []
        for key in jf_l:
            tag, pr = key
            if tag != 'pairs': continue
            x, y = pr
            if x == y == k: cl += list(jf_l[key])
            elif k in pr: cl += [(c * A(Fr(1, 2)), kk) for c, kk in jf_l[key]]
        ml = merge(cl); ca = comps_arb(ml)
        gG = lit_coef(W[j]['Gr'][k]); yC = lit_coef(W[j]['YCc'][j + 1]) if k == j else Fr(0)
        for m in RRM.STIR[k]:
            best = arb(0)
            for i in range(CR.N):
                v = (CR.prof(i, ca) * CR.cw[i][m] + (A(gG) * CR.G[i] + (A(yC) * CR.rho[i] if k == j else 0)) * CR.cy[i][m]).upper()
                if v > best: best = v
            nm = 'F2/ramp/%d/q/%d/%d' % (j, k, m)
            fn = RAMPFN.replace('sup_{t', 'q-table k=%d, M=%d: sup_{t' % (k, m)) + ('; plus extra(t) y^(2M-1)/W with extra = Ghat %s * eps om S(t)^2%s'
                 % (dec(gG), (' + YC %s * eps om |(S^2)\'\'/log2^2 - 10 (S^2)\'/log2|/2' % dec(yC)) if k == j else ''))
            export(nm, arb(best), fn, comps=ml, chain=R['q'][str(k)][str(m)], chain_src='ramp_rep.json res.%d.q.%d.%d' % (j, k, m),
                   tol=Fr(1, 10**10) if (j, k) == (1, 1) else Fr(1, 10**11),
                   tol_note='q/1/1 carries etap = 15/(8 ln 2) through the level-1 foot (Ghat_ramp_11, YC_2); Lean coefficient from the d9 enclosure (U0 G0-2)' if (j, k) == (1, 1) else None,
                   extra=dict(extra_coefs=dict(Ghat=dec(gG), YC=dec(yC))))
    topl = jf_l.get(('top', (j + 1, j + 1)), []); ml = merge(topl)
    tab = RRM.sup_tab(CR, comps_arb(ml), j + 1)
    for m, v in tab.items():
        export('F2/ramp/%d/topJ/%d' % (j, m), arb(v), RAMPFN.replace('sup_{t', 'topJ M=%d: sup_{t' % m), comps=ml, chain=R['topJ'][str(m)], chain_src='ramp_rep.json res.%d.topJ.%d' % (j, m))
    keys = [kk for kk in sorted(cls_l, key=lambda kv: (kv[0], kv[1], str(kv[2]))) if kk[0] != 'top']
    assert len(keys) == len(R['classes_J'])
    for key, ent in zip(keys, R['classes_J']):
        assert list(key[1]) == [int(x) for x in ent['I']]
        ml = merge([(e['c'], e['k']) for e in cls_l[key]]); ca = comps_arb(ml); nm = 'F2/ramp/%d/cls%s' % (j, ''.join(str(x) for x in key[1]))
        for kk, tb in ent['data'].items():
            tab = RRM.sup_tab(CR, ca, int(kk))
            for m, v in tab.items():
                export('%s/data/%s/%d' % (nm, kk, m), arb(v), RAMPFN.replace('sup_{t', 'class %s data k=%s M=%d: sup_{t' % (list(key[1]), kk, m)), comps=ml,
                       chain=tb[str(m)], chain_src='ramp_rep.json res.%d.classes_J[I=%s].data.%s.%d' % (j, list(key[1]), kk, m))
        if ent.get('young') is not None:
            tab = RRM.sup_tab(CR, ca, int(key[1][0]), 'young')
            for m, v in tab.items():
                export('%s/young/%d' % (nm, m), arb(v), ('class %s young M=%d: sup_{t in [0,1]} ((sum_(m,q) c_mq |D3[m,q](t)|)/(10 - 15t + 6t^2))^2 eps om y^(2M-1)/W(y + 2.2490776515), '
                       'D3 = D/t^3 (polynomial)') % (list(key[1]), m), comps=ml, chain=ent['young'][str(m)],
                       chain_src='ramp_rep.json res.%d.classes_J[I=%s].young.%d' % (j, list(key[1]), m), tol=Fr(2, 10**11),
                       tol_note='squared table: (1 + delta)^2')
say('F2 ramp: %d fields' % sum(1 for k in EXPORT if k.startswith('F2/ramp/')))

# ---- infl_tab, frm_tab (5)
ctx.prec = PF
for j in (0, 1):
    ctx.prec = PF; tb = ORIG['infl_tab'](j)
    for m, v in tb.items():
        if 'F2/infl_tab/%d/%d' % (j, m) in T2F:
            export('F2/infl_tab/%d/%d' % (j, m), v, 'infl_tab(%d) M=%d: sup_{t in [0,1]} |(S^2)\'(t)/log 2 * om| y^(2M-1)/W(y + 2.2490776515), y = 14*2^t (assembly_arb.infl_tab, 1500 cells)' % (j, m))
ctx.prec = PF; tb = ORIG['frm_tab'](400)
for m, v in tb.items():
    export('F2/frm_tab/%d' % m, v, 'frm_tab M=%d: sup_{t in [0,1]} eps om y^(2M-1)/W(y + 2.2490776515) (assembly_arb.frm_tab, 400 cells)' % m)

# ================================================================== F3 (1): level-1 [250,350] Ycoef, symbolic log 2 / pi / log(7/5)
ctx.prec = PF
j3 = 1; W1 = W[j3]
PARTS = [('a', W1['dS'], W1['CC'], True), ('b', W1['dO'], W1['CO'], False)]
def fside(dd, C_, hasfoot, chi, q, e):
    YC, used, _ = WT.alloc(dd, C_, j3, chi=A(chi), q=A(q), foot=(RP.M1r, A(e)) if hasfoot else None)
    return YC[j3 + 1] + A(chi) * dd['YC'][j3 + 1]
DEC3 = {}
for s, dd, C_, hf in PARTS:
    ctx.prec = PF
    A0 = fside(dd, C_, hf, 1, 0, 0); Cq = fside(dd, C_, hf, 0, 1, 0); Bq = fside(dd, C_, hf, 1, 1, 0) - A0 - Cq
    A1 = (fside(dd, C_, hf, 1, 0, 1) - A0) if hf else arb(0)
    assert dd['S33'] == 0
    for chi, q, e in ((Fr(1, 4), Fr(3), Fr(0)), (Fr(9, 10), Fr(3, 10), Fr(27, 10)), (Fr(1, 100), Fr(7), Fr(1)), (Fr(1, 2), Fr(1, 2), Fr(1, 2))):
        lhs = fside(dd, C_, hf, chi, q, e if hf else 0)
        rhs = (A0 + (A(e) * A1 if hf else 0)) * A(chi) + Bq * A(chi).sqrt() * A(q) + Cq * A(q) ** 2
        assert lhs.overlaps(rhs) and abs(lhs - rhs).upper() <= abs(lhs).upper() * A(Fr(1, 10**10)), ('F3 quadratic-form decomposition', s, chi, q, e, lhs, rhs)
    for nm_, v in (('A', A0), ('B', Bq), ('C', Cq), ('A1', A1)): assert v.upper() >= 0, ('negative F3 coefficient', s, nm_)
    DEC3[s] = dict(A=lit_coef(A0), Af=lit_coef(A1 * A(Fr(15, 8))) if hf else Fr(0), B=lit_coef(Bq), C=lit_coef(Cq))
    say('F3 side %s: A %s Af/log2 %s B %s C %s' % (s, dec(DEC3[s]['A']), dec(DEC3[s]['Af']), dec(DEC3[s]['B']), dec(DEC3[s]['C'])))
ctx.prec = PF
PI = arb.pi(); LN2 = arb(2).log(); ELL = (A(350) / A(250)).log()
def S_(t): return t ** 3 * (10 - 15 * t + 6 * t * t)
def S1_(t): return 30 * t * t * (1 - t) ** 2
def clip01(x): return arb(0).union(arb(x.upper())) if x.lower() < 0 else x
def ysup3(NC):
    best = arb(0)
    for i in range(NC):
        t = (arb(i) / NC).union(arb(i + 1) / NC)
        th = PI / 2 * S_(t); ca, sa = clip01(th.cos()), clip01(th.sin()); q = PI * abs(S1_(t)) / ELL
        v = arb(0)
        for s, sc in (('a', ca), ('b', sa)):
            d = DEC3[s]; v += (A(d['A']) + A(d['Af']) / LN2) * sc * sc + A(d['B']) * sc * q + A(d['C']) * q * q
        if v.upper() > best: best = v.upper()
    return best
NC3 = CLA.nc3; best3 = ysup3(NC3); ctx.prec = PF; reg64 = ysup3(64)
# fidelity: the decomposed Lean function vs the replay's own cell function (weights_t2 zone() arithmetic) at 201 POINTS t, exact etap = 15/(8 ln 2)
ctx.prec = PF; _etx = A(Fr(15, 8)) / LN2; PTS3 = []
for kk in range(201):
    t = A(Fr(kk, 200)); th = PI / 2 * S_(t); ca, sa = clip01(th.cos()), clip01(th.sin()); q = PI * abs(S1_(t)) / ELL
    mine = arb(0)
    for s, sc in (('a', ca), ('b', sa)):
        d = DEC3[s]; mine += (A(d['A']) + A(d['Af']) / LN2) * sc * sc + A(d['B']) * sc * q + A(d['C']) * q * q
    theirs = RP.cellvals(W1, 1, t, ELL, [(W1['dS'], W1['CC'], (RP.M1r, _etx), 'a'), (W1['dO'], W1['CO'], None, 'b')], PI)[0][2]
    rel = (fr_of(mine.upper()) - fr_of(theirs.upper())) / fr_of(theirs.upper())
    assert mine.upper() >= theirs.lower() and abs(rel) <= Fr(1, 10**11), ('F3 point fidelity', kk, float(rel))
    PTS3.append(float(rel))
say('F3 point fidelity (201 points, Lean decomposition vs replay cellvals, exact ln 2): rel in [%.3e, %.3e]' % (min(PTS3), max(PTS3)))
say('F3 sup: %d cells %s ; 64 cells (chain cover) %s' % (NC3, arb(best3).str(15), arb(reg64).str(15)))
comps3 = [[s, dec(DEC3[s]['A']), dec(DEC3[s]['Af']), dec(DEC3[s]['B']), dec(DEC3[s]['C'])] for s in ('a', 'b')]
fn3 = ('level 1, y in [250,350], t = log(y/250)/log(7/5): sup_{t in [0,1]} sum_{s=a,b} (A_s + Af_s/log 2) chi_s(t) + B_s sqrt(chi_s(t)) q(t) + C_s q(t)^2, '
       'chi_a = cos^2(pi/2 S(t)), chi_b = sin^2(pi/2 S(t)), q = pi |S\'(t)|/log(7/5), S = t^3(10-15t+6t^2); comps = [side, A, Af, B, C]; %d cells' % NC3)
spec3 = dict(function=fn3, comps=comps3)
ctx.prec = PF
_ch3 = L.load(C + '/out/weights_t2.json')['levels']['1']['transition2']['partition']['supY']; ctx.prec = PF
_r64 = (fr_of(arb(reg64).upper()) - fr_of(_ch3.upper())) / fr_of(_ch3.upper())
y3 = export('F3/zone_250_350/1/Ycoef_sup', arb(best3), fn3,
            extra=dict(Ytilde_lit=dec(RP.lit_up(W1['Yt2'])), cells=NC3,
                       regression=dict(chain=_ch3.str(20, radius=True), chain_src='weights_t2.json levels.1.transition2.partition.supY (chain coefficients, 64 cells)',
                                       same_64_cells_lean_coefs=arb(reg64).str(20, radius=True), rel_64cells_minus_chain='%.4e' % float(_r64), tol='1e-8',
                                       rule='|rel| <= tol on the chain cover (64 cells; the cell enclosures differ by ball dependency at ~5e-9, the functions agree pointwise to <= 1e-11, see point_fidelity_201); '
                                            'the exported field uses %d cells (the 64-cell cover overestimates the sup by ~8 %%: interval dependency of chi, q on a cell)' % NC3,
                                       point_fidelity_201=dict(rel_min='%.3e' % min(PTS3), rel_max='%.3e' % max(PTS3), tol='1e-11 (ball widths of the prec-45 tree, doubled by the A1 = f(1,0,1) - f(1,0,0) subtraction)'),
                                       ok=abs(_r64) <= Fr(1, 10**8))))
assert EXPORT['F3/zone_250_350/1/Ycoef_sup']['regression']['ok'], float(_r64)
EXPORT['F3/zone_250_350/1/Ycoef_sup']['comps'] = comps3
EXPORT['F3/zone_250_350/1/Ycoef_sup']['comps_sha256'] = hashlib.sha256(canon(spec3).encode()).hexdigest()
Yt2l = fr_of(W1['Yt2'].lower())
EXPORT['F3/zone_250_350/1/Ycoef_sup']['Ytilde_check'] = dict(ok=Fr(EXPORT['F3/zone_250_350/1/Ycoef_sup']['lit']) <= Yt2l,
    room='%.4e' % float(Yt2l / Fr(EXPORT['F3/zone_250_350/1/Ycoef_sup']['lit']) - 1))
assert EXPORT['F3/zone_250_350/1/Ycoef_sup']['Ytilde_check']['ok']
say('F3:', EXPORT['F3/zone_250_350/1/Ycoef_sup']['lit'], 'Ytilde_O', dec(RP.lit_up(W1['Yt2'])), EXPORT['F3/zone_250_350/1/Ycoef_sup']['Ytilde_check'])

# ================================================================== F4 (9)
ctx.prec = PF
WRJ = L.load(C + '/out/weights_t2.json'); ORJ = L.load(C + '/out/outer_L2.json'); ctx.prec = PF
HF = arb(0)
for i in range(1200):                                   # weights_t2.py:162-170, verbatim (HS part omitted: not a 23a field)
    t = (arb(i) / 1200).union(arb(i + 1) / 1200); y = 350 * (t * LN2).exp(); eo = y ** -4 * 28 / y
    e1 = -WT.S1_(t) / LN2
    HF = max(HF, (4 * eo * e1 * e1).upper())
export('F4/HF', arb(HF), 'sup_{t in [0,1]} 4 eps om (S\'(t)/log 2)^2, y = 350*2^t (weights_t2.py:162-170, 1200 cells)', chain=WRJ['outer_sups']['HF'],
       chain_src='weights_t2.json outer_sups.HF', tol=Fr(1, 10**30), two_sided=True, tol_note='same computation; the chain JSON stores the point with radius 5e-324')
ctx.prec = PF
Do, DEo, D3o = OLM.build(); NO = int(ORJ['N']); ctx.prec = PF; CO_ = OLM.Cells(NO, Do, DEo, D3o)
sup_rho = CO_.sup(lambda i: CO_.aux[i]['rho'] * CO_.eo[i])
export('F4/outer/sup_rho', arb(sup_rho), 'sup_{t in [0,1]} eps om |(eta_o^2)\'\' - 10 (eta_o^2)\'|/2, eta_o = 1 - S(t), y = 350*2^t (outer_L2.Cells, 1200 cells)',
       chain=ORJ['sups']['rho'], chain_src='outer_L2.json sups.rho', tol=Fr(1, 10**30), two_sided=True, tol_note='same computation; the chain JSON stores the point with radius 5e-324')
OUTFN = ('sup_{t in [0,1]} (sum_(m,q) c_mq |Do[m,q](t)|) eps om, y = 350*2^t, Do[m,q] = (d/ds - 1)^q rem_m of eta_o^2 = (1-S)^2 (outer_L2.build; log 2 symbolic)')
for j in (0, 1):
    ctx.prec = RP.PREC_TREE; cls_l = OLM.level_classes(j, T, RP.At_o_le); ctx.prec = PF
    keys = sorted(cls_l, key=lambda kv: str(kv)); CJ = ORJ['res'][str(j)]; assert len(keys) == len(CJ['classes'])
    for key, ent in zip(keys, CJ['classes']):
        I = key[0]; assert list(I) == [int(x) for x in ent['I']]
        ml = merge([(e['c'], e['k']) for e in cls_l[key]]); ca = comps_arb(ml); nm = 'F4/outer/%d/cls%s' % (j, ''.join(str(x) for x in I))
        if ent['tool'] == 'T2':
            s = CO_.sup(lambda i: sum((c * CO_.B[i][k] for c, k in ca), arb(0)) * CO_.eo[i])
            export(nm + '/sup_w', arb(s), 'class %s (T2): ' % list(I) + OUTFN, comps=ml, chain=ent['sup_w'], chain_src='outer_L2.json res.%d.classes[I=%s].sup_w' % (j, list(I)))
        elif ent['tool'] == 'T3':
            def f(i):
                tot = arb(0)
                for c, k in ca:
                    b = CO_.B3[i][k]
                    if b is None: return None
                    tot += c * b
                return (tot / CO_.aux[i]['p3']) ** 2 * CO_.eo[i]
            s = CO_.sup(f); assert s is not None
            export(nm + '/sup_w2_over_Theta', arb(s), ('class %s (T3): sup_{t in [0,1]} ((sum_(m,q) c_mq |Do3[m,q](t)|)/(1+3t+6t^2))^2 eps om, Do3 = Do/(1-t)^3 (polynomial), y = 350*2^t') % list(I),
                   comps=ml, chain=ent['sup_w2_over_Theta'], chain_src='outer_L2.json res.%d.classes[I=%s].sup_w2_over_Theta' % (j, list(I)), tol=Fr(2, 10**11), tol_note='squared table')
        else: raise SystemExit('outer tool %s' % ent['tool'])
say('F4: %d fields' % sum(1 for k in EXPORT if k.startswith('F4/')))

# ================================================================== F5 (4): sliver G on the restricted Lean domain (replay v2's certified objects)
ctx.prec = PF
for i in range(4):
    gl = RP._GL[i]; gn = Fr(RP._F12['G_needed'][i])
    x = gl if fr_of(gl.upper()) >= gn else A(gn)
    export('F5/sliver_G/%d' % i, x, 'G_%d = sup_{sigma in [14 - eR, 16.25 - X0lo]} |D^%d(1/zeta) - delta_{%d,0}|, D = y d/dx, zeta = S7((x-10.25)/6), any chart shift c >= X0lo = 2.2490776505 '
           '(f12_sliver_v38.sliver_G_dom, 64 v-cells; max with the pinned f12 G_needed)' % (i, i, i), chain=A(gn), chain_src='f12_sliver.json F1.G_needed[%d] (manifest_v38 stage 20 pin)' % i,
           tol=Fr(1, 10**11), extra=dict(G_needed_f12=RP._F12['G_needed'][i], G_leanDomain=fup_d(gl), G_old_chain=RP._F12['G_old'][i]))

# ================================================================== F6 (3), F7 (3)
ctx.prec = PF
R3J = json.load(open(CH + '/r3/r3_forcing.json'))
def arbstr(s_):
    mid, rad = s_.strip('[]').split('+/-'); return A(Fr(mid.strip())) + arb(0, float(rad))
for j in (0, 1):
    ctx.prec = PF; fe = ORIG['feps2'](j, 14, 700, 28, A(RP.ALPHA1))
    export('F6/Feps2/%d' % j, fe, 'Feps2_%d = certified upper bound of int_14^700 (28/y) |d_s^%d R_eps|^2 dy/y at alpha_1 = 3/20000 (r3_forcing.feps2, 400 geometric cells)' % (j, j),
           chain=arbstr(R3J['levels'][str(j)]['Feps2']), chain_src='r3_forcing.json levels.%d.Feps2 (15-digit print)' % j, tol=Fr(1, 10**13), two_sided=True,
           tol_note='chain value printed with 15 digits')
ctx.prec = PF
P_ = A(Fr('1.0246')); Iint = arb(28) * ((arb(700) ** (2 * P_ - 1) - arb(14) ** (2 * P_ - 1)) / (2 * P_ - 1))
export('F6/I_int', Iint, 'I_int = 28 int_14^700 y^(2p-2) dy = 28 (700^(2p-1) - 14^(2p-1))/(2p-1), p = 1.0246 (assembly_rep.py:127)',
       chain=arbstr(R3J['Iint_14_700']), chain_src='r3_forcing.json Iint_14_700 (20-digit print)', tol=Fr(1, 10**15), two_sided=True)
for y_ in (60, 350, 700):
    ctx.prec = PF; u_ = L.U_of_y(y_)
    export('F7/U(alpha1,%d)' % y_, u_, 'U(alpha_1, %d) = 1.3056 * (3/20000) * %d^1.0246 (arlib.U_of_y; weights_t2.py:127 asserts)' % (y_, y_))

# ================================================================== completeness, cross-check vs the replay's own field values
assert set(EXPORT) == set(T2F), ('field set differs from the CONV_FIX2 tree', sorted(set(EXPORT) ^ set(T2F)))
FAM = {}
for k in EXPORT: FAM[k.split('/')[0]] = FAM.get(k.split('/')[0], 0) + 1
assert FAM == {'F1': 32, 'F2': 25, 'F3': 1, 'F4': 9, 'F5': 4, 'F6': 3, 'F7': 3}, FAM
worst = min(((Fr(e['margin_vs_U0_v2']), k) for k, e in EXPORT.items() if e.get('margin_vs_U0_v2')), key=lambda t: t[0])
say('families', FAM, ' worst margin vs U0 v2 literal: %s (%s)' % (float(worst[0]), worst[1]))

# ================================================================== inputs, pins, output
INPUTS = sorted(set([RPCOPY, RPSRC, TREE_V1, TREE_V2, MANI, LEAN + '/Consts.lean', LEAN + '/Defs.lean',
    C + '/out/weights_t2.json', C + '/out/ramp_rep.json', C + '/out/outer_L2.json', C + '/out/asm_design_N2ref.json', C + '/out/hjw_rep.json',
    C + '/out/A_interface.json', C + '/rigor/weights_t2.py', C + '/rigor/weights_rep.py', C + '/rigor/ramp_rep.py', C + '/rigor/outer_L2.py',
    C + '/rigor/assembly_rep.py', C + '/rigor/arlib.py', C + '/base_ibp/rigor/weights_exact.py', C + '/base_ibp/rigor/assembly_arb.py',
    C + '/base_ibp/rigor/arbio.py', C + '/base_ibp/rigor/tables_exact.pkl', C + '/base_ibp/lemmaS_F10p_M0.52.json', C + '/base_ibp/rigor/cap_F10p.json',
    C + '/base_ibp/rigor/weights_exact.json', C + '/base_ibp/rigor/ramp_tables.json', CH + '/r3/r3_forcing.py', CH + '/r3/r3_forcing.json', CH + '/v36cfg.py',
    CH + '/n1/out/n1_chart_fin13v4c.json', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json',
    '/home/claude/s1spec/step4/p2/out_v38/f12/f12_sliver.json', '/home/claude/s1spec/step4/p2/v38/f12_sliver_v38.py',
    '/home/claude/s1spec/writeup/lean_wp/WP23a_U0/tools/d1_replay.py', '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/ChartTrue.lean',
    os.path.abspath(__file__)]))
# modules actually loaded from the chain tree (catch anything not listed)
for mn, mo in sorted(sys.modules.items()):
    f = getattr(mo, '__file__', None)
    if f and (f.startswith('/home/claude/s1spec/') or f.startswith('/mnt/c/')) and os.path.abspath(f) not in INPUTS: INPUTS.append(os.path.abspath(f))
INPUTS = sorted(set(INPUTS))
inp = {}; pinned = {}; unpinned = []
for p in INPUTS:
    h = sha(p); inp[p] = h; ps = PINS.get(os.path.normpath(p))
    if ps:
        assert h in ps, ('input does not match its manifest_v38 pin', p, h, ps); pinned[p] = h
    else: unpinned.append(p)
say('inputs: %d, pinned in manifest_v38 (asserted): %d, unpinned: %d' % (len(inp), len(pinned), len(unpinned)))
out = dict(
    what='d1_export (tag v4c_d1export): certified Num fields of the Lean (D1) tree, levels 0 and 1 (77 fields: F1 32, F2 25, F3 1, F4 9, F5 4, F6 3, F7 3)',
    model=dict(prec_field=PF, coef_tree_prec=RP.PREC_TREE, literal_sig_digits=RP.SIG, raw='smallest double >= certified upper end', lit='14-digit decimal >= raw',
               ln2='exact arb in every basis function and weight (symbolic in Lean); Lean coefficient literals derived with Mathlib d9 enclosure (bound Lean can prove)',
               coefficient_lists='literal (14-digit outward) merged per basis function; Lean must prove true coefficient <= literal and use these lists verbatim (comps_sha256)'),
    families=FAM, fields=EXPORT,
    pins=dict(manifest=MANI, manifest_sha256=sha(MANI), pinned=pinned, unpinned=unpinned),
    args=dict(argv=['d1_export.py'] + sys.argv[1:], python=sys.version.split()[0], platform=platform.platform(),
              env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE', 'V36_VER', 'V36_R3', 'V36_R2')},
              flint=getattr(sys.modules['flint'], '__version__', '?'), inputs=inp),
    log=LOG)
tmp = CLA.out + '.tmp'; json.dump(out, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, CLA.out)
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, file=sys.stderr)
print('wrote', CLA.out)
