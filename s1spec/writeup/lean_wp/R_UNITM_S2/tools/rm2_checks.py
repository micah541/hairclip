"""RM2 (review of UNITM_S2) small checks. Read-only on everything except argv[1] (output json).
 (1) rerun of g1_replay (out/g1_replay.json) vs the writer's out/run1: nodes identical; rooms recomputed here
     independently from Const.lean literals (Fraction) and the exact dyadic upper ends.
 (2) arithmetic of the |k|(|u0|+1/40) < 1 derivation from NumE0T.drift (AG_MIN literal), exact rationals.
 (3) bump regularity: eta1 = LB s (1-s^2)^4, eta3 = LB^3 s^3 (1-s^2)^4/6: derivatives 0..3 vanish at s = 1, the 4th
     does not; odd jets at 0 (the 2x2 system for a, b is triangular and solvable).
 (4) sign conditions needed by the reduction: mI*, offab, sl*, gq*, Mc*, sg*, sM* literals >= 0.
"""
import sys, json, re
from fractions import Fraction
import sympy as sp
R = '/home/claude/s1spec/writeup/lean_wp/R_UNITM_S2/out/g1_replay.json'
W = '/home/claude/s1spec/writeup/lean_wp/UNITM_S2/out/run1/g1_replay.json'
CONST = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/ModM/Const.lean'
E02C = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S/Const.lean'
out = {}
r = json.load(open(R)); w = json.load(open(W))
out['rerun_nodes_identical'] = (r['nodes'] == w['nodes'])
out['rerun_inputs_identical'] = (r['args']['inputs'] == w['args']['inputs'])
out['n_nodes'] = r['n_nodes']; out['nboxes'] = r['nboxes']; out['nstrip'] = r['nstrip']
src = open(CONST).read(); body = src[src.index('def modC : ModC where'):]
lit = dict(re.findall(r'^\s+(\w+) := (-?[0-9.]+(?:e-?[0-9]+)?)\s*$', body, re.M))
rooms = {}; bad = []
for nm, v in r['nodes'].items():
    n, d = v['cert_upper_exact_dyadic'].split('/'); U = Fraction(int(n), int(d)); L = Fraction(lit[v['lean_field']])
    assert d and (int(d) & (int(d) - 1)) == 0, 'not dyadic'
    rooms[nm] = float((L - U) / U) if U else None
    if L < U: bad.append(nm)
    if float(U) != v['pinned']: bad.append(nm + ':pinned')
out['independent_rooms_all_nonneg'] = (not bad); out['bad'] = bad
out['min_rel_room'] = min(x for x in rooms.values() if x is not None); out['argmin'] = min((x, k) for k, x in rooms.items() if x is not None)[1]
out['max_rel_room'] = max(x for x in rooms.values() if x is not None)
fields = sorted({v['lean_field'] for v in r['nodes'].values()})
out['n_fields'] = len(fields); out['all_literals_nonneg'] = all(Fraction(lit[f]) >= 0 for f in fields)
out['mI2_literal'] = lit['mI2']
# (2)
s2 = open(E02C).read(); ag = Fraction(re.search(r'AG_MIN := ([0-9.]+)', s2).group(1))
t = 1 - ag; kmax = t / Fraction(2, 100)
out['AG_MIN'] = float(ag); out['kmax_from_drift'] = float(kmax)
out['bound_k_u0_plus_1_40_at_5e-4'] = float(6 * t)          # |k|(|u0(a)|+1/40) <= 6t - 0.12|k| + 0.025|k| <= 6t
out['lt_one'] = bool(6 * t < 1)
# (3)
s = sp.Symbol('s'); LB = sp.Symbol('LB', positive=True); z = (1 - s**2)**4
e1 = LB * s * z; e3 = LB**3 * s**3 * z / 6
out['bump_vanish_orders_at_1'] = {nm: [int(sp.simplify(sp.diff(e, s, j).subs(s, 1)) == 0) for j in range(6)] for nm, e in (('eta1', e1), ('eta3', e3))}
out['bump_odd_jets_at_0'] = {nm: [str(sp.diff(e, s, j).subs(s, 0)) for j in (1, 3)] for nm, e in (('eta1', e1), ('eta3', e3))}
json.dump(out, open(sys.argv[1], 'w'), indent=1, sort_keys=True); print(json.dumps(out, indent=1, sort_keys=True))
