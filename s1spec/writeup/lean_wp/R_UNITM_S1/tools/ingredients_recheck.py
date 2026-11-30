"""RM1 review tool: independent recheck of the modC ingredient literals that numerics_table cannot fully check
(composites and the G-b box), and of the NlPair / Qfull ingredient keys.  Exact Fractions; own interval code.
usage: nice -n 19 python3 -I -B ingredients_recheck.py"""
import json, re, math
from fractions import Fraction as Fr
V = '/home/claude/s1spec/step3nl_v4c/'
SNAP = '/home/claude/s1spec/writeup/lean_wp/UNITM_S1/snap/'
s = open(SNAP + 'Const.lean', encoding='utf-8').read()
b = s[s.index('def modC'):]
C = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^\s+(\w+) := (-?[0-9][0-9.eE+-]*)\s*$', b, re.M)}
J = lambda p: json.load(open(p))
LI = J(V + 'agent_mod/lemma/lem_integrals.json'); LY = J('/home/claude/s1spec/step3/lyap_consts2.json'); P3 = J(V + 'psi3ip.json')
PF = J(V + 'agent_mod/bloop/pair_f3.json'); G8 = J(V + 'agent_mod/gram8_g1s4.json')['G']; BL = J(V + 'agent_mod/bloop/bloop.json')
RN = J(V + 'agent_mod/ibp/run_0.0005_0.02_n8.json'); MI = J(V + 'agent_mod/ibp/mod_ibp.json'); FI = J(V + 'agent_mod/ibp/final_5e-4.json')
R2 = J(V + 'v4bcert/out/r2_strip_ibp.json'); E0 = J(V + 'v4bcert/out/e0_lemma_consts.json')
SP = LI['SP']; bad = []
def chk(name, ok, info=''):
    print(('OK  ' if ok else 'FAIL'), name, info)
    if not ok: bad.append(name)
F = lambda x: Fr(x)   # exact value of the double
# ---- G-a composites (exact sums of the certificate doubles; literal must be outward of them)
chk('g13', C['g13'] >= F(LY['psif3'][0]) + F(SP['1_F']), float(C['g13']))
chk('g23', C['g23'] >= F(LY['psif3'][1]) + F(SP['2_F']), float(C['g23']))
for nm, key, sk in (('r0', 'psi3_f1', 'y_1'), ('r1', 'psi3_f2', 'y_2'), ('g33L', 'psi3_f3', 'y_F')):
    chk(nm + 'lo', C[nm + 'lo'] <= F(P3[key][0]) - F(SP[sk])); chk(nm + 'hi', C[nm + 'hi'] >= F(P3[key][1]) + F(SP[sk]))
chk('g33P inside g33L', C['g33Llo'] <= C['g33Plo'] <= C['g33Phi'] <= C['g33Lhi'], (float(C['g33Plo']), float(C['g33Phi']), float(C['g33Llo']), float(C['g33Lhi'])))
chk('g33P = pair_f3 g0 outward', C['g33Plo'] <= F(PF['g0'][0]) and C['g33Phi'] >= F(PF['g0'][1]))
for nm, (i, j) in (('m00', (6, 6)), ('m01', (6, 7)), ('m11', (7, 7))):
    lo = min(F(G8[i][j][0]), F(G8[j][i][0])); hi = max(F(G8[i][j][1]), F(G8[j][i][1]))
    chk(nm, C[nm + 'lo'] <= lo and C[nm + 'hi'] >= hi)
# ---- G-b: interval Schur complement of gram8 (rows 0,1 = L*f1, L*f2; 6,7 = f1, f2), exact rational interval arithmetic
class I:
    def __init__(s, lo, hi): s.lo, s.hi = Fr(lo), Fr(hi); assert s.lo <= s.hi
    def __add__(s, o): return I(s.lo + o.lo, s.hi + o.hi)
    def __sub__(s, o): return I(s.lo - o.hi, s.hi - o.lo)
    def __neg__(s): return I(-s.hi, -s.lo)
    def __mul__(s, o):
        p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]; return I(min(p), max(p))
    def inv(s):
        assert s.lo > 0 or s.hi < 0; return I(1 / s.hi, 1 / s.lo)
g = [[I(G8[i][j][0], G8[i][j][1]) for j in range(8)] for i in range(8)]
M = [[g[6][6], g[6][7]], [g[7][6], g[7][7]]]
det = M[0][0] * M[1][1] - M[0][1] * M[1][0]; di = det.inv()
Mi = [[M[1][1] * di, (-M[0][1]) * di], [(-M[1][0]) * di, M[0][0] * di]]
def schur(a, b_):
    t = g[a][b_]
    for i in range(2):
        for j in range(2): t = t - g[a][6 + i] * Mi[i][j] * g[6 + j][b_]
    return t
Gp = {(0, 0): schur(0, 0), (0, 1): schur(0, 1), (1, 0): schur(1, 0), (1, 1): schur(1, 1)}
for nm, key in (('gp00', (0, 0)), ('gp11', (1, 1))):
    chk('G-b ' + nm, C[nm + 'lo'] <= Gp[key].lo and C[nm + 'hi'] >= Gp[key].hi, (float(Gp[key].lo), float(Gp[key].hi), float(C[nm + 'lo']), float(C[nm + 'hi'])))
lo01 = max(Gp[(0, 1)].lo, Gp[(1, 0)].lo); hi01 = min(Gp[(0, 1)].hi, Gp[(1, 0)].hi)
chk('G-b gp01', C['gp01lo'] <= lo01 and C['gp01hi'] >= hi01, (float(lo01), float(hi01), float(C['gp01lo']), float(C['gp01hi'])))
# ---- NlPair ingredients vs run_n8 / mod_ibp strip
comps = ['a', 'b', 'beta']; KEYS = ('00', '01', '11', '02', '12', '22')
ok = True
for i, c in enumerate(comps):
    ok &= C[f'mI{i}'] >= F(RN['m_i'][c])
    for k in KEYS: ok &= C[f'gq{i}_{k}'] >= F(RN['core'][c]['gam'][k])
    for m in (1, 2, 3): ok &= C[f'Mc{i}_{m}'] >= F(RN['core'][c][f'M{m}'])
chk('NlPair core (m_i, gam, M) >= run_n8', ok); chk('offab >= run_n8', C['offab'] >= F(RN['offdiag_ab']))
ok = True; src = {}
for i, c in enumerate(comps):
    st = RN['strip_L1'][c]; st2 = MI['alpha_max_5e-4']['strip'][c]; st3 = FI['strip'][c]
    for k in KEYS:
        ok &= C[f'sg{i}_{k}'] >= max(F(st['gam'][k]), F(st2['quad_gamma_L1'][k]), F(st3['quad_gamma_L1'][k]))
    for m in (1, 2, 3): ok &= C[f'sM{i}_{m}'] >= max(F(st[f'M{m}']), F(st2[f'cubic_M{m}_L1']), F(st3[f'cubic_M{m}_L1']))
    ok &= C[f'sl{i}'] >= max(F(RN['L1k_strip_i'][c]), F(st2['linear_alpha_S0']), F(st3['linear_alpha_S0']))
chk('NlPair strip (sg, sM, sl) >= run_n8.strip_L1 = mod_ibp.strip = final.strip', ok)
chk('NlBox = final_5e-4 hypotheses', FI['hypotheses'] == dict(alpha_max=0.0005, A_max=0.001, W1_max=0.001, strip_sup_w_wprime=0.02, jet_box_core=0.02), FI['hypotheses'])
chk('run_n8 alpha1, eta', RN['alpha1'] == 0.0005 and RN['eta'] == 0.02)
# ---- strip commutator
ok = True
for j in range(3):
    for i in range(4): ok &= C[f'kap{j}_{i}'] >= F(LI[f'kappa_{j + 1}'][i])
    ok &= C[f'kapR{j}_2'] >= F(R2['kappa_new'][str(j + 1)][2])
    ok &= R2['kappa_new'][str(j + 1)][0] == LI[f'kappa_{j + 1}'][0] and R2['kappa_new'][str(j + 1)][1] == LI[f'kappa_{j + 1}'][1] and R2['kappa_new'][str(j + 1)][3] == 0.0
chk('kappa (U-3) and kappa_new (R-2)', ok)
# ---- E matrix
ok = True
for j in range(3):
    for nm, key in (('e1', 'e1'), ('e2', 'e2'), ('Pq1', 'Pq1'), ('Pc1', 'Pc1'), ('Pq0', 'Pq0'), ('Pc0', 'Pc0'), ('ISq', 'ISq'), ('ISc', 'ISc'), ('ISqk', 'ISqk'), ('ISck', 'ISck')):
        ok &= C[f'{nm}_{j}'] >= F(LI[f'{key}_{j + 1}'])
chk('E-matrix literals >= lem_integrals', ok)
print('bloop keys', list(BL.keys())[:40]); print('pair_f3 keys', list(PF.keys())); print('e0_lemma keys', [k for k in E0.keys()][:60])
print('modC E0 fields', {k: float(v) for k, v in C.items() if k in ('c13lo', 'c13hi', 'c23lo', 'c23hi', 'Qfull', 'h2chi', 'N3Pi', 'qblSup', 'stripBR2', 'stripABR2')})
print('FAILURES', bad)
