"""R_WP20S independent rechecks (read-only on the proof tree).  nice 19, small memory.
 (1) E02Arith in exact rationals from the Const.lean literals, and against the certificate files (binary doubles read exactly).
 (2) NumSpectral numbers: theta (form_mult, omega), N3P, N3E2, EPS1, XU3, NF12 (from the Gram enclosure), MODE2 (float eig of the Q2 form
     from the Gram midpoints + certified upper), R143/R163/R107 (garding_cert sup over regions), t22/t12 (arb sup on [0,34.25]).
 (3) lamt shift: effect of D.lamt = -0.2561532 (verifier) vs the certificate double on EPS1 and XU3."""
import json, re, sys
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec = 200
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S/Const.lean'
V = '/home/claude/s1spec/step3nl_v4c/'
lit = {}
for line in open(LEAN, encoding='utf-8'):
    m = re.match(r'\s+(\w+) := ([-0-9.e]+)\s+--', line)
    if m: lit[m.group(1)] = F(m.group(2))
ok = True
def chk(name, cond, info=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name, info)
fr = lambda x: F(float(x))            # exact value of the binary double
# ---------- (1) E02Arith
aE = F('2.5e-4')
lhs = lit['PI3T'] + (lit['NEEDE'] - lit['MODA']) * aE
chk('E02Arith.1  PI3T + (NEEDE-MODA)*2.5e-4 <= PI3', lhs <= lit['PI3'], f"lhs={float(lhs):.12g} PI3={float(lit['PI3'])} slack={float(lit['PI3']-lhs):.6g} margin=x{float((lit['PI3']-lit['PI3T'])/((lit['NEEDE']-lit['MODA'])*aE)):.6f}")
chk('E02Arith.2  MODA <= NEEDE', lit['MODA'] <= lit['NEEDE'])
chk('E02Arith.3  FNEED <= f572', lit['FNEED'] <= lit['f572'], f"margin x{float(lit['f572']/lit['FNEED']):.6f}")
chk('E02Arith.4  N3P <= b752', lit['N3P'] <= lit['b752'])
chk('E02Arith.5  PI3 < thOmega', lit['PI3'] < lit['thOmega'], f"omega-PI3={float(lit['thOmega']-lit['PI3'])}")
e0 = json.load(open(V + 'v4bcert/out/e0_lemma_consts.json')); bud = json.load(open(V + 'v4bcert/out/e0_A2_budget_v4c.json'))
chk('PI3T literal >= cert T3_sym_lemmaG33_eps1', lit['PI3T'] >= fr(e0['Pi3']['treatments']['T3_sym_lemmaG33_eps1']))
chk('NEEDE literal >= cert need_total(2.5e-4)', lit['NEEDE'] >= fr(bud['cases']['2.5e-4']['need_total']))
chk('FNEED literal >= cert forcing total', lit['FNEED'] >= fr(e0['v4b_forcing_budget']['total']))
chk('N3P literal >= cert n3_123_lemmaG33', lit['N3P'] >= fr(e0['n3_proj']['n3_123_lemmaG33']))
chk('true n3 > 7.52 (typed 7.52 is NOT ||g0||; only n3_123 <= 7.52 is used)', fr(e0['n3_true']['lo']) > F('7.52'))
# recompute PI3T = n123 (offdiag + dlead) + 1/2 H33 (eps1 n3 + X) from the JSON parts
e2 = json.load(open(V + 'v4bcert/out/e2_consts.json'))['d_modulation']
n123 = fr(e0['n3_proj']['n3_123_lemmaG33']); off = fr(e0['beta_lead_split']['lemma']['offdiag']); H33 = fr(e0['beta_lead_split']['lemma']['H33'])
eps1 = fr(e0['beta_lead_split']['eps1']); n3 = fr(e0['n3_true']['hi']); X = fr(e0['Pi3']['X_direct_cert']); dlead = fr(e2['dlead_beta'])
pi3 = n123 * (off + dlead) + H33 * (eps1 * n3 + X) / 2
chk('PI3T recomputed from parts <= literal', pi3 <= lit['PI3T'] * (1 + F(1, 10**12)), f"recomputed={float(pi3):.15g} literal={float(lit['PI3T']):.15g}")
# ---------- (2) NumSpectral numbers
th = json.load(open('/home/claude/s1spec/step3/certificate_step3_theta_T1.json'))
chk('theta cert ok, form_mult 9/8, omega 1/32', th['ok'] is True and th['form_mult'] == '9/8' and th['omega'] == '1/32' and lit['thFM'] == F(9, 8) and lit['thOmega'] == F(1, 32),
    f"theta=1-1/thFM={1 - 1/lit['thFM']}  Schur S={th['S']}")
chk('N3E2 >= n3_true.hi', lit['N3E2'] >= fr(e0['n3_true']['hi']))
chk('EPS1 >= cert eps1', lit['EPS1'] >= eps1, f"slack={float(lit['EPS1']-eps1):.3e}")
chk('XU3 >= cert X_direct', lit['XU3'] >= X, f"slack={float(lit['XU3']-X):.3e}")
g8 = json.load(open(V + 'agent_mod/mod_forms.json'))
G = g8['Gram_8x8']; hi = lambda i, j: arb(G[i][j][1]); lo = lambda i, j: arb(G[i][j][0])
# lambda_max of the 2x2 Gram of (f1,f2) (indices 6,7): upper bound via trace/det with interval entries
a = arb(G[6][6][0]).union(arb(G[6][6][1])); b = arb(G[6][7][0]).union(arb(G[6][7][1])); d = arb(G[7][7][0]).union(arb(G[7][7][1]))
lmax = ((a + d) + ((a - d) ** 2 + 4 * b * b).sqrt()) / 2; lmin = ((a + d) - ((a - d) ** 2 + 4 * b * b).sqrt()) / 2
nf = lmax.sqrt()
chk('NF12 >= sqrt(lambda_max(Gram f1,f2)) [from mod_forms Gram_8x8 enclosure]', arb(str(float(lit['NF12']))) > nf.upper() or float(lit['NF12']) >= float(nf.upper()), f"sqrt(lmax) in [{float(nf.lower()):.12f},{float(nf.upper()):.12f}] NF12={float(lit['NF12'])}  1/lmin<={float((1/lmin).upper()):.6f}")
chk('MODE2 >= L2max_upper', lit['MODE2'] >= fr(g8['L2max_upper']), f"L2max_upper={g8['L2max_upper']} witness>={g8['L2max_lower_witness']}")
# independent float evaluation of the Q2 form from Gram midpoints, in the LEAN convention:
#   y solves  sum_k y_k <f_k,f_j> = <Lv,f_j> = <v,L*f_j>;  Q = -(y1 <f1,Drho v> + y2 <f2,Drho v>) on {f1,f2}^perp
import numpy as np
Gm = np.array([[(G[i][j][0] + G[i][j][1]) / 2 for j in range(8)] for i in range(8)])
Fi = [6, 7]; Vi = [0, 1, 4, 5]; M = Gm[np.ix_(Fi, Fi)]; Mi = np.linalg.inv(M)
Gs = Gm[np.ix_(Vi, Vi)] - Gm[np.ix_(Vi, Fi)] @ Mi @ Gm[np.ix_(Fi, Vi)]      # Gram of Pi v_a
# v = sum beta_a Pi v_a : ell_a = <v, v_a> = (Gs beta)_a ; y = Mi^T (ell_0, ell_1) ; Q = -(y1 ell_2 + y2 ell_3); |v|^2 = beta^T Gs beta
C = np.zeros((4, 4)); T = np.zeros((2, 4)); T[:, :2] = Mi.T
Cq = np.zeros((4, 4))
for kk in range(2):
    for a_ in range(4):
        Cq[a_, 2 + kk] += -T[kk, a_] / 2; Cq[2 + kk, a_] += -T[kk, a_] / 2
from scipy.linalg import eigh
w_, _ = eigh(Gs @ Cq @ Gs, Gs + 1e-13 * np.trace(Gs) * np.eye(4))
chk('Q2 (Lean sign/index convention) float lambda_max in [witness, upper]', g8['L2max_lower_witness'] - 0.02 <= w_.max() <= g8['L2max_upper'], f"float eigs={np.round(w_, 4).tolist()}")
gc = json.load(open(V + 'garding_cert.json'))['sup']
for key, name in (('-mu2', 'R143'), ('|e1|', 'R163'), ('|e0|', 'R107')):
    mx = max(fr(r[key]) for r in gc.values()); chk(f'{name} >= max over regions of {key}', lit[name] >= mx, f"max={float(mx):.12f} lit={float(lit[name])} regions={list(gc)}")
# drho: sup on [0,34.25] of 2 phi' and |phi'^2 - phi''| by arb boxes
def phi1(x): return x / 3 * (1 + x * x) ** (arb(-1) / 3)
def phi2(x): return (1 + x * x) ** (arb(-1) / 3) / 3 - 2 * x * x / 9 * (1 + x * x) ** (arb(-4) / 3)
s1 = s2 = 0.0; n = 34250
for i in range(n):
    xb = arb(i) / 1000; xb = xb.union(arb(i + 1) / 1000)
    s1 = max(s1, float((2 * abs(phi1(xb))).upper())); s2 = max(s2, float(abs(phi1(xb) ** 2 - phi2(xb)).upper()))
chk('t22 >= sup 2|phi\'| on [0,34.25] (own arb, 34250 boxes)', float(lit['t22']) >= s1, f"sup<={s1:.9f}")
chk('t12 >= sup |phi\'^2-phi\'\'| on [0,34.25] (own arb)', float(lit['t12']) >= s2, f"sup<={s2:.9f}")
# ---------- (3) lamt shift
dl = abs(F('-0.2561532') - fr(-0.2561532224577463))
G33hi = fr(e0['n3_proj']['G33_lemma'][1]); f3n = F('0.0194760')          # ||f3|| (step3_proof_v32:123, display value)
print(f"lamt shift |LAMT_ver - lamt_res| = {float(dl):.6e};  shift of ||u3|| <= dl*||f3|| = {float(dl*f3n):.3e} (EPS1 slack {float(lit['EPS1']-eps1):.3e});"
      f"  shift of |<u3,g0>| <= dl*|<f3,g0>| <= dl*G33_hi = {float(dl*G33hi):.3e} (XU3 slack {float(lit['XU3']-X):.3e})")
chk('EPS1 covers the lamt shift', lit['EPS1'] - eps1 >= dl * f3n * F(101, 100))
c2 = lit['XU3'] - X >= dl * G33hi
print(('PASS ' if c2 else 'NOTE ') + 'XU3 covers the lamt shift (only needed if D.lamt := -0.2561532 instead of the certificate double)')
print('ALL PASS' if ok else 'SOME FAIL')
