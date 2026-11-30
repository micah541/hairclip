"""R_WP20S2: mini replay (kill-check preview for unit M, E0 side only).  Exact rationals.
Question: if Lean recomputes the composite constants LOOPC, HOB, H12AB, H12B, FNEED, NEEDE, Pi3^true from INGREDIENT literals
(each ingredient = the exact binary value of the certificate double, an upper bound; sqrt replaced by a rational upper bound),
is the result <= the coded literal of E02S/Const.lean?   Two variants of n_123: 'lem' (N3P, lemma G33) and 'int' (intersected G33, also certified).
This is NOT the gate G0 of DESIGN_NUMMOD (that one replays the whole of unit M); it only shows where the ulp-level problems are."""
import json, re, math
from fractions import Fraction as Fr
V = '/home/claude/s1spec/step3nl_v4c/'
J = lambda p: json.load(open(V + p))
lc = J('v4bcert/out/e0_lemma_consts.json'); bl = J('agent_mod/bloop/bloop.json'); C4 = J('v4cert/out/constants_v4.json')['constants']
E2 = J('v4bcert/out/e2v4b_constants.json')['constants']; E0 = J('v4bcert/out/e0v4b_constants.json')['constants']
LI = J('agent_mod/lemma/lem_integrals.json'); H2 = J('h2res.json'); fin = J('agent_mod/ibp/final_5e-4.json'); SD = J('v4bcert/out/e0_strip_drift.json')
G8 = json.load(open('/home/claude/s1spec/step3nl/agent_mod/gram8_g1s4.json'))
src = open('/home/claude/s1spec/writeup/lean_wp/WP20S2/snap/Const.lean').read(); blk = src[src.index('def e02C'):]
lit = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^\s+(\w+) := ([-+0-9.eE]+)\s', blk, re.M)}
def sqrt_up(x, digits=40):
    n = x.numerator * 10 ** (2 * digits) // x.denominator + 1
    return Fr(math.isqrt(n) + 1, 10 ** digits)
F = lambda v: Fr(v)
raw = lambda d, k: F(d[k]['raw'])
H33 = F(lc['beta_lead_split']['lemma']['H33']); H31 = F(lc['v4b_H3j']['H31'][1]); H32 = F(lc['v4b_H3j']['H32'][1])
e13 = max(abs(F(x)) for x in bl['e13']); e23 = max(abs(F(x)) for x in bl['e23']); r1 = F(bl['alpha2_remainders']['r1']); r2 = F(bl['alpha2_remainders']['r2'])
E33a = F(bl['E33_over_alpha=2<chi h2,f3>'][1]); h2n = sqrt_up(F(H2['h2_norm2_half'][1]))
en = sqrt_up(e13 * e13 + e23 * e23); rn = sqrt_up(r1 * r1 + r2 * r2)
AM = Fr('2.5e-4')
BETA0 = raw(C4, 'BETA0') + raw(C4, 'BETA0_dlead'); BETAF = raw(C4, 'BETAF'); PHIAB = raw(C4, 'PHIAB'); MAB = raw(C4, 'MAB'); dl_ab = raw(C4, 'CAB0_dlead'); dlead = raw(C4, 'BETA0_dlead')
GABN = raw(E0, 'GABN'); RA2 = raw(E0, 'RA2'); RB2 = raw(E0, 'RB2'); CDR = raw(E0, 'C_DR_CORE'); DAB = raw(E2, 'DAB')
Qfull = F(bl['Qfull_f123perp']['abs_upper']); m_new = F(fin['final']['core']['beta']['m_new']); la = F(fin['final']['core']['a']['lead']); lb = F(fin['final']['core']['b']['lead'])
off = F(lc['beta_lead_split']['lemma']['offdiag']); eps1 = F(lc['beta_lead_split']['eps1']); n3t = F(lc['n3_true']['hi']); X = F(lc['Pi3']['X_direct_cert'])
print('gram8 keys:', list(G8.keys())[:6] if isinstance(G8, dict) else type(G8))
def run(n3p, tag):
    LOOPC = n3p * H33 * (en + AM * rn)
    HOB = 2 * h2n + n3p * H33 * E33a
    # H12AB needs Ea (lem_integrals e1_j, e2_j)
    Ea = [[F(LI['e1_%d' % j]) for j in (1, 2)], [F(LI['e2_%d' % j]) for j in (1, 2)]]
    H12AB = n3p * (H31 * sqrt_up(Ea[0][0] ** 2 + Ea[1][0] ** 2) + H32 * sqrt_up(Ea[0][1] ** 2 + Ea[1][1] ** 2))
    T2 = 1 + n3p * BETAF
    fn = T2 + PHIAB * GABN * AM + 2 * AM * h2n * BETAF + AM * LOOPC * PHIAB + AM * n3p * H33 * E33a * BETAF + AM * (H12AB * PHIAB + lit['H12B'] * BETAF) + AM * AM * (RA2 + RB2) * PHIAB
    need = (Qfull + n3p * m_new + H33 * (r1 * la + r2 * lb) * n3p * AM + MAB * GABN * AM + H33 * en * MAB * n3p * AM + 2 * h2n * BETA0 + n3p * H33 * E33a * BETA0
            + CDR + (DAB + dl_ab) * (GABN + LOOPC) + H33 * AM * rn * MAB * n3p * AM)
    pi3 = n3p * (off + dlead) + H33 * (eps1 * n3t + X) / 2
    for nm, v, L in (('LOOPC', LOOPC, lit['LOOPC']), ('HOB', HOB, lit['HOB']), ('H12AB', H12AB, lit['H12AB']), ('FNEED', fn, lit['FNEED']), ('NEEDE', need, lit['NEEDE']), ('PI3T', pi3, lit['PI3T'])):
        print(f'  [{tag}] {nm:6s} recomputed {float(v):.16g}  literal {float(L):.16g}  ok {v <= L}  room (lit - v)/lit = {float((L - v) / L):.3e}')
    tot = pi3 + (need - 25) * AM
    print(f'  [{tag}] Pi3true + (N(aE) - 25) aE = {float(tot):.10g} <= 0.01607: {tot <= Fr("0.01607")}  (x{float((Fr("0.01607") - pi3) / ((need - 25) * AM)):.5f});  FNEED-recomputed <= 5.72: {fn <= Fr("5.72")}')
run(F(lc['n3_proj']['n3_123_lemmaG33']), 'lem')
run(F(lc['n3_proj']['n3_123_intersectedG33']), 'int')
