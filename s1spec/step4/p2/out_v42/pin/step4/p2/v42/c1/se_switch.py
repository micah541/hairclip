"""C1_AUDIT S-2: the switch lemma (p2/switch.py:28,114) bounds the graph error over the UNCORRECTED base polished_v2; Theorem P2 uses the (SE)-corrected
base k^ = k~ + (a1/ell) B(u) + (a2/ell^2) B'(u), u = x/ell in [0.6, 0.8] (p2/t6c/slabc.py:4-6).  This script bounds the change of sqrt(F_j)(tau_a), V0, V2.
The two bases agree for x < 0.6 ell (all tip quantities, the constraints and the IFT are unchanged).  arb, outward; inputs pinned files, read only.
Difference of the graph functions (first order; the factor 2 covers products with e, k~ of size < 1e-2): |d e'| <= 2 sup|Dtheta|,
|d e^(j+2)| <= 2 sup|dk^(j)|  (j = 0,1,2) on x >= 0.6 ell.   usage: python3 -I se_switch.py OUT"""
import json, sys, math
from flint import arb, arb_poly, ctx
ctx.prec = 128
S4 = '/home/claude/s1spec/step4/p2'
r = [x for x in json.load(open(S4 + '/t6c/residuals.json'))['per_slab'] if x['slab'] == 2][0]
q = r['se_direct'][0] if isinstance(r['se_direct'], list) else r['se_direct']
a1, a2 = arb(repr(q['sharp']['a1'])), arb(repr(q['sharp']['a2']))   # subdivided-in-tau sups over slab 2 (slabc.py 'sharp'); the crude sups q['a1'], q['a2'] are x400 larger and do NOT suffice
L0, L1 = (arb(v) for v in r['scalars']['range_ell'])
sw = json.load(open(S4 + '/out/switch_s2.json'))['modulated']
psi = arb_poly([0, 1]) ** 6 * arb_poly([1, -1]) ** 6
I = psi.integral()(arb(1)); w = arb('0.2')
def sup(p):
    m = arb(0)
    for i in range(400):
        v = abs(p(arb((2 * i + 1) / 800, 1 / 800 * 1.0000001))).upper(); m = v if v > m else m
    return m
B = []; p = psi
for k in range(5): B.append(sup(p) / (w ** (k + 1) * I)); p = p.derivative()
dth = a1 + a2 / L0 * B[0]
dk = [a1 * B[j] / L0 ** (j + 1) + a2 * B[j + 1] / L0 ** (j + 2) for j in range(3)]
ej = [2 * dth] + [2 * v for v in dk]                           # e', e'', e''', e''''
len_ = L1 * arb('0.4'); ylo = arb('0.6') * L0 - 3; yhi = L1
dF = [(112 / ylo ** 2 * len_).sqrt() * ej[0]] + [(28 * yhi ** (2 * j - 2) * len_).sqrt() * ej[j] for j in (1, 2, 3)]
F = [arb(repr(v)) for v in sw['F_raw']]; F0 = [arb(s) for s in ('4e-23', '3e-22', '5e-19', '3.4e-15')]
Fn = [(f.sqrt() + d) ** 2 for f, d in zip(F, dF)]
dV0 = (len_ / ylo ** 4).sqrt() * ej[0]; dV2 = (len_ / ylo ** 4).sqrt() * ej[2]
Y = arb(repr(sw['Y_raw'])) + arb('0.036').sqrt() * (dV0 + dV2)
u = lambda v: math.nextafter(float(v.upper()), math.inf)
out = dict(a1=u(a1), a2=u(a2), ell=[float(L0), float(L1)], sup_Dtheta=u(dth), sup_dk=[u(v) for v in dk], sqrtF_switch=[u(f.sqrt()) for f in F],
           d_sqrtF=[u(v) for v in dF], F_corrected=[u(v) for v in Fn], F0_used=['4e-23', '3e-22', '5e-19', '3.4e-15'],
           Y_corrected=u(Y), Y0_used=6.21e-13, ok=bool(all(a < b for a, b in zip(Fn, F0)) and Y < arb('6.21e-13')))
json.dump(out, open(sys.argv[1], 'w'), indent=1); print(json.dumps(out))
