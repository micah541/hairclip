"""base_change.py [cert]: replaces the first-order factor 2 of C1_AUDIT/checks/se_switch.py by a proved bound (step4_proof_v4, Lemma "base change").
gamma is the normal graph e over the stored base G_0 at the switch; G_s has curvature k~ + s dk, dk = (a1/l) B(u) + (a2/l^2) B'(u), u = x/l (SE correction), s in [0,1].
Exact (sym44.py), with D_s = d/ds G_s, D' = dth nu_s, dth = a1 int B + (a2/l) B:
   d/ds e = -D_nu + g e',  g = (D_T - e dth)/(1 - k e);   D_T' = k D_nu,  D_nu' = dth - k D_T.
Along dx/ds = -g the top derivative drops:  |E_j(1) - E_j(0)| <= sup|D_nu^(j)| + sum_{i=1..j} C(j,i) sup|g^(i)| sup|E_{j+1-i}|,  E_j = e^(j), j = 1..4.
|D| <= int |dth| <= |a1| 0.4 l + |a2|.  Sups over x >= 0.6 l: E_j from the switch cells (cells_mod), k from the t6c jet hulls of slab 2.
usage: python3 -I base_change.py"""
import json, sys, math, os, hashlib
from math import comb
import importlib.util
import numpy as np
from flint import arb, arb_poly, ctx
sys.dont_write_bytecode = True
ctx.prec = 128
S4 = '/home/claude/s1spec/step4'; HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('t6reader', S4 + '/t6/reader.py'); RD = importlib.util.module_from_spec(sp); sp.loader.exec_module(RD); ctx.prec = 128
FR, FS = S4 + '/p2/t6c/residuals.json', S4 + '/p2/out/switch_s2.json'
r = [x for x in json.load(open(FR))['per_slab'] if x['slab'] == 2][0]; q = r['se_direct'][0]
a1, a2 = arb(repr(q['sharp']['a1'])), arb(repr(q['sharp']['a2'])); L0, L1 = (arb(repr(v)) for v in r['scalars']['range_ell'])
SW = json.load(open(FS)); sw = SW['modulated']; cells = SW['cells_mod']
psi = arb_poly([0, 1]) ** 6 * arb_poly([1, -1]) ** 6; I = psi.integral()(arb(1)); w = arb('0.2')
def sup(p):
    m = arb(0)
    for i in range(400): v = abs(p(arb((2 * i + 1) / 800, 1 / 800 * 1.0000001))).upper(); m = v if v > m else m
    return m
B = []; p = psi
for k in range(5): B.append(sup(p) / (w ** (k + 1) * I)); p = p.derivative()
dth0 = a1 + a2 / L0 * B[0]
dk = [a1 * B[j] / L0 ** (j + 1) + a2 * B[j + 1] / L0 ** (j + 2) for j in range(4)]          # |dk^(j)|, j = 0..3
dth = [dth0] + dk                                                                            # jets of dth, order 0..4
x0 = float((arb('0.6') * L0).lower()) - 1e-9
J = RD.jets(2, S4 + '/p2/t6c/jets'); X = J['x'].reshape(-1, 2); msk = X[:, 1] >= x0
kap = [arb(float(np.abs(J[f'k{m}'].reshape(-1, 2)[msk]).max()) * (1 + 1e-12)) + (dk[m] if m < 4 else 0) for m in range(5)]
kap[4] += a1 * arb(0) + a2 * arb(0) + 1e-15                                                 # |dk''''| not needed below; pad
E = [arb(max(c['E'][j] for c in cells if c['x'][1] >= x0)) for j in range(5)]
bar = [2 * v for v in E]                                                                     # first-exit bars for s in [0,1]
def mul(f, g): return [sum((comb(n, i) * f[i] * g[n - i] for i in range(n + 1)), arb(0)) for n in range(min(len(f), len(g)))]
DT = [a1 * arb('0.4') * L1 + a2]; DN = [a1 * arb('0.4') * L1 + a2]
for n in range(4):
    kn = sum((comb(n, i) * kap[i] * DN[n - i] for i in range(n + 1)), arb(0)); kt = sum((comb(n, i) * kap[i] * DT[n - i] for i in range(n + 1)), arb(0))
    DT.append(kn); DN.append(dth[n] + kt)
h = mul(kap, bar); G = [1 / (1 - h[0])]
for n in range(1, 5): G.append(sum((comb(n, i) * h[i] * G[n - i] for i in range(1, n + 1)), arb(0)) / (1 - h[0]))
g = mul([a + b for a, b in zip(DT, mul(bar, dth))], G)
dE = [DN[0]] + [DN[j] + sum((comb(j, i) * g[i] * bar[j + 1 - i] for i in range(1, j + 1)), arb(0)) for j in range(1, 5)]
u = lambda v: math.nextafter(float(arb(v).upper()), math.inf)
assert all(d < e for d, e in zip(dE, E)), 'first exit'                                       # E_j(s) < 2 E_j(0)
ratio = [u(dE[1] / dth[0])] + [u(dE[j + 2] / dk[j]) for j in range(3)]                       # the "factor", was 2
len_ = L1 * arb('0.4') + 1; ylo = arb('0.6') * L0 - 3; yhi = L1; jac = (1 + 10 * (g[0] + g[1])).sqrt()   # change of variables and weight ratio along the characteristics
dF = [(112 / ylo ** 2 * len_).sqrt() * dE[1]] + [(28 * yhi ** (2 * j - 2) * len_).sqrt() * dE[j + 1] for j in (1, 2, 3)]
F = [arb(repr(v)) for v in sw['F_raw']]; F0 = [arb(s) for s in ('4e-23', '3e-22', '5e-19', '3.4e-15')]
Fn = [(jac * f.sqrt() + jac * d) ** 2 * (1 + arb('1e-12')) for f, d in zip(F, dF)]
FL = 1 / arb('0.8828125') ** 4                                                               # W_inf <= Phi(1)^-4 (1+x^2)^-2 (flattened weight, review M-1)
dV = [(FL * len_ / ylo ** 4).sqrt() * dE[i] for i in (1, 3)]
# M-1: energies() of switch.py uses (1+x^2)^-2; W_inf differs only on x >= l/2: add (FL - 1) int_{x >= l/2} (1+x^2)^-2 E^2
hl = L0 / 2; tail = [((FL - 1) * sum((arb(c['x'][1]) - arb(c['x'][0])) * arb(c['E'][m]) ** 2 / (1 + arb(max(c['x'][0], float(hl.lower()))) ** 2) ** 2 for c in cells if c['x'][1] >= float(hl.lower()))).sqrt() for m in (1, 3)]
Y = arb(repr(sw['Y_raw'])) + arb('0.036').sqrt() * (dV[0] + dV[1] + tail[0] + tail[1])
out = dict(label='[cert]', a1=u(a1), a2=u(a2), D=u(DN[0]), kappa_far=[u(v) for v in kap], E_far=[u(v) for v in E], dE=[u(v) for v in dE], ratio_to_linear=ratio, g=[u(v) for v in g],
           d_sqrtF=[u(v) for v in dF], F_corrected=[u(v) for v in Fn], F0_used=[4e-23, 3e-22, 5e-19, 3.4e-15], flat_tail_V0_V2=[u(v) for v in tail], Y_corrected=u(Y), Y0_used=6.21e-13,
           ok=bool(all(a < b for a, b in zip(Fn, F0)) and Y < arb('6.21e-13')), inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in (FR, FS, os.path.abspath(__file__))})
json.dump(out, open(HERE + '/base_change.json', 'w'), indent=1); print(json.dumps(out, indent=1))
