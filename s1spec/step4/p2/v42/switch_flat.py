"""switch_flat.py (review R_P2V43 M-1): the switch value Y(tau_a) with the FLATTENED weight W_inf = (1+X^2)^-2, X = ell Phi(x/ell), instead of (1+x^2)^-2 in V0, V2.
Phi(s) = s (s <= 1/2), Phi' = 1 - psi(2s-1), psi(u) = u^5 (21/4 - 49/8 u + 15/8 u^2) (t8se/weights.py; far7.py).  Per-cell bounds E_j >= sup|e^(j)| are read from
out/switch_s2.json (cells_mod; decimal doubles), the sums repeat switch.py energies() in arb with outward cells: cell ends moved 2 ulps outward, W_inf at the left end
(X is increasing).  Check: with the plain weight the script's value is >= the pinned one and within 1e-9 of it.  -> out_v42/switch_flat.json"""
import sys, json, math, importlib.util, hashlib
S4 = '/home/claude/s1spec/step4'; sys.argv = [S4 + '/p2/switch.py']; sys.path.insert(0, S4 + '/p2')
sp = importlib.util.spec_from_file_location('switch', S4 + '/p2/switch.py'); SW = importlib.util.module_from_spec(sp); sp.loader.exec_module(SW)
from flint import arb, arb_poly, ctx
ctx.prec = 128
d = json.load(open(S4 + '/p2/out/switch_s2.json')); mu = arb(repr(json.load(open(S4 + '/t7/constants.json'))['meta']['closure']['mu_e'])); m = d['modulated']
ell = arb(d['raw']['meta']['ell'], 1e-12)                                    # float midpoint of a ball of radius < 1e-15 rel; only the weight uses it
R = json.load(open(S4 + '/p2/t6c/residuals.json')); r2 = [r for r in R['per_slab'] if r['slab'] == 2][0]['scalars']['range_ell']; assert r2[0] < d['raw']['meta']['ell'] < r2[1]
psi = arb_poly([0] * 5 + [arb(21) / 4, -arb(49) / 8, arb(15) / 8]); I = psi.integral()
def Phi(s): return s if float(s.upper()) <= .5 else s - I(2 * s - 1) / 2 if float(s.lower()) >= .5 else s - I(arb(0).union(2 * s - 1).union(arb(0))) / 2
assert Phi(arb(1)).contains(arb('0.8828125'))
dn = lambda v: math.nextafter(math.nextafter(v, -math.inf), -math.inf); up = lambda v: math.nextafter(math.nextafter(v, math.inf), math.inf)
V = {k: [arb(0), arb(0)] for k in ('plain', 'flat')}; mxr = 0.0; prev = None
for c in d['cells_mod']:
    a, b = max(dn(c['x'][0]), 0.0), up(c['x'][1]); E = [arb(v) for v in c['E']]; assert prev is None or a <= prev; prev = b
    if b <= 10.25: continue
    aL = arb(a); h = arb(b) - aL; z, z1, z2 = (v.abs_upper() for v in SW.step_hull(aL, arb(b), arb('10.25'), arb(6)))
    X = ell * Phi(aL / ell); W = dict(plain=(1 + aL * aL) ** -2, flat=(1 + X * X) ** -2); mxr = max(mxr, float((W['flat'] / W['plain']).upper()))
    for k in V: V[k][0] += W[k] * h * (z * E[1]) ** 2; V[k][1] += W[k] * h * (z2 * E[1] + 2 * z1 * E[2] + z * E[3]) ** 2
A, B = arb(m['A']), arb(m['B']); out = {}
assert prev >= float(ell.upper()) - 1e-9
for k in V:
    v0, v2 = V[k][0].sqrt(), V[k][1].sqrt(); Y = (A * A + SW.EPS * B * B + mu * (v0 * v0 + SW.EPSI * v2 * v2)).sqrt(); out[k] = dict(V0=SW.ub(v0), V2=SW.ub(v2), Y=SW.ub(Y))
assert m['V0'] <= out['plain']['V0'] * (1 + 1e-15) and abs(out['plain']['V0'] / m['V0'] - 1) < 1e-9 and abs(out['plain']['V2'] / m['V2'] - 1) < 1e-9 and abs(out['plain']['Y'] / m['Y_raw'] - 1) < 1e-9
out.update(pinned=dict(V0=m['V0'], V2=m['V2'], Y=m['Y_raw']), max_weight_ratio=mxr, rel_change_Y=out['flat']['Y'] / m['Y_raw'] - 1, Y0_used=6.21e-13, room=6.21e-13 / out['flat']['Y'], ok=arb(out['flat']['Y']) < arb('6.21e-13'),
           inputs={f: hashlib.sha256(open(f'{S4}/{f}', 'rb').read()).hexdigest() for f in ('p2/out/switch_s2.json', 't7/constants.json', 'p2/switch.py', 'p2/t6c/residuals.json')},
           note='F_j already uses weights that cover the flattening (energies() docstring; R_P2V43 M-1); A, B live on x <= 34.25 where W is not used')
assert out['ok']; json.dump(out, open(S4 + '/p2/out_v42/switch_flat.json', 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k != 'inputs'}))
