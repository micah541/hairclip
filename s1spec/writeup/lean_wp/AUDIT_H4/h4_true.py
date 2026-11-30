"""AUDIT_H4: (H4) for the TRUE hand-off curve on y in [14, 700], from pinned step-4 outputs only (no stage rerun).
Base (stage 12, win_arb item (e), both ball sets, 32 t_c balls): along consecutive cells, cos(phi~) >= c_min, phi~ = theta~ - Theta;
  shells chain: x-cells in (13.5, 64), first y-hull top < 14; windows/h2f chain: x-cells in (45, 725), last y-hull bottom > 700.
True curve gamma = Gamma~ + e nu~ (Theorem P2), parametrised by base arclength x (same cells):
  gamma' = (1 - k~ e) T~ + e' nu~, so arg gamma' = theta~ + beta, tan beta = e'/(1 - k~ e), |beta| <= atan(b/(1 - K)),
  b = P2 box for |e'| (n3_b1.json args: b0 for y >= 28, eta1 below; asserted by n3boxes at Ybar_box = 1.7e-12 >= Ybar = 1e-12),
  K = sup|k~ e| on the P2 boxes (stage 22, C1_ke.json).
  Y_t(x) = Re(e^{-i Theta}(gamma - x_c))/lam:  dY_t/dx = |gamma'| cos(phi~ + beta)/lam > 0  if  acos(c_min) + beta_max < pi/2.
  |Y_t - Y~| <= |e|/lam;  |e| <= eta1 for x <= 34.25 (tip box), |e| <= 1.7 E(x), E = c_e Ybox + sqrtF0 ((x - X0)^3/84)^(1/2) for y >= 28.
arb, outward.  usage: python3 -I -B h4_true.py   -> h4_true.json (same dir)"""
import json, glob, hashlib, math, os, sys
from flint import arb, ctx
ctx.prec = 128
S4 = '/home/claude/s1spec/step4'; P2 = f'{S4}/p2'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'h4_true.json')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
UP = lambda v: math.nextafter(float(v.upper()), math.inf); LO = lambda v: math.nextafter(float(v.lower()), -math.inf)
man = json.load(open(f'{P2}/out_v38/FINAL_manifest_v38.json'))
pins = {}
for s in man['stages']:
    for o in s['outputs'] + s['inputs']:
        pins.setdefault(o['path'], set()).add(o['sha256'])
def pinned(rel):
    p = rel if rel.startswith('/') else f'/home/claude/s1spec/step4/{rel}'
    keyrel = rel if not rel.startswith('/') else rel
    h = sha(p)
    ok = h in pins.get(keyrel, set()) or h in pins.get(p, set())
    assert ok, ('not pinned in manifest_v38 with this hash', rel)
    return p, h
inputs = {}
# ---- base: stage 12 coverage
W = sorted(glob.glob(f'{P2}/out_v33/m9/win_arb_*_*.json')); assert len(W) == 64
cov = {'shells': [], 'windows': [], 'h2f': []}
for f in W:
    p, h = pinned(os.path.relpath(f, S4)); inputs[p] = h
    c = json.load(open(f))['coverage']
    for k in cov: cov[k].append(c[k])
cmin = min(min(c['min_cos_phi'] for c in cov[k]) for k in cov)
sh_first = max(c['first_yhi'] for c in cov['shells']); sh_last = min(c['last_ylo'] for c in cov['shells'])
w_first = max(c['first_yhi'] for c in cov['windows'] + cov['h2f']); w_last = min(c['last_ylo'] for c in cov['windows'] + cov['h2f'])
assert sh_first < 14 and w_last > 700 and sh_last > w_first        # chains overlap in y (and in x: (13.5,64) vs (45,725))
# ---- P2 boxes
p, h = pinned('p2/t8se/constants/n3_b1.json'); inputs[p] = h
na = json.load(open(p))['args']; b0, eta1, Ybox = arb(repr(na['b0'])), arb(repr(na['eta1'])), arb(na['Y'])
assert float(Ybox.lower()) >= 1e-12
p, h = pinned('p2/out_v38/iface/C1_ke.json'); inputs[p] = h
ck = json.load(open(p)); assert ck['ok']; K = arb(repr(ck['sup_ke']))
p, h = pinned('p2/out_v33/t9_h2f.json'); inputs[p] = h
th = json.load(open(p)); bx = th['boxes']; assert bx['Y'] == na['Y'] and bx['b0'] == na['b0']
ce, sF0 = arb(repr(bx['c_e'])), arb(repr(bx['sqrtF0_at_Y'])); lam_lo = arb(repr(th['frame']['lam'][0]))
assert float(lam_lo.lower()) > 0.99
# ---- angle
b = b0 if b0 > eta1 else eta1
phib = arb(repr(cmin)).acos()                                         # |phi~| <= acos(c_min) (acos decreasing; c_min is a lower bound)
beta = (b / (1 - K)).atan()
phit = phib + beta
assert phit.upper() < (arb.pi() / 2).lower()
cos_t = phit.cos(); tan_t = phit.tan()
beta_sharp = (arb('2.375e-4') / (1 - K)).atan()                       # n3boxes_final_B.log certified sup|e'| (informational)
# ---- coverage of [14, 700] by the true arc
X0 = arb('2.2490776515'); xmax = arb('726')                            # last W cell: start <= 725, length <= LC = 0.5 (hrel ~ 1e-7)
E = ce * Ybox + sF0 * ((xmax - X0) ** 3 / 84).sqrt()
dY_hi = 1.7 * E / lam_lo; dY_lo = eta1 / lam_lo                       # first shell cell: x in the tip box (x <= 34.25)
low_end = arb(repr(sh_first)) + dY_lo; high_end = arb(repr(w_last)) - dY_hi
assert low_end.upper() < 14 and high_end.lower() > 700
res = dict(label='[cert] arb outward, pinned inputs only', ok=True,
           base=dict(min_cos_phi=cmin, phi_base_max=UP(phib), shells_first_yhi=sh_first, shells_last_ylo=sh_last,
                     windows_first_yhi=w_first, windows_last_ylo=w_last),
           transfer=dict(e1_box=UP(b), sup_ke=UP(K), beta_max=UP(beta), beta_sharp_info=UP(beta_sharp)),
           true=dict(phi_true_max=UP(phit), min_cos_phi_true=LO(cos_t), max_slope_tan=UP(tan_t),
                     angle_margin_pi2_over_phi=LO((arb.pi() / 2) / phit), Y_true_first_hi=UP(low_end), Y_true_last_lo=LO(high_end),
                     dY_far_max=UP(dY_hi), dY_tip_max=UP(dY_lo)),
           args=dict(argv=sys.argv, script_sha256=sha(os.path.abspath(__file__)), inputs=inputs,
                     manifest=dict(path=f'{P2}/out_v38/FINAL_manifest_v38.json', sha256=sha(f'{P2}/out_v38/FINAL_manifest_v38.json'))))
json.dump(res, open(OUT + '.tmp', 'w'), indent=1); os.replace(OUT + '.tmp', OUT)
print(json.dumps({k: res[k] for k in ('base', 'transfer', 'true')}, indent=1))
