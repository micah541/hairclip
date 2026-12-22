"""v43 h1check43.py [cert]: the pointwise boxes of n3far.py on 14.001 <= y <= 28.001 that n3boxes.py does not check, at Ybar = 1.7e-12 (every smaller Ybar covered):
 (a) y in [22, 28.001]: |f|^2 <= |f|^2_{L2}/L + 2 |f| |f'| on [22, 28] (L = 6; 28.001 is reached with [22, 28.001]), T_j = 28 y^{2j-2} there (y/y_l < 1/2):
     x^2|e'''| from F_2, F_3 (amp43, per slab) and x|e''| from F_1, F_2, both <= eta_F = 1e-2;
 (b) y in [14.001, 28.001]: x|e''| from V_1, V_2 (zeta = 1 for x >= 16.25), windows [x, x + 2]:  |e''|^2 <= W*^-1 (V_1^2/2 + 2 V_1 V_2), V_1^2 <= V_0 V_2 + c_1W V_0^2;
 (c) the thresholds used in the text of Lemma H: x_a >= 16.25, W* at x + 2 <= 26.2501, and the numbers of the excess (from amp43).
(d) the sliver y in [14, 14.0009224], where T_j > 0 but zeta < 1:  s = (16.25 - x)/6 <= 1.538e-4, 1 - zeta <= 35 s^4, |zeta'| <= 140 s^3/6, |zeta''| <= 420 s^2/36, |zeta'''| <= 840 s/216;
     r2 = max over levels p = 2j - 2 and m of (|T^(m)|^2/T on the sliver)/(the same at y = 18), T^(m) themselves likewise: every ramp cost density is a nonnegative
     quadratic form in these; leak = 8 r2 sum_{i>=1} (binom(m,i) |zeta^(i)|)^2 J_{m-i} / J_m, the share of w_m^2 not controlled by 2 (v^(m))^2.
No pointwise bound of e''' is used on y < 22.   usage: python3 -I h1check43.py -> out/h1check43.json"""
import sys, json, math, hashlib
from flint import arb, ctx
ctx.prec = 128
V43 = '/home/claude/s1spec/step4/p2/v43'; T8 = '/home/claude/s1spec/step4/p2/t8se/constants'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest(); U = lambda v: math.nextafter(float(v.upper()), math.inf)
AMP = V43 + '/out/amp43.json'; N3 = T8 + '/n3_b1.json'; CB = T8 + '/constants_b1.json'
amp, n3, cb = (json.load(open(p)) for p in (AMP, N3, CB)); Y = arb(n3['args']['Y']); X0 = arb('2.2490776515'); etaF = arb(repr(n3['args']['etaF'])); assert float(Y.mid()) == 1.7e-12
assert min(p['scalars']['ell'][0] for p in cb['per_slab']) - 2.25 > 60            # y/y_l < 1/2 up to y = 28.001
ps = amp['per_slab']; w3 = w2 = 0.0; x28 = arb('28.001') + X0; y = arb(22)
for i, s in enumerate(amp['slabs']):
    F = [(arb(repr(ps[str(j)]['aF'][i])) * Y + arb(repr(ps[str(j)]['bF'][i]))) for j in range(4)]     # sqrt F_j
    n = [F[j] / (28 * y ** (2 * j - 2)).sqrt() for j in range(4)]                                  # |e^{(j+1)... w_j}|_{L2(22, 28)}
    f3 = (n[2] ** 2 / 6 + 2 * n[2] * n[3]).sqrt(); f2 = (n[1] ** 2 / 6 + 2 * n[1] * n[2]).sqrt()
    w3 = max(w3, U(x28 ** 2 * f3)); w2 = max(w2, U(x28 * f2))
mu, eI, c = arb('0.036'), arb('3e-5'), arb('0.0943435'); V0 = Y / mu.sqrt(); V2 = Y / (mu * eI).sqrt(); V1 = (V0 * V2 + c * V0 ** 2).sqrt()
Wi = (1 + (x28 + 2) ** 2) ** 2; e2 = U(x28 * (Wi * (V1 ** 2 / 2 + 2 * V1 * V2)).sqrt())
A3 = [ps['3']['aF'][-1]]
sys.path[:0] = ['/home/claude/s1spec/step4/p2/t8se']; sys.dont_write_bytecode = True
import cconst
ctx.prec = 128
s_ = (arb('16.25') - 14 - X0) / 6; z1, z2, z3 = 140 * s_ ** 3 / 6, 420 * s_ ** 2 / 36, 840 * s_ / 216; LN = (arb(22) / 14).log(); ys = arb('14.00046125', '0.00046125'); r2 = 0.0
for p in (-2, 0, 2, 4):
    a_, b_ = cconst.ramp_weight(ys, p, LN), cconst.ramp_weight(arb(18), p, LN)
    for m in range(4):
        r2 = max(r2, U((abs(a_['Tt'][m]) ** 2 / a_['Z']) / (abs(b_['Tt'][m]) ** 2 / b_['Z'])))
        if m: r2 = max(r2, U(abs(a_['T'][m]) / abs(b_['T'][m])))
J = {int(k): arb(v) for k, v in amp['J_end'].items()}
rem = {0: arb(0), 1: z1 ** 2 * J[0], 2: z2 ** 2 * J[0] + 4 * z1 ** 2 * J[1], 3: z3 ** 2 * J[0] + 9 * z2 ** 2 * J[1] + 9 * z1 ** 2 * J[2]}
leak = max(U(8 * r2 * rem[m] / J[m]) for m in rem)
d_ = dict(one_minus_zeta=U(35 * s_ ** 4), z1=U(z1), z2=U(z2), z3=U(z3), r2=r2, leak=leak, ok=bool(r2 < 1e-3 and leak < 1e-9))
o = dict(what=__doc__.split('\n')[0], a=dict(x2_e3_max=w3, x_e2_max=w2, eta_F=1e-2, room_e3=1e-2 / w3, room_e2=1e-2 / w2), b=dict(x_e2_max=e2, room=1e-2 / e2),
         c=dict(xa=float((arb('14') + X0).lower()), xb_plus_2=U(arb(22) + X0 + 2), ok=bool(arb(14) + X0 >= arb('16.249') and arb(22) + X0 + 2 <= arb('26.2501'))),
         d=d_, excess=dict(h=amp['v43']['excess_h'], g=amp['v43']['excess_g'], infl={j: ps[j]['infl'][-1] for j in ps}, ratio_h={j: amp['v43']['excess_h'][j] / ps[j]['infl'][-1] for j in ps}),
         ok=bool(w3 <= 1e-2 and w2 <= 1e-2 and e2 <= 1e-2 and d_['ok']), args=dict(argv=sys.argv[1:], inputs={p: sha(p) for p in (AMP, N3, CB)}, code=sha(V43 + '/h1check43.py')))
assert o['ok'] and o['c']['ok'] and d_['ok'], d_; json.dump(o, open(V43 + '/out/h1check43.json', 'w'), indent=1); print(json.dumps({k: o[k] for k in 'abcd'}), o['excess'])
