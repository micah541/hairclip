#!/usr/bin/env python3
"""alpha_shift.py [cert]: effect of alpha - alpha~ (true curve against base) on (H2'), (H2f), (H3).
The profile U = 1.3056 alpha y^q, q = 1.0246, enters f - U; D = y d/dy gives D^j U = q^j U.  The error stages compare the two curves at the SAME alpha,
so sqrt(E_j) changes by at most the norm of D^j(U(alpha) - U(alpha~)):  1.3056 q^j |d_alpha| (28 int_a^b y^(2q-2) dy)^(1/2)  (E_j = int (28/y)(D^j g)^2 dy/y).
Windows [y, 1.5 y] with y <= 253.5: the integral increases with y.   usage: nice -n 19 python3 -I -B alpha_shift.py"""
import json, os, hashlib, math, sys
from flint import arb, ctx
ctx.prec = 128
P2 = '/home/claude/s1spec/step4/p2/'; R = P2 + 'v43/down/final/res/step4/p2/out_v33/'
F = dict(clam=P2 + 'v43/out/clam_wide_1e-10.json', h2=R + 'h2u_v33.json', h2f=R + 'h2f_result.json', h3=R + 'h3_arb.json')
J = {k: json.load(open(v)) for k, v in F.items()}; D = arb('7.3e-13'); q = arb('1.0246'); x = 2 * q - 1
UP = lambda v: math.nextafter(float(v.upper()), math.inf)
def sh(a, b, j): return arb('1.3056') * q ** j * D * (28 * ((b.log() * x).exp() - (a.log() * x).exp()) / x).sqrt()
rows = []
def add(item, j, a, b, val, thr):
    s = sh(arb(a), arb(b), j); t = (arb(val).sqrt() + s) ** 2; rows.append(dict(item=item, j=j, range=[a, b], sqrtE_shift=UP(s), room_sqrtE=float((arb(thr).sqrt() - arb(val).sqrt()).lower()), E_before=val, E_total=UP(t), threshold=thr, margin=float((arb(thr) / t).lower()), ok=bool(t < arb(thr))))
for r in J['h2']['rows']: add("H2'", r['j'], '14', '60', r['bound'], r['threshold'])
for r in J['h2f']['rows']: add('H2f', r['j'], '60', '700', r['with_error'], r['threshold'])
for r in J['h3']['rows']['win']: add('H3', r['j'], '253.5', '380.25', r['with_error_arb'], r['threshold'])
print({k: v for k, v in J['clam'].items() if 'al' in k.lower() or 'half' in k.lower() or k in ('K','C')})
out = dict(label='[cert]', d_alpha=7.3e-13, rows=rows, max_shift=max(r['sqrtE_shift'] for r in rows), max_shift_over_room=max(r['sqrtE_shift'] / r['room_sqrtE'] for r in rows), ok=all(r['ok'] for r in rows),
           inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in list(F.values()) + [os.path.abspath(__file__)]}, args=dict(argv=sys.argv))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'alpha_shift.json'), 'w'), indent=1)
for r in rows: print({k: r[k] for k in ('item', 'j', 'sqrtE_shift', 'room_sqrtE', 'E_total', 'margin', 'ok')})
print(out['max_shift'], out['max_shift_over_room'], out['ok'])
