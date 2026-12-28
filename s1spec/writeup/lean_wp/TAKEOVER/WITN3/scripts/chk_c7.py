"""exact rational check of the clauses c0, t0, c4, t4, lam0, l1 of P2W3.StartCert from the printed cells of c7b.py.   usage: chk_c7.py IN OUT"""
import sys, json
from fractions import Fraction as F
r = json.load(open(sys.argv[1])); Q = [{k: F(v) for k, v in c.items()} for c in r['data']]
x = F(0)
for c in Q: x += c['dx']; c['x1'] = x
s = dict(c0=(sum(c['V0'] * (c['S0'] + F('1e-16') * c['x1']) ** 2 * c['dx'] for c in Q), F('7e-16') ** 2), t0=(sum(c['V0'] * c['dx'] for c in Q), F('1.75') ** 2),
         c4=(sum(c['V4'] * (c['S4'] + F('1e-13')) ** 2 * c['dx'] for c in Q), F('5e-9') ** 2), t4=(sum(c['V4'] * c['dx'] for c in Q), F(48000) ** 2),
         lam=(F(r['lam']), F('0.05246')), l1=(F(r['ell']), F(461)), rel_l=(F(r['rel_l']), F('5e-5')))
o = {k: dict(ok=a <= b, room=float(b / a)) for k, (a, b) in s.items()}
o['chain'] = r['chain']; o['ok'] = all(v['ok'] for v in o.values() if isinstance(v, dict)) and r['chain']
json.dump(o, open(sys.argv[2], 'w'), indent=0); print(json.dumps(o))
