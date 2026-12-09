#!/usr/bin/env python3
"""Cross-check: the proposed flux2Consts_hairR literals (flux_gate.json, K0 variant 'wide') dominate the Lean-shaped replay of every K0 variant
(wide, cert6, hairK), node by node, exactly.  Output GATES/out/flux_cross.json."""
import os, sys, json
from fractions import Fraction as Fr
from decimal import Decimal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcommon as G
P = json.load(open(os.path.join(G.OUT, 'flux_gate.json')))
assert P['K0_variant'] == 'wide' and P['verdict'] == 'PASS'
lit = {k: Fr(Decimal(v)) for k, v in P['proposal_flux2Consts_hairR'].items()}
res = {}; allok = True
for var, fn in (('wide', 'flux_gate.json'), ('cert6', 'flux_gate_cert6.json'), ('hairK', 'flux_gate_hairK.json')):
    R = json.load(open(os.path.join(G.OUT, fn))); assert R['K0_variant'] == var
    rep = {k: Fr(Decimal(v)) for k, v in R['replay'].items()}
    rows = {}
    for k in ('N0bar', 'N1bar', 'N2bar', 'n3c', 'n3s', 'sig2c', 'sig2s', 'K0bar', 'Dpt', 'Xpt'):
        if k in rep:
            rows[k] = dict(room=float(lit[k] / rep[k] - 1), ok=bool(lit[k] >= rep[k]))
    for k in ('n4c', 'n4s'):
        v = max(rep[k], rep[k + '_fp']); rows[k] = dict(room=float(lit[k] / v - 1), ok=bool(lit[k] >= v))
    res[var] = rows; allok &= all(r['ok'] for r in rows.values())
    print(var, {k: '%.3e' % r['room'] for k, r in rows.items()}, all(r['ok'] for r in rows.values()))
assert allok
h = G.dump('flux_cross.json', dict(stage='GATES flux cross-check', ok=allok, rooms=res,
           args=G.args_block([os.path.abspath(__file__)] + [os.path.join(G.OUT, f) for f in ('flux_gate.json', 'flux_gate_cert6.json', 'flux_gate_hairK.json')])))
print('flux_cross.json sha', h)
