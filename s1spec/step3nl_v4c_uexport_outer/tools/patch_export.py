#!/usr/bin/env python3
"""patch_export (informational): copy of u_export.json with the outer_0..2 fields replaced by this stage's Delta_j (exact DAG value at xLit,
7-digit outward literal), to rerun replay_v2 at the tighter outer literals.  The certified addendum itself keeps the NumUHair literals.
  python3 -B patch_export.py --exp U_EXPORT.json --outer ../out/u_outer.json --out ../out/u_export_outerpatched.json"""
import json, argparse, hashlib
from flint import fmpq, arb
ap = argparse.ArgumentParser(); ap.add_argument('--exp', required=True); ap.add_argument('--outer', required=True); ap.add_argument('--out', required=True); A_ = ap.parse_args()
E = json.load(open(A_.exp)); O = json.load(open(A_.outer))
def fq(s):
    a, b = (s.split('/') + ['1'])[:2]; return fmpq(int(a), int(b))
for j in range(3):
    f = E['fields']['outer_%d' % j]; v = fq(O['delta']['exact_at_xlit'][j]); lit = O['delta']['tight_literal_7'][j]
    f['arb_ball'] = (arb(v.p) / arb(v.q)).str(30, radius=True); f['raw'] = lit; f['lit'] = lit
    f['method'] = 'u_export_outer addendum: exact closed arithmetic (PE DAG) at the field literals, g = gU; raw = literal (exact rational upper bound)'
E['notes']['outer_patch'] = dict(source=A_.outer, sha256=hashlib.sha256(open(A_.outer, 'rb').read()).hexdigest())
json.dump(E, open(A_.out, 'w'), indent=1, sort_keys=True, default=str)
print('patched', [E['fields']['outer_%d' % j]['lit'] for j in range(3)])
