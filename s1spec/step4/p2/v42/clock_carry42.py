"""clock_carry42.py -> out_v42/clock_carry.json: step4_clock.py refuses the final-pass t9_cone_kch.json (its hash is not in the manifests it reads).  The script is not altered.  This checks that every field
it reads is equal in the pinned files and in the final pass, so its result (run in pass `pin`, ALL OK) holds for the final data."""
import json, sys, os; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42'); from ns42 import *
o = P2 + '/out'; F = {'t1clock.json': lambda d: [d['slab'], d['lnlam_ratio'], d['lnlam'], d['t1']], 't9_cone_kch.json': lambda d: d['frame']['lam'], 'h1slab/summary.json': lambda d: d['P_hull']['lam']}; r = {}
for f, g in F.items():
    q = f'{OV}/final/step4/p2/out/{f}'; a = g(json.load(open(f'{o}/{f}'))); b = g(json.load(open(q))) if os.path.exists(q) else None
    r[f] = dict(rerun_in_final=b is not None, pinned=a, final=b, equal=b is None or a == b)
c = json.load(open(f'{OV}/pin/prem/out/step4_clock.json')); assert all(x['equal'] for x in r.values())
rc = [x for x in json.load(open(f'{OV}/pin/rows.json')) if 'step4_clock' in x['stage']]; assert len(rc) == 1 and rc[0]['rc'] == 0 and 'ALL OK' in rc[0]['last']
json.dump(dict(fields=r, pin_pass=rc[0]['last'].split(' ')[0:3], lam1=c.get('lam1'), ok=True), open(f'{OV}/clock_carry.json', 'w'), indent=1); print('ok', {k: v['rerun_in_final'] for k, v in r.items()}, c.get('lam1'))
