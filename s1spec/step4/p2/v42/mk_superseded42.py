"""mk_superseded42.py -> out_v42/superseded.json: which pinned outputs are replaced as CURRENT values by the v42 passes (old files stay byte-identical and pinned)."""
import json, sys; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42'); from ns42 import *
g = lambda t: json.load(open(f'{OV}/{t}/rows.json')); cp, cf = (json.load(open(f'{OV}/{x}.json')) for x in ('cmp_pin', 'cmp_final_pinned')); r = {'v41': {}, 'v32': {}}
for t in ('pin', 'final'):
    for x in g(t):
        if x['stage'][:4] in ('v41#', 'v32#'):
            m, i = x['stage'].split(' ')[0].split('#'); e = r[m].setdefault(i, dict(stage=x['stage'].split(' ', 1)[1], loads_store_dynamic=False, rerun_in=[])); e['rerun_in'].append(t); e['loads_store_dynamic'] |= x['loads_store'] > 0
for i, n in ((31, 'audit_h4'), (48, 'GZ_H6')): r['v41'].setdefault(str(i), dict(stage=n, loads_store_dynamic=False, rerun_in=['pin', 'final']))
for m in r:
    for e in r[m].values(): e['reason'] = ('tip knots recomputed by this machine (B-1)' if e['loads_store_dynamic'] and m == 'v41' else 'depends on the far amplification and/or on a store-loading stage') + '; current values: out_v42/final (v43 amplification, stored knots); the pinned file is kept, documented as superseded'
json.dump(dict(note='indices: v41 manifest and closed (v3.2) manifest', v41_stages=r['v41'], v32_stages=r['v32'], c1_audit='C1_AUDIT/checks/cone_ray.json loads the store: superseded by out_v42/final/step4/p2/v42/c1/cone_ray.json; se_switch.json unaffected',
     v43='v43/out unchanged value for value with the stored knots (cmp_v43); v43/down/final superseded by out_v42/final'), open(OV + '/superseded.json', 'w'), indent=1); print({m: {i: e['loads_store_dynamic'] for i, e in r[m].items()} for m in r})
