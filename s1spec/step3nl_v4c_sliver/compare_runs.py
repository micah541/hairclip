#!/usr/bin/env python3
"""Byte-identity check of out/run_A vs out/run_B apart from timing: every JSON is loaded, the keys 'timing' and
'child_outputs' and the args.inputs entries of the
run's own child outputs (hashes of files that contain timing; the children themselves are compared) are dropped, the run directory name is normalised, and the canonical
dumps are compared byte for byte.  Writes out/compare_runs.json."""
import json, os, sys, hashlib
H = '/home/claude/s1spec/step3nl_v4c_sliver/out'
def norm(o, run):
    if isinstance(o, dict): return {k.replace(run, 'run_X'): norm(v, run) for k, v in o.items() if k not in ('timing', 'child_outputs') and not k.startswith(f'{H}/{run}/')}
    if isinstance(o, list): return [norm(v, run) for v in o]
    if isinstance(o, str): return o.replace(run, 'run_X')
    return o
res = {}; ok = True
fa = sorted(f for f in os.listdir(f'{H}/run_A') if f.endswith('.json')); fb = sorted(f for f in os.listdir(f'{H}/run_B') if f.endswith('.json'))
assert fa == fb, (fa, fb)
for f in fa:
    a = json.dumps(norm(json.load(open(f'{H}/run_A/{f}')), 'run_A'), sort_keys=True).encode()
    b = json.dumps(norm(json.load(open(f'{H}/run_B/{f}')), 'run_B'), sort_keys=True).encode()
    same = a == b; ok &= same
    res[f] = dict(identical_apart_from_timing=same, sha256_normalised=hashlib.sha256(a).hexdigest())
    print(f, 'IDENTICAL' if same else 'DIFFER', hashlib.sha256(a).hexdigest())
json.dump(dict(files=res, all_identical=ok), open(f'{H}/compare_runs.json', 'w'), indent=1, sort_keys=True)
print('ALL IDENTICAL' if ok else 'MISMATCH'); sys.exit(0 if ok else 1)
