"""cmp_t6c.py TAG: outputs of t6c_rerun against the pinned p2/t6c/out + jets, exact float comparison"""
import sys, json, os, glob, numpy as np
P = '/home/claude/s1spec/step4/p2/t6c'; U = f'/tmp/claude-1000/s/232534144914/scratchpad/ov42_{sys.argv[1]}/step4/up/p2/t6c/out_v42'; rows = []
def fl(o, k=''):
    if isinstance(o, dict):
        for a, b in o.items():
            if a not in ('args', 'cpu', 'cpu_total', 'cpu_s', 'time', 'wall', 'seconds'): yield from fl(b, k + '.' + a)
    elif isinstance(o, list):
        for i, b in enumerate(o): yield from fl(b, k + f'[{i}]')
    else: yield k, o
for f in sorted(glob.glob(U + '/slab_*.json')):
    i = int(f[-8:-5]); a, b = dict(fl(json.load(open(f)))), dict(fl(json.load(open(f'{P}/out/slab_{i:03d}.json')))); d = [k for k in set(a) | set(b) if a.get(k) != b.get(k)]
    r = [abs(a[k] - b[k]) / max(abs(a[k]), abs(b[k])) if isinstance(a.get(k), (int, float)) and isinstance(b.get(k), (int, float)) else 9 for k in d]
    x, y = np.load(f'{U}/jets/jets_{i:03d}.npz'), np.load(f'{P}/jets/jets_{i:03d}.npz'); jd = [k for k in y.files if k not in x.files or not np.array_equal(x[k], y[k], equal_nan=y[k].dtype.kind == 'f')]
    rows.append(dict(slab=i, n=len(b), diff=len(d), max_rel=max(r, default=0), keys=d[:6], jets=len(y.files), jets_diff=jd))
json.dump(rows, open(f'/home/claude/s1spec/step4/p2/v42/out_cmp_t6c_{sys.argv[1]}.json', 'w'), indent=1)
print(len(rows), 'slabs; json identical', sum(r['diff'] == 0 for r in rows), '; jets identical', sum(not r['jets_diff'] for r in rows)); [print(r) for r in rows if r['diff'] or r['jets_diff']][:5]
