"""compare every JSON output of a run (overlay upper dir) with a reference: pinned tree or another run. Timing and args blocks are ignored.
usage: python3 -I compare_runs.py <run> <pinned|run2> OUT.json"""
import sys, json, os, hashlib
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; S1 = '/home/claude/s1spec'
run, ref, out = sys.argv[1:4]
SKIP = {'args', 'secs', 'runtime_s', 'runtime', 'time', 'wall', 'time_s', 'sha', 'inputs', 'script_sha256'}
def leaves(o, p=''):
    if isinstance(o, dict):
        for k, v in o.items():
            if k in SKIP: continue
            yield from leaves(v, p + '/' + str(k))
    elif isinstance(o, list):
        for i, v in enumerate(o): yield from leaves(v, p + '/' + str(i))
    else: yield p, o
res = {}
base = f'{ROOT}/ov/{run}'
for tree in ('step3nl', 'step3nl_v4c'):
    up = f'{base}/{tree}/upper'
    for d, _, fs in os.walk(up):
        for f in sorted(fs):
            if not f.endswith('.json'): continue
            p = os.path.join(d, f); rel = os.path.relpath(p, up)
            q = f'{S1}/{tree}/{rel}' if ref == 'pinned' else f'{ROOT}/ov/{ref}/{tree}/upper/{rel}'
            if not os.path.exists(q): res[f'{tree}/{rel}'] = 'NO REFERENCE'; continue
            a, b = dict(leaves(json.load(open(p)))), dict(leaves(json.load(open(q))))
            dif = [(k, a.get(k), b.get(k)) for k in sorted(set(a) | set(b)) if a.get(k, None) != b.get(k, None)]
            mx = 0.0
            for k, x, y in dif:
                if isinstance(x, (int, float)) and isinstance(y, (int, float)): mx = max(mx, abs(x - y) / max(abs(y), 1e-300))
                else: mx = float('inf') if not (isinstance(x, str) and isinstance(y, str)) else mx
            res[f'{tree}/{rel}'] = dict(nleaves=len(a), ndiff=len(dif), max_rel=mx, first=dif[:12])
json.dump(res, open(out, 'w'), indent=1)
for k, v in res.items(): print(f'{k:62s}', v if isinstance(v, str) else (v['nleaves'], 'diff', v['ndiff'], 'maxrel', f"{v['max_rel']:.2e}", [t[0] for t in v['first'][:4]]))
