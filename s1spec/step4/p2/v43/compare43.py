"""compare43.py TAG_A TAG_B|real : numeric comparison of the JSON outputs of two down43 runs (scratch ov_TAG/res); args, hashes, timing ignored.  -> out/compare_A_B.json"""
import sys, os, json, math
SC = '/tmp/claude-1000/s/232534144914/scratchpad'; A, B = sys.argv[1:3]; R = {'step4': '/home/claude/s1spec/step4', 'lw': '/home/claude/s1spec/writeup/lean_wp'}
def flat(o, k=''):
    if isinstance(o, dict):
        for a, b in o.items():
            if a in ('args', 'inputs', 'v43', 'manifest', 'amp_args', 'provenance') or any(w in a.lower() for w in ('sha', 'cpu', 'time_s', 'seconds', 'elapsed', 'rss')): continue
            yield from flat(b, f'{k}.{a}')
    elif isinstance(o, list):
        for i, b in enumerate(o): yield from flat(b, f'{k}[{i}]')
    else: yield k, o
out = {}
for t in R:
    root = f'{SC}/ov_{A}/res/{t}'
    for r, _, fs in os.walk(root):
        for f in sorted(fs):
            if not f.endswith('.json'): continue
            p = os.path.join(r, f); rel = os.path.relpath(p, root); q = f'{R[t]}/{rel}' if B == 'real' else f'{SC}/ov_{B}/res/{t}/{rel}'
            if not os.path.exists(q): out[rel] = 'missing in B'; continue
            a, b = dict(flat(json.load(open(p)))), dict(flat(json.load(open(q)))); ch = []; fl = []
            for k in set(a) | set(b):
                x, y = a.get(k), b.get(k)
                if x == y: continue
                if isinstance(x, bool) or isinstance(y, bool) or not all(isinstance(v, (int, float)) for v in (x, y)): fl.append((k, str(x)[:80], str(y)[:80])); continue
                ch.append((abs(x - y) / max(abs(x), abs(y)), k, x, y))
            ch.sort(reverse=True); out[rel] = dict(n=len(a), changed=len(ch), max_rel=ch[0][0] if ch else 0, top=ch[:4], nonnumeric=sorted(fl)[:12], bool_flips=[z for z in fl if z[1] in ('True', 'False')])
json.dump(out, open(f'/home/claude/s1spec/step4/p2/v43/out/compare_{A}_{B}.json', 'w'), indent=1)
for k, v in sorted(out.items()): print(k, v if isinstance(v, str) else (v['n'], v['changed'], '%.2e' % v['max_rel'], v['top'][:1], 'FLIPS' if v['bool_flips'] else '', v['nonnumeric'][:2]))
