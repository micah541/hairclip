"""compare42.py TAG REF OUT : leaf-wise comparison of every JSON written by run TAG (copy out_v42/TAG) with REF = pinned (the real tree) | v43 (v43/down/final, v43/out; else the real tree) | another tag (scratch, double run).
args, hashes, timing ignored.  Lists every numeric change (count, max relative), every nonnumeric change, every boolean flip.  -> out_v42/OUT.json"""
import sys, os, json; sys.path.insert(0, "/home/claude/s1spec/step4/p2/v42")
from ns42 import SC, OV, P2, V, DIRS
A, REF, OUT = sys.argv[1:4]
def flat(o, k=''):
    if isinstance(o, dict):
        for a, b in o.items():
            if a in ('args', 'inputs', 'v43', 'manifest', 'amp_args', 'provenance', 'timing', 'pins') or any(w in a.lower() for w in ('sha', 'cpu', 'time_s', 'seconds', 'elapsed', 'rss', 'runtime')): continue
            yield from flat(b, f'{k}.{a}')
    elif isinstance(o, list):
        for i, b in enumerate(o): yield from flat(b, f'{k}[{i}]')
    else: yield k, o
def ref(t, rel):
    c = []
    if REF == 'v43': c = [f'{P2}/v43/down/final/res/{t}/{rel}']
    elif REF != 'pinned': return f'{SC}/ov42_{REF}/res/{t}/{rel}'
    return next((p for p in c if os.path.exists(p)), f'{DIRS[t]}/{rel}')
out = {}; tot = dict(files=0, identical=0, numeric_only=0, other=0, flips=0, missing=0)
for t in DIRS:
    root = f'{OV}/{A}/{t}'
    for r, _, fs in os.walk(root):
        for f in sorted(fs):
            p = os.path.join(r, f); rel = os.path.relpath(p, root)
            if not f.endswith('.json') or 'FINAL_manifest' in f or f in ('store_loaders.json', 'tip_knots.json', 'switch_flat.json'): continue
            q = ref(t, rel); tot['files'] += 1
            if not os.path.exists(q): out[f'{t}/{rel}'] = 'no reference'; tot['missing'] += 1; continue
            a, b = dict(flat(json.load(open(p)))), dict(flat(json.load(open(q)))); ch, fl = [], []
            for k in sorted(set(a) | set(b)):
                x, y = a.get(k), b.get(k)
                if x == y: continue
                if isinstance(x, bool) or isinstance(y, bool) or not all(isinstance(v, (int, float)) for v in (x, y)): fl.append((k, str(x)[:120], str(y)[:120])); continue
                ch.append((abs(x - y) / max(abs(x), abs(y)), k, x, y))
            ch.sort(reverse=True); bf = [z for z in fl if {z[1], z[2]} & {'True', 'False'}]
            tot['flips'] += len(bf); tot['identical' if not ch and not fl else 'other' if fl else 'numeric_only'] += 1
            out[f'{t}/{rel}'] = dict(n=len(a), changed=len(ch), max_rel=ch[0][0] if ch else 0, top=ch[:6], n_nonnumeric=len(fl), nonnumeric=sorted(fl)[:15], bool_flips=bf)
json.dump(dict(total=tot, files=out), open(f'{OV}/{OUT}.json', 'w'), indent=1); print(tot)
for k, v in sorted(out.items()): 
    if isinstance(v, str): print(k, v)
    elif v['changed'] or v['n_nonnumeric']: print(k, v['n'], v['changed'], '%.1e' % v['max_rel'], v['top'][:1], 'FLIPS %s' % v['bool_flips'] if v['bool_flips'] else '', v['nonnumeric'][:2])
