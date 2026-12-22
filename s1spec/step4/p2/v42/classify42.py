"""classify42.py: which pinned stages construct rep.Mesh (i.e. load a base with tip knots recomputed by the running machine).  Static import closure of every
.py named in cmd / inputs / code_copies of every stage of the manifests closed (v32), v33, v38-v41 (module names resolved in the step-4 directories), plus the declared store
inputs.  The dynamic check is the use log of ns42.py (field loads_store of rows.json).  -> out_v42/store_loaders.json"""
import json, os, re, glob, sys
S4 = '/home/claude/s1spec/step4'; P = S4 + '/p2'; real = lambda p: p if os.path.isabs(p) else os.path.normpath(f'{S4}/{p}')
D = [S4 + '/t1', S4 + '/t6', S4 + '/t7', S4 + '/t8', P, P + '/t6c', P + '/t9h', P + '/t8se', P + '/v33', P + '/v38', P + '/v43']
memo = {}
def deps(f, seen):
    f = os.path.realpath(f)
    if f in seen or not os.path.isfile(f): return seen
    seen.add(f); t = open(f, errors='replace').read(); here = os.path.dirname(f)
    for m in re.findall(r'^\s*(?:from\s+([\w.]+)\s+import|import\s+(.+))', t, re.M) + [('', x) for x in re.findall(r';\s*import\s+([\w, ]+)', t)] + [(x, '') for x in re.findall(r';\s*from\s+(\w+)\s+import', t)]:
        for n in ([m[0]] if m[0] else [q.strip().split(' as ')[0].split(';')[0].strip() for q in m[1].split('#')[0].split(',')]):
            for d in [here] + D:
                if os.path.isfile(f'{d}/{n}.py'): deps(f'{d}/{n}.py', seen); break
    for n in re.findall(r"""['"/}]([\w/]+\.py)['"]""", t):                      # scripts started as subprocesses / hashed
        for d in [here]:
            if os.path.isfile(f'{d}/{n}') and ('subprocess' in t): deps(f'{d}/{n}', seen); break
    return seen
out = {}
for v, f in (('v32', 'out/FINAL_manifest.json'), ('v33', 'out_v33/FINAL_manifest_v33.json'), ('v38', 'out_v38/FINAL_manifest_v38.json'), ('v41', 'out_v41/FINAL_manifest_v41.json')):
    for i, s in enumerate(json.load(open(f'{P}/{f}'))['stages']):
        cwd = real(s['cwd']); src = [x if os.path.isabs(x) else os.path.normpath(f'{cwd}/{x}') for x in s['cmd'] if x.endswith('.py')]
        for c in s.get('stage_commands') or []:
            a = c.get('cmd') or c.get('argv') or [] if isinstance(c, dict) else c
            src += [x for x in a if isinstance(x, str) and x.endswith('.py') and os.path.isabs(x)]
        src += [real(x['path']) for x in s['inputs'] if x['path'].endswith('.py') and 'final_tail' not in x['path']]
        cl = set(); [deps(x, cl) for x in src if 'repro_v' not in x and 'final_tail' not in x]
        hit = os.path.realpath(S4 + '/t1/rep.py') in cl; decl = any('polished_v2' in x['path'] for x in s['inputs']); via = sorted(os.path.relpath(x, S4) for x in cl if os.path.basename(x) in ('basegeo.py', 'base7.py', 'base.py', 'slabc.py', 'polstore.py', 'reader.py'))
        if hit or decl: out[f'{v}#{i}'] = dict(stage=s['stage'], cmd=s['cmd'], imports_rep=hit, declared=decl, via=via, carried=[k for k in s if 'carried' in k])
json.dump(out, open(P + '/out_v42/store_loaders.json', 'w'), indent=1)
for k, d in out.items(): print(k, d['stage'][:70], '| imports', d['imports_rep'], '| declared', d['declared'], d['via'])
