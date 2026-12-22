"""every @cert tag of the Lean tree (all of lean/CWFlow) whose certificate file was recomputed in run <run>, checked against the recomputed value
(exact rational comparison, tag direction).  Reader = the repo's numerics_table.py (imported read-only); files are looked up in the overlay
output ov/<run>/<tree>/upper first (step3nl_v4/... tags are mapped to the byte-identical step3nl_v4c copy).
usage: python3 -I tagcheck.py <run> OUT.json"""
import sys, os, json, glob, importlib.util
from fractions import Fraction as Fr
from collections import Counter
sys.dont_write_bytecode = True
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow'
run, out = sys.argv[1:3]
sp = importlib.util.spec_from_file_location('nt', '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_plan/tools/numerics_table.py')
NT = importlib.util.module_from_spec(sp); sp.loader.exec_module(NT); NT.ROOT = '/home/claude'
HIT = {}
def locate(f, hint=None):
    n = f.replace('\\', '/').replace('/home/claude/', '')
    if n.startswith('s1spec/'): n = n[7:]
    t = n.split('/')[0]; rel = '/'.join(n.split('/')[1:])
    if t == 'step3nl_v4': t = 'step3nl_v4c'
    q = f'{ROOT}/ov/{run}/{t}/upper/{rel}'
    if os.path.isfile(q): HIT[f] = q; return q, None
    return None, None
NT.locate = locate; NT.pinned = lambda p: (None, None)
_cc = NT.check_clause
def cc(c, *a, **k):
    c = dict(c); c.pop('raw', None); return _cc(c, *a, **k)
NT.check_clause = cc
files = [f for f in glob.glob(LEAN + '/**/*.lean', recursive=True)]
rows = NT.run(files, LEAN); res = []
for r in rows:
    if r['path'] is None: continue
    lit = r['lit']; raw = r['raw']; q = dict(lean=f"{r['lean']}:{r['line']}", field=r['field'], file=r['file'], key=r['key'], dir=r['dir'], status=r['status'], msg=r['msg'][:200])
    if lit and raw:
        q['lit'] = [getattr(x, 'text', str(x)) for x in lit]
        ex = []
        for L, R in zip(lit, raw):
            lo, hi = NT.ends(R); E = hi if r['dir'] == 'up' else lo; ex.append(float(E))
        q['c4'] = ex; q['viol_rel'] = [float((Fr(e) - L) / abs(L)) * (1 if r['dir'] == 'up' else -1) if L else None for e, L in zip(ex, lit)]
    res.append(q)
json.dump(res, open(out, 'w'), indent=1)
print(run, 'tags on recomputed files', len(res), Counter(r['status'] for r in res))
for f, n in sorted(Counter((r['file'], r['status']) for r in res).items()): print('  ', f, n)
