"""re-hashes every (path, sha256) pair found anywhere in FINAL_manifest_v41.json (and v40,v39,v38) against the REAL tree (no overlay)."""
import json, hashlib, os, re, sys
B = '/home/claude/s1spec/step4/'; H = re.compile(r'^[0-9a-f]{64}$'); pins = {}
def res(p, stage=None):
    for c in (p, B + p, '/home/claude/s1spec/' + p, '/home/claude/' + p):
        if os.path.isabs(c) and os.path.isfile(c): return os.path.realpath(c)
    return None
unres = set()
def add(p, h, src):
    q = res(p)
    if q: pins.setdefault(q, {}).setdefault(h, set()).add(src)
    else: unres.add(p)
def walk(o, src):
    if isinstance(o, dict):
        if isinstance(o.get('path'), str) and isinstance(o.get('sha256'), str): add(o['path'], o['sha256'], src)
        for k, v in o.items():
            if isinstance(v, str) and H.match(v) and '/' in k: add(k, v, src)
            else: walk(v, src)
    elif isinstance(o, list): [walk(v, src) for v in o]
for v in ('41', '40', '39', '38'): walk(json.load(open(f'{B}p2/out_v{v}/FINAL_manifest_v{v}.json')), v)
bad = []
for p, hs in sorted(pins.items()):
    h = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    if h not in hs: bad.append((p, {k[:8]: sorted(s) for k, s in hs.items()}, h[:8], os.path.getmtime(p)))
import time
out = dict(files=len(pins), unresolved=sorted(unres), mismatch=[(a, b, c, time.strftime('%F %T', time.localtime(d))) for a, b, c, d in bad])
json.dump(out, open(sys.argv[1], 'w'), indent=1); print('files', len(pins), 'unresolved', len(unres), 'mismatch', len(bad)); [print(x) for x in out['mismatch']]; print(sorted(unres)[:10])
