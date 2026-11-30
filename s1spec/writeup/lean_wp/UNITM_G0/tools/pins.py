"""Collect (abs path -> sha256) pins from FINAL_manifest_v39.json and the manifests it references (v38). Read only."""
import json, os
STEP4 = '/home/claude/s1spec/step4'
def _walk(o, acc):
    if isinstance(o, dict):
        if 'path' in o and 'sha256' in o and isinstance(o['path'], str) and isinstance(o['sha256'], str):
            acc.append((o['path'], o['sha256']))
        for v in o.values(): _walk(v, acc)
    elif isinstance(o, list):
        for v in o: _walk(v, acc)
def norm(p):
    if p.startswith('/'): return os.path.normpath(p)
    for base in (STEP4, '/home/claude/s1spec', '/home/claude'):
        q = os.path.normpath(os.path.join(base, p))
        if os.path.exists(q): return q
    return os.path.normpath(os.path.join(STEP4, p))
def load(manifests=('p2/out_v39/FINAL_manifest_v39.json', 'p2/out_v38/FINAL_manifest_v38.json')):
    pins = {}
    for m in manifests:
        acc = []; _walk(json.load(open(os.path.join(STEP4, m))), acc)
        for p, h in acc:
            q = norm(p); pins.setdefault(q, set()).add(h)
    return pins
if __name__ == '__main__':
    P = load(); print(len(P))
    import sys
    for k in sorted(P):
        if any(s in k for s in sys.argv[1:]): print(k, P[k])
