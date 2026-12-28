"""Compares out/c6{tip,ray,cyl}.json (S1FINE data) with P2CERT/out: printed certified values and flags."""
import json, os
H = os.path.dirname(os.path.abspath(__file__)); r = {}
def walk(a, b, p, o):
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)): walk(a.get(k), b.get(k), p + '/' + k, o)
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, (x, y) in enumerate(zip(a, b)): walk(x, y, p + '/%d' % i, o)
    elif a != b: o.append((p, a, b))
for n in ('tip', 'ray', 'cyl'):
    a, b = [json.load(open(d + '/c6%s.json' % n)) for d in (H + '/../../P2CERT/out', H + '/../out')]; o = []; walk(a, b, '', o)
    def rel(x, y):
        try: x, y = float(x), float(y); return abs(x - y) / max(abs(x), abs(y))
        except Exception: return None
    R = [(rel(x, y), p) for p, x, y in o]; r[n] = dict(differences=len(o), non_numeric=[p for (v, p) in R if v is None][:5], largest_relative=sorted([q for q in R if q[0] is not None], reverse=True)[:6])
print(json.dumps(r, indent=1))
