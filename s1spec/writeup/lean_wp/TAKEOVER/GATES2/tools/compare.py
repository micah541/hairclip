"""GATES2 compare: (1) run1/run2 outputs equal the pinned n1_chart_fin13v4c.json byte for byte once args.argv (the --out path) is reset to [];
(2) exact rational comparison of the Lean literals chiR3, XR3, b32R (repo SA/Consts.lean) against the certified values (stored doubles =
one ulp above float(arb upper), i.e. >= the arb upper enclosure) in both the pinned file and the reruns."""
import json, hashlib, re, sys
from fractions import Fraction as Fr
from decimal import Decimal
B = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES2/out/'
PIN = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json'
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/SA/Consts.lean'
sha = lambda b: hashlib.sha256(b).hexdigest()
pin_b = open(PIN, 'rb').read(); assert sha(pin_b) == '459fa058df41fd3190c75fc91116fe46a8272a8a45ad25b1aac5938cb73f193c'
res = dict(pinned=PIN, pinned_sha256=sha(pin_b), lean_file=LEAN, lean_sha256=sha(open(LEAN, 'rb').read()), runs={})
for r in ('run1', 'run2'):
    d = json.load(open(B + r + '/n1_chart.json')); d['args']['argv'] = []
    nb = json.dumps(d, indent=1).encode()
    res['runs'][r] = dict(raw_sha256=sha(open(B + r + '/n1_chart.json', 'rb').read()), normalized_sha256=sha(nb), normalized_equals_pinned=(nb == pin_b))
L = {}
for line in open(LEAN, encoding='utf-8'):
    m = re.match(r'\s*def\s+(\w+)\s*:\s*ℝ\s*:=\s*([0-9.eE+\-]+)\s*$', line)
    if m: L[m.group(1)] = m.group(2)
P = json.loads(pin_b); R1 = json.load(open(B + 'run1/n1_chart.json'))
KEY = dict(chiR3=('sup_add', 3), XR3=('X_W', 3), b32R=('beta32', None))
res['literals'] = {}
for nm, (k, i) in KEY.items():
    g = lambda D: D['ramp'][k][i] if i is not None else D['ramp'][k]
    cp, cr = g(P), g(R1); lit = Fr(Decimal(L[nm]))
    assert cp == cr
    res['literals'][nm] = dict(lean_literal=L[nm], certified_upper=repr(cp), certified_exact=str(Fr(cp)), rerun_equals_pinned=(cp == cr),
                               holds=(lit >= Fr(cp)), room_rel=float(lit / Fr(cp) - 1), room_abs=float(lit - Fr(cp)))
ok = all(v['normalized_equals_pinned'] for v in res['runs'].values()) and all(v['holds'] for v in res['literals'].values())
res['verdict'] = 'PASS' if ok else 'FAIL'
json.dump(res, sys.stdout, indent=1); print()
