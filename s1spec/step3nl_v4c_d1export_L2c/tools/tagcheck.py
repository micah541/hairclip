#!/usr/bin/env python3
"""check every cert_tag of out/d1_export_L2c.json with numerics_table.py's own readers (read_raw, exact Fraction): raw agrees, lit >= raw."""
import sys, json, re
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/claude/s1spec/writeup/lean_plan/tools')
import numerics_table as NT
from fractions import Fraction
P = '/home/claude/s1spec/step3nl_v4c_d1export_L2c/out/d1_export_L2c.json'
F = json.load(open(P))['fields']; bad = 0
for n, e in sorted(F.items()):
    t = dict(re.findall(r'(\w+)=(\S+)', e['cert_tag'][len('@cert '):]))
    path, _ = NT.locate(t['file'], None)
    raw = NT.read_raw(path, t['key'])[0]
    ok = path == P and raw == Fraction(float(t['raw'])) and Fraction(t['lit']) >= raw and t['dir'] == 'up' and t['kind'] == 'c'
    bad += not ok
    if not ok: print('BAD', n, t, raw)
print('tags checked: %d, bad: %d' % (len(F), bad)); sys.exit(1 if bad else 0)
