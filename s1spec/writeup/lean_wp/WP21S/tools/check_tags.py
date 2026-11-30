#!/usr/bin/env python3
"""WP-21-S tag check (stand-in for WP-13b numerics_table.py on the EIS files).
For every `@cert` tag in EIS/ConstS.lean, ConstT.lean (one per EIC field, attached to that field) and NumW.lean, NumT.lean
(one per constant a field bounds): (1) parse file= key= raw= lit= dir= kind=; (2) re-read the raw value from `file` at
`key` (JSON path; the special keys are recomputed as c5_constants.py does: min/max over Garding regions; QUF via
constants_v4.json; ); (3) exact-rational safe-side check of lit vs raw (up: >=, down: <=, exact: =);
(4) lit equals the eiC literal (Const.lean) of the entry named by the tag; (5) file pinned by sha256 in constants_v4.json
args.inputs (runs/P rate table: pinned directly in the manifest), constants_v4.json pinned in FINAL_manifest_v38.json; (6) every EIC field has exactly
one Const tag, and every Num tag agrees with the Const tag of the same entry.  Read-only.  usage: python3 check_tags.py"""
import re, json, hashlib, shlex
from fractions import Fraction
EIS = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/'
CJ = '/home/claude/s1spec/step3nl_v4c/v4cert/out/constants_v4.json'
MAN = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
cj = json.load(open(CJ)); inputs = cj['args']['inputs']; consts = cj['constants']; man = open(MAN).read()
lits = {m.group(1): m.group(2) for m in re.finditer(r'^\s+(\w+) := ([0-9.eE+-]+)\s+--', open(EIS + 'Const.lean').read(), re.M)}
ok = True
def parse(t):
    t = t.strip()
    if t.endswith('-/'): t = t[:-2].strip()
    d = dict(kv.split('=', 1) for kv in shlex.split(t)); d['key'] = d['key'].replace('/%2D', '/-').replace('%2D/', '-/'); return d
def rawsrc(d):
    src, key = d['file'], d['key']
    if key.startswith('sup/*/-mu'):
        g = json.load(open(src))['sup']; k_ = key.split()[0].split('/')[-1]; return Fraction(min(-v[k_] for v in g.values()))
    if key.startswith('sup/*/|e'):
        g = json.load(open(src))['sup']; k_ = key.split('/')[-1]; return Fraction(max(v[k_] for v in g.values()))
    if key.startswith('1/(1 - '):
        e = [e for e in consts.values() if e['source'] == src and e['key'] == key][0]; return Fraction(e['raw'])
    o = json.load(open(src))
    for p in key.split('/'): o = o[int(p)] if isinstance(o, list) else o[p]
    return Fraction(o)
def check(d, where):
    global ok
    rs = rawsrc(d); rt = Fraction(d['raw']) if d['dir'] == 'exact' else Fraction(float(d['raw']))
    if rs != rt: print('RAW MISMATCH', where, d); ok = False
    L = Fraction(d['lit']); dr = d['dir']
    if not ((dr == 'up' and L >= rt) or (dr == 'down' and L <= rt) or (dr == 'exact' and L == rt)): print('UNSAFE', where, d); ok = False
    if d['file'].startswith('/home/claude/s1spec/step3nl_v4c/runs/P/'):
        if sha(d['file']) not in man: print('NOT PINNED in manifest_v38', d['file']); ok = False
    elif inputs.get(d['file']) != sha(d['file']): print('NOT PINNED', d['file']); ok = False
notes = set(); consttag = {}
for f in ('ConstS.lean', 'ConstT.lean'):
    for t, name in re.findall(r'^\s+(@cert file=/[^\n]*)\n\s+(\w+) : ℝ', open(EIS + f).read(), re.M):
        d = parse(t[6:]); check(d, f + ':' + name)
        if d['lit'] != lits.get(name): print('LIT != eiC', name, d['lit'], lits.get(name)); ok = False
        if name in consttag: print('DUPLICATE', name); ok = False
        consttag[name] = d
missing = sorted(set(lits) - set(consttag)); extra = sorted(set(consttag) - set(lits))
if missing or extra: print('untagged', missing, 'unknown', extra); ok = False
bykey = {(d['file'], d['key']): n for n, d in consttag.items()}
nnum = 0; used = set()
for f in ('NumW.lean', 'NumT.lean'):
    for t in re.findall(r'^\s+@cert (file=/[^\n]*)$', open(EIS + f).read(), re.M):
        d = parse(t); nnum += 1; check(d, f)
        n = bykey.get((d['file'], d['key']))
        if n is None or consttag[n] != d: print('NUM TAG DISAGREES WITH CONST TAG', f, d); ok = False
        else: used.add(n)
if sha(CJ) not in man: print('constants_v4.json not pinned in manifest_v38'); ok = False
print(f'{len(consttag)} EIC tags (ConstS/T), {nnum} Num tags (NumW/T); EIC entries with a Num field: {len(used)}; without: {sorted(set(lits) - used)}')
for x in sorted(notes): print('note:', x)
print('TAG CHECK:', 'PASS' if ok else 'FAIL')
