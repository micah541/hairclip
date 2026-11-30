"""R_WP20S2 recheck 1: exact-rational recheck of every @cert literal of E02S/Const.lean (snapshot) against its certificate,
plus the closed arithmetic E02Arith, and the lamt literal.  Python only (fractions); no flint needed.  [cert] = exact rational comparison
of the Lean decimal literal with the exact binary value of the certificate double (or its arb upper string)."""
import re, json, sys
from fractions import Fraction as Fr
SNAP = '/home/claude/s1spec/writeup/lean_wp/WP20S2/snap/Const.lean'
src = open(SNAP).read()
# literals of e02C
lit = {}
blk = src[src.index('def e02C'):]
for m in re.finditer(r'^\s+(\w+) := ([-+0-9.eE]+)\s', blk, re.M): lit[m.group(1)] = Fr(m.group(2))
# tags: the docstring tag precedes the field name
tags = []
for m in re.finditer(r'@cert file=(\S+) key=("[^"]*"|\S+) raw=(\S+) lit=(\S+) dir=(\w+) kind=(\w+) -/\s*\n\s*(\w+) :', src):
    tags.append(dict(file=m.group(1), key=m.group(2).strip('"'), raw=m.group(3), lit=m.group(4), dir=m.group(5), kind=m.group(6), name=m.group(7)))
print('fields with literal:', len(lit), ' tags:', len(tags))
cache = {}
def load(f):
    if f not in cache: cache[f] = json.load(open(f))
    return cache[f]
def lookup(f, key):
    d = load(f)
    # keys may contain '/' inside a component (e.g. "sup/12<x<=16.25/(2, 0, 1)"): greedy descent
    parts = key.split('/')
    i = 0
    while i < len(parts):
        for j in range(len(parts), i, -1):
            k = '/'.join(parts[i:j])
            if isinstance(d, dict) and k in d: d = d[k]; i = j; break
            if isinstance(d, list) and k.isdigit(): d = d[int(k)]; i = j; break
        else: raise KeyError((f, key, parts[i:]))
    return d
def exact(v):
    """certified value as exact rational: float -> its binary value; str -> rational or decimal; dict -> raw/raw_upper"""
    if isinstance(v, dict):
        if 'raw_upper' in v: return exact(v['raw_upper'])
        if 'raw' in v: return exact(v['raw'])
        if 'hi' in v: return exact(v['hi'])
        raise ValueError(v)
    if isinstance(v, bool): raise ValueError(v)
    if isinstance(v, (int, float)): return Fr(v)
    if isinstance(v, str):
        if '/' in v: return Fr(v)
        return Fr(v)
    if isinstance(v, list): return max(exact(x) for x in v)
    raise ValueError(v)
ok = bad = unread = 0; worst = None
for t in tags:
    L = lit.get(t['name'])
    if L is None: print('NO LITERAL', t['name']); bad += 1; continue
    if Fr(t['lit']) != L: print('TAG lit != e02C literal', t['name'], t['lit'], L); bad += 1; continue
    if t['key'].startswith('re:'):
        txt = open(t['file']).read(); mm = re.search(t['key'][3:], txt)
        c = Fr(mm.group(1))
    else:
        try:
            if '/*/' in t['key']:
                a_, b_ = t['key'].split('/*/'); dd = lookup(t['file'], a_); c = max(exact(dd[r][b_]) for r in dd)
            else: c = exact(lookup(t['file'], t['key']))
        except Exception as e: print('UNREADABLE', t['name'], t['key'], repr(e)[:80]); unread += 1; continue
    d = t['dir']
    good = (L >= c) if d == 'up' else (L <= c) if d == 'down' else (L == c)
    if good:
        ok += 1
        if d != 'exact' and c != 0:
            rel = abs(float((L - c) / c))
            if t['kind'] == 'c' and (worst is None or rel > worst[0]): worst = (rel, t['name'])
    else:
        bad += 1; print('FAIL', t['name'], d, 'lit', float(L), 'cert', float(c), 'lit-cert', float(L - c))
print(f'tags OK {ok}  FAIL {bad}  UNREADABLE {unread};  largest outward slack (kind c): {worst}')
# ---- lamt
import struct
dbl = Fr(-0.2561532224577463)
print('LAMTabs literal - |double| =', float(lit['LAMTabs'] - abs(dbl)), ' (exact double =', str(abs(dbl).numerator) + '/2^' + str(abs(dbl).denominator.bit_length() - 1) + ')')
cells = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Cells/Table.lean').read()
mm = re.search(r'def lamtRes : ℚ := (-?[0-9.eE+-]+)', cells); lr = Fr(mm.group(1))
print('Cells lamtRes == exact double:', lr == dbl, ';  -LAMTabs == lamtRes:', -lit['LAMTabs'] == lr, ';  difference', float(-lit['LAMTabs'] - lr))
# ---- E02Arith (exact), with EIS BETA0_dlead
eis = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/Const.lean').read()
mm = re.search(r'^\s+BETA0_dlead := ([-+0-9.eE]+)', eis, re.M); dlead = Fr(mm.group(1))
C = lit
lhs = C['N3P'] * (C['OFFD'] + dlead) + Fr(1, 2) * C['H33'] * (C['EPS1'] * C['N3E2'] + C['XU3']) + (C['NEEDE'] - C['MODA']) * Fr('2.5e-4')
print('E02Arith: Pi3 lhs =', float(lhs), '<= PI3', float(C['PI3']), lhs <= C['PI3'], ' margin x', float(C['PI3'] / lhs))
print('  Pi3^true from Lean literals =', float(lhs - (C['NEEDE'] - C['MODA']) * Fr('2.5e-4')), ' cert PI3T', float(C['PI3T']))
print('  C_DR<=MODA', C['C_DR_CORE'] <= C['MODA'], ' MODA<=NEEDE', C['MODA'] <= C['NEEDE'], ' FNEED<=f', C['FNEED'] <= C['f572'], ' N3P<=7.52', C['N3P'] <= C['b752'],
      ' PI3<omega', C['PI3'] < C['thOmega'], ' AG>0', C['AG_MIN'] > 0, ' 1/AG<=CB1', 1 / C['AG_MIN'] <= C['CB1'], float(C['CB1'] - 1 / C['AG_MIN']),
      ' XW', Fr(35, 48) ** 2 * C['IR'] <= C['XW_COEF'] ** 2, float(C['XW_COEF'] ** 2 / (Fr(35, 48) ** 2 * C['IR']) - 1))
# ---- strip: SRW^2 vs RW; KW vs literals
print('SRW^2 =', float(C['SRW'] ** 2), ' RW =', float(C['RW']), ' IRW^2/IR =', float(C['IRW'] ** 2 / C['IR']))
# ---- cubic table: literal vs max over ALL json regions that the Lean region uses
cj = load('/home/claude/s1spec/step3nl_v4c/cubic_E0fine_0.001_0.01_0.01.json')
print('cubic regions in json:', list(cj['sup'].keys()), ' eta', cj['eta0'], cj['eta1'], cj['alpha_max'])
regs = sorted(cj['sup'].keys(), key=lambda r: float(r.split('<')[0])); nmono = {r: len(cj['sup'][r]) for r in regs}; print(' monomials per region', nmono)
miss = 0
for ri, r in enumerate(regs):
    for mono, v in cj['sup'][r].items():
        a, b, c_ = eval(mono); nm = f'CF{ri}_{a}{b}{c_}'
        if nm not in lit: print('  json monomial without Lean field', r, mono, v); miss += 1
        elif lit[nm] < Fr(v): print('  LOW', nm); miss += 1
print('cubic table: json monomials missing/low in Lean:', miss)
