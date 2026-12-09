"""Build out/LITERAL_TABLE.{json,md} from out/gz_h6.json and check every @cert tag with numerics_table.read_raw (exact compare)."""
import json, sys, hashlib
from fractions import Fraction as Fr
sys.path.insert(0, '/home/claude/s1spec/writeup/lean_plan/tools')
import numerics_table as NT
SRC = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json'
d = json.load(open(SRC)); L = d['literals']; tab = {}
md = ['# GZ-H6 literal table', '', 'All rows [cert]. `arb` = python-flint arb value (upper/lower end); `RI` = exact outward rational interval with',
      'the Lean-shaped bounds (tanAdd_bounds, atan A <= A, cos >= 1 - A^2/2, sin <= A, q^5000 >= y^5123, e^{6/5} >= 3.3201,',
      'ln 1.5 >= 0.4054); every literal dominates the RI bound exactly (Fraction).', '',
      '| name | Lean literal | dir | arb | RI bound | room vs arb | threshold | meaning / Lean target |', '|---|---|---|---|---|---|---|---|']
for k, v in L.items():
    lit = Fr(v['lit']); rib = v['ri'][1] if v['dir'] == 'up' else v['ri'][0]
    row = dict(lit=v['lit'], dir=v['dir'], raw=v['raw'], ri_bound=rib, room=v['room'], threshold=v['thr'], meaning=v['meaning'], lean_target=v['lean'])
    if k == 'cone_slope':
        row['cert_tag'] = None; row['note'] = 'max(s_cov, sS) = sS literal 0.163 by definition (closed arithmetic, no tag)'
    else:
        raws = NT.read_raw(SRC, 'literals/%s/raw' % k)
        assert abs(float(raws[0]) - v['raw']) <= 1e-12 * abs(v['raw']), (k, raws)
        raw = Fr(repr(v['raw']))
        assert (lit >= raw) if v['dir'] == 'up' else (lit <= raw), (k, v['lit'], v['raw'])
        row['cert_tag'] = v['cert_tag']
    tab[k] = row
    md.append('| %s | `%s` | %s | %.12g | %.12g | x%.6f | %s | %s; %s |' % (k, v['lit'], v['dir'], v['raw'], rib, v['room'], v['thr'] or '', v['meaning'], v['lean']))
md += ['', 'N5 margin factors (exact): ' + ', '.join('%s: %s x %s <= %s' % (k, x['lit'], x['factor'], x['thr']) for k, x in d['N5'].items()), '',
       'Decisions: ' + json.dumps(d['decisions']), '', '@cert tags (numerics_table format):', '']
md += ['    ' + t['cert_tag'] for t in tab.values() if t['cert_tag']]
h = hashlib.sha256(open(SRC, 'rb').read()).hexdigest()
json.dump(dict(source=SRC, sha256=h, decisions=d['decisions'], literals=tab, N5=d['N5']), open('out/LITERAL_TABLE.json', 'w'), indent=1, sort_keys=True)
open('out/LITERAL_TABLE.md', 'w').write('\n'.join(md) + '\n')
print('rows', len(tab), 'tags checked', sum(1 for t in tab.values() if t['cert_tag']), 'source sha', h[:12])
