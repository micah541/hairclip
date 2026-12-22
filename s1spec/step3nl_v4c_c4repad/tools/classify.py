"""class (B) for every changed literal: TRUE_ON_C4 (refined certified C^4 bound of the same quantity does not exceed the CURRENT literal), PROVABLY_FALSE (whole certified enclosure beyond it),
else UNDECIDED (only an upper bound / overlapping enclosure is available and it exceeds the literal)."""
import json, re, sys, os
from fractions import Fraction as F
R = '/home/claude/s1spec/step3nl_v4c_c4repad'; D = R + '/refine/c4_20_200_2'; ch = json.load(open(R + '/out/changes.json'))['changes']
cub = json.load(open(D + '/cubic_E0fine_0.001_0.01_0.01.json')); al = json.load(open(D + '/alin_E0_spec_0.001.json')); dr = json.load(open(D + '/e0_strip_drift.json'))
base = json.load(open(R + '/ov/c4_1/step3nl_v4c/upper/alin_E0_spec_0.001.json'))
tags = {}; ls = open(R + '/shadow/E02S/Const.lean', encoding='utf-8').read().split('\n')
for i, l in enumerate(ls):
    m = re.match(r'^  (\w+) : ℝ', l)
    if m and '@cert' in ls[i - 1]: tags[m.group(1)] = (re.search(r'file=(\S+)', ls[i - 1]).group(1), re.search(r'key=(.*?) raw=', ls[i - 1]).group(1))
flat = lambda d: max(v['spec01'] for v in d['sup'].values())
fl2 = lambda d, k: max(v[k] for v in d['sup'].values()); out = {}
for c in ch:
    f, old = c['field'], F(c['old']); r = None
    if c['file'].startswith('E02S'):
        fn, k = tags[f]
        if 'cubic_E0fine' in fn:
            p = cub
            for q in k.strip('"').split('/'): p = p[q]
            r = p
        elif f in dr: r = dr[f]
        elif f == 'ALIN_sq': assert abs(flat(base) - c['c4']) < 1e-12 * c['c4'], (flat(base), c['c4']); r = flat(al)
        elif f == 'ALIN_AB': assert abs(fl2(base, '|a02+a20|') - c['c4']) < 1e-9, fl2(base, '|a02+a20|'); r = fl2(al, '|a02+a20|')
    out[c['file'] + ':' + f] = dict(old=c['old'], c4=c['c4'], dir=c['dir'], refined=r, room_rel=None if r is None else float((old - F(r)) / old), cls='TRUE_ON_C4' if r is not None and F(r) <= old else 'UNDECIDED')
from collections import Counter
n = Counter((k.split(':')[0], v['cls']) for k, v in out.items()); print(n); print('min rooms of TRUE:', sorted((v['room_rel'], k) for k, v in out.items() if v['cls'] == 'TRUE_ON_C4')[:6])
print('undecided:', [k.split(':')[1] for k, v in out.items() if v['cls'] == 'UNDECIDED']); print('refined but not below:', [(k, v['room_rel']) for k, v in out.items() if v['refined'] and v['cls'] == 'UNDECIDED'])
json.dump(out, open(R + '/out/classify.json', 'w'), indent=1)
