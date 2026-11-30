#!/usr/bin/env python3
"""WP23a_DESIGN: read-only census of the (A) chain objects behind (D1) at levels 0,1,2 (counts only; no certified number is produced).
Run: cd /home/claude/s1spec/writeup/lean_wp/WP23a_DESIGN && PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/count_d1.py"""
import sys, os, json, resource
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor')
import arlib as L
from arlib import WX, Q_
import ramp_rep as RR
T = WX.build_tables()
out = {}
for j in (0, 1, 2):
    n = j + 2
    d = dict(pairs=len(T[j]), monomials=sum(len(v) for v in T[j].values()),
             max_m=max(m for v in T[j].values() for (m, i, r) in v), max_r=max(r for v in T[j].values() for (m, i, r) in v),
             m_by_pair={str(k): sorted({m for (m, i, r) in v}) for k, v in T[j].items()})
    At = L.at_eval(Q_(11, 100), Q_(52, 100), Q_(1, 20))
    used = sorted({(i, r) for v in T[j].values() for (m, i, r) in v})
    d['A_used'] = [str(x) for x in used]
    d['At_jetkeys'] = {str(k): [str(x) for x in At[k].keys()] for k in used}
    Asym = L.asym(Q_(1, 20))[0]
    d['At_sym_terms'] = {str(k): sum(len(v) for v in Asym[k].values()) for k in used}
    items = WX.classify_x(T, j, Q_(52, 100), At, M0zq=Q_(1, 50))
    cnt = {}
    for it in items:
        key = (it[0],) + tuple(it[1:-1]); cnt[str(key)] = cnt.get(str(key), 0) + 1
    d['classify_core'] = cnt
    Atr = L.at_eval(RR.M0R, RR.M1R, RR.UR); Abr = L.ab_honest(Atr)
    for mode in ('J', 'IBP'):
        jf, cls = RR.level_terms(j, T, Atr, Abr, mode)
        d['ramp_' + mode] = dict(jetfree={str(k): len(v) for k, v in jf.items()}, classes={str(k): len(v) for k, v in cls.items()},
                                 A_orders=sorted({str((e['i'], e['R'])) for v in cls.values() for e in v}),
                                 mq_used=sorted({str(e['k']) for v in cls.values() for e in v} | {str(kk) for v in jf.values() for c, kk in v}))
    out[j] = d
out['maxrss_MB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/WP23a_DESIGN/logs/count_d1.json', 'w'), indent=1, default=int)
print(json.dumps(out, default=int))
