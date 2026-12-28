"""Closing check: double runs byte-identical, all flags, all negative tests rejected, number of slabs, hashes of the inputs.  usage: check.py   (writes ../out/check.json)"""
import json, hashlib, os, glob
O = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out') + '/'; S4 = '/home/claude/s1spec/step4/'; T = os.path.join(O, '..', '..') + '/'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest(); J = lambda f: json.load(open(O + f)); JL = lambda f: [json.loads(l) for l in open(O + f)]; bad = []; res = {}
for a, b in (('c0.json', 'c0_run2.json'), ('c1_run1.jsonl', 'c1_run2.jsonl'), ('c1j_run1.jsonl', 'c1j_run2.jsonl'), ('c1w.json', 'c1w_run2.json'), ('c3_run1.jsonl', 'c3_run2.jsonl'), ('c4_boot.json', 'c4_boot_run2.json'), ('c4_final.json', 'c4_final_run2.json'), ('c1x_run1.jsonl', 'c1x_run2.jsonl'), ('c4l.json', 'c4l_run2.json'), ('c1k.json', 'c1k_run2.json'), ('w4.json', 'w4_run2.json'), ('c4a.json', 'c4a_run2.json'), ('c5.json', 'c5_run2.json'), ('c7_run1.json', 'c7_run2.json'), ('c6tip.json', 'c6tip_run2.json'), ('c6ray.json', 'c6ray_run2.json'), ('c6cyl.json', 'c6cyl_run2.json')):
    res[a] = sha(O + a)
    if sha(O + a) != sha(O + b): bad.append(('differs', a))
def okr(r): v = r['ok']; return all(x is True for x in v.values()) if isinstance(v, dict) else v is True
def flags(d):
    r = []
    for k in ('ok', 'all', 'all_slabs_ok', 'all_amended'):
        if k in d: v = d[k]; r += [bool(x) for q, x in v.items() if q != 'clauses_as_in_Cert_lean'] if isinstance(v, dict) else [bool(v)]
    assert r, list(d); return all(r)
for f, n in (('c1_run1.jsonl', 179), ('c1j_run1.jsonl', 178), ('c3_run1.jsonl', 179), ('c1x_run1.jsonl', 179), ('link.jsonl', 179)):
    R = JL(f); ids = [r.get('slab', r.get('joint')) for r in R]
    if ids != list(range(2, 2 + n)) or not all(okr(r) for r in R): bad.append(('rows', f))
res['link.jsonl'] = sha(O + 'link.jsonl')
for f in ('c0.json', 'c1w.json', 'c4_boot.json', 'c4_final.json', 'c4a.json', 'c5.json', 'c7_run1.json', 'c6tip.json', 'c6ray.json', 'c6cyl.json', 'w4.json', 'c4l.json'):
    if not flags(J(f)): bad.append(('flag', f))
for f in ('c1_neg.jsonl', 'c1j_neg.jsonl', 'c3_neg.jsonl', 'c1x_neg.jsonl', 'link_neg1.jsonl', 'link_neg2.jsonl', 'link_neg3.jsonl', 'link_neg4.jsonl', 'link_neg5.jsonl'):
    if any(okr(r) for r in JL(f)): bad.append(('negative passes', f))
for f in ('c1w_neg.json', 'c4_neg.json', 'c4a_neg.json', 'c5_neg1.json', 'c5_neg2.json', 'c7_neg.json', 'c7_neg4.json', 'c6tip_neg.json', 'c6ray_neg.json', 'c6cyl_neg.json', 'w4_neg.json', 'c4l_neg.json'):
    if flags(J(f)): bad.append(('negative passes', f))
for f in ('c4_boot.json', 'c4_final.json'):                                                 # slack 2 U_(m+1) l^(m+1) assumed by H0..H2, e1, e2 in c1.py and km
    k = [float(x) for x in J(f)['kslack']]
    if not (len(k) == 3 and k[0] < .0022 and k[1] < 5 and k[2] < 14000): bad.append(('kslack', f))
if J('c1k.json')['slabs'] != [2, 180] or J('c4l.json')['slabs'] != 179: bad.append(('range', 'c4l'))
if not (J('nan_test.json')['all'] is True and all(v == 'refused' for v in J('nan_test.json')['tests'].values())): bad.append(('nan', 'nan_test'))
if os.path.exists(O + 'c0_neg.json') or 'g0 must be > 0' not in open(O + 'c0_neg.log').read(): bad.append(('negative', 'c0'))
for f in ('c6tip.json', 'c6ray.json', 'c6cyl.json', 'c4a.json', 'c1_run1.jsonl'):
    if 'nan' in open(O + f).read().lower(): bad.append(('nan', f))
inp = {p: sha(p) for p in [S4 + 'p2/out_v42/tip_knots.json', S4 + 't6/base.py', S4 + 't6/tp.py', S4 + 't1/rep.py']}; inp.update({'S1LINK/' + p: sha(T + 'S1LINK/' + p) for p in ('scripts/base.py', 'data/prof_sf1.pkl', 'data/adj4.pkl')})
inp['polished_v2/slab_*.pkl (sha256 of the list of sha256)'] = hashlib.sha256(''.join(sha(p) for p in sorted(glob.glob(S4 + 't1/polished_v2/slab_*.pkl'))).encode()).hexdigest()
out = dict(ok=not bad, bad=bad, amended_only=['RayCert.h3 j=3'], outputs=res, inputs=inp, scripts={os.path.basename(p): sha(p) for p in sorted(glob.glob(O + '../scripts/*.py'))}); json.dump(out, open(O + 'check.json', 'w'), indent=0); print('ok', not bad, bad)
