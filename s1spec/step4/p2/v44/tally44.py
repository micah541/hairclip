"""Tallies of the independent checks from their raw outputs (no arithmetic is redone).  Writes out_v44/tally44.json; any failed assertion stops the driver."""
import json, re
TK = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER'; R = TK + '/STEP4_RECHECK/out/'; ALL = set(range(2, 181))
import hashlib, os
o = {}
P = json.load(open(TK + '/INDEP_CHECK/PIN_LIST.json')); assert P['total'] == dict(PASS=1064, HAND=1) and len(P['code_all']) == 1; o['indep_check'] = P['total']
I = TK + '/INDEP_CHECK/'; LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
pins = {I + k: h for g in ('scripts', 'out', 'docs') for k, h in P[g].items()}; pins.update({LEAN + k: h for k, h in P['inputs_lean'].items()}); pins.update(P['inputs_step3']); pins.update({k: v['sha256'] for k, v in P['data_not_copied'].items()})
bad = [p for p, h in pins.items() if not os.path.isfile(p) or hashlib.sha256(open(p, 'rb').read()).hexdigest() != h]; o['indep_pin_list'] = dict(files=len(pins), mismatches=bad); assert not bad, bad
S = json.load(open(I + 'out/SUMMARY.json'))['rows']; c = {}
for r in S: c[r['status']] = c.get(r['status'], 0) + 1
assert c == dict(PASS=1064, HAND=1), c; o['indep_rows'] = c; o['indep_hand'] = [r['field'] for r in S if r['status'] == 'HAND']
L = lambda f: [json.loads(x) for x in open(R + f) if x.strip()]
def bools(v):
    if isinstance(v, bool): yield v
    elif isinstance(v, dict):
        for x in v.values(): yield from bools(x)
    elif isinstance(v, list):
        for x in v: yield from bools(x)
def ok(r):
    if 'cmp' in r and 'bad' in r: return not r['bad'] and all(v <= 0 for k, v in r['cmp'].items() if k != 'hardy')      # gard2: relative excess over the pin; 'hardy' alone is cruder, only its combinations are used
    b = list(bools(r)); assert b, r['slab']; return all(b)
for f in ('coer2', 'gard2', 'c3', 'farg', 're2'):
    D = L(f + '.jsonl'); s = {r['slab'] for r in D if ok(r)}; assert s == ALL and all(ok(r) for r in D), f; o[f] = len(s)
o['gard2_largest_rel'] = {k: max(r['cmp'][k] for r in L('gard2.jsonl')) for k in L('gard2.jsonl')[0]['cmp']}
a = {r['slab'] for r in L('far.jsonl') if ok(r)} | {r['slab'] for r in L('far3.jsonl')if ok(r)}; assert a == ALL and all(ok(r) for r in L('far3.jsonl')); o['far (far.jsonl passes + far3.jsonl)'] = len(a)
best = {}
for f in ('gam.log', 'gam_fine.log'):
    for l in open(R + f):
        m = re.match(r'(\d+) .*rel to pinned \[(.*)\]', l)
        if m: best[int(m[1])] = [float(x) for x in m[2].split(',')]                  # gam_fine (finer balls) supersedes gam
assert set(best) == ALL and all(max(v) <= 0 for v in best.values()), [k for k, v in best.items() if max(v) > 0]; o['gam'] = dict(slabs=len(best), largest_rel=[max(v[j] for v in best.values()) for j in range(4)])
A = {}
for l in open(R + 'atp.log'):
    m = re.match(r'(\d+) sup\|kappa e\| own (\S+) at \S+ pinned ([\d.eE+-]+); A\+ own (\S+) pinned (\S+)', l)
    if m: A[int(m[1])] = [float(x) for x in m.groups()[1:]]
tip = {int(m[1]): m[2] for m in (re.match(r'(\d+) (True|False) ', l) for l in open(R + 'tip.log')) if m}; assert set(tip) == ALL and set(tip.values()) == {'True'}; o['tip'] = len(tip)
assert set(A) == ALL and all(v[0] <= v[1] and v[2] <= v[3] for v in A.values()); o['atp'] = dict(slabs=len(A), largest_ratio=[max(v[0] / v[1] for v in A.values()), max(v[2] / v[3] for v in A.values())])
json.dump(o, open('/home/claude/s1spec/step4/p2/out_v44/tally44.json', 'w'), indent=1); print(json.dumps(o))
