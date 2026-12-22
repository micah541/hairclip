"""compare: (1) baseline c3_1 vs pinned output (all numeric leaves equal); (2) c4_1 vs c4_2 (byte-identical);
(3) every Lean @cert literal (repo /mnt/c/Users/micahw/hairclip/lean, read-only) that consumes a rerun output, exact rational comparison
of the recomputed c4 value against the decimal literal in the tag's direction.  Writes out/compare.json and out/compare.md."""
import os, re, json, glob, hashlib
from fractions import Fraction as Fr
ROOT = '/home/claude/s1spec/step3nl_v4c_c4transfer'; LEAN = '/mnt/c/Users/micahw/hairclip/lean'
STAGE_OF = {'step3nl_v4c/cubic_E0fine_0.001_0.01_0.01.json': ('cubic_E0fine', 'cubic_E0fine_0.001_0.01_0.01.json'),
            'step3nl_v4c/psi3ip.json': ('psi3ip', 'psi3ip.json'),
            'step3nl_v4c/v4bcert/out/e0_strip_drift.json': ('e0_strip_drift', 'e0_strip_drift.json'),
            'step3nl_v4c/agent_mod/lemma/lem_integrals.json': ('lem_integrals', 'lem_integrals.json'),
            'step3nl_v4c/agent_mod/gram8_g1s4.json': ('mod_gram2_g1s4', 'gram8_g1s4.json'),
            'step3nl_v4c/agent_mod/bloop/pair_f3.json': ('bloop_pair', 'pair_f3.json'),
            'step3nl_v4c/agent_mod/bloop/bloop.json': ('bloop_forms', 'bloop.json')}
SD_NAMES = ('M_STRIP_00', 'M_STRIP_01', 'M_STRIP_02', 'M_STRIP_11', 'M_STRIP_12', 'M_STRIP_22', 'IR', 'IRW', 'RW', 'XW_COEF', 'CD1', 'CD0',
            'CA1', 'CA0', 'CB1', 'CB0', 'RA2', 'RB2', 'C_DR_CORE')
ALIN = {'ALIN_sq': 'spec01', 'ALIN_AB': '|a02+a20|', 'ALIN_W1B': '|a12+a21|', 'ALIN_BB': '|a22|'}
TAG = re.compile(r'@cert file=(\S+) key=("[^"]*"|\S+) raw=(\S+) lit=(\S+) dir=(\S+) kind=(\S+)')
def norm(p):
    p = p.replace('/home/claude/', '')
    return p[len('s1spec/'):] if p.startswith('s1spec/') else p
def get(d, key):
    parts = key.split('/') if '/' in key else key.split('.')
    for k in parts:
        d = d[int(k)] if isinstance(d, list) else d[k]
    return d
def load(stage, mode, fn):
    p = os.path.join(ROOT, 'runs', stage, mode, fn)
    return json.load(open(p)) if os.path.exists(p) else None
def leaves(a, pre=''):
    if isinstance(a, dict):
        for k in a: yield from leaves(a[k], pre + '/' + str(k))
    elif isinstance(a, list):
        for i, v in enumerate(a): yield from leaves(v, pre + '/' + str(i))
    else: yield pre, a
SKIP_LEAF = ('/args', 'runtime', '/time')
def base_check(stage, fn, ref):
    new = load(stage, 'c3_1', fn)
    if new is None: return 'missing'
    old = json.load(open(ref)); a = dict(leaves(old)); b = dict(leaves(new)); bad = []
    for k in set(a) | set(b):
        if any(s in k for s in SKIP_LEAF): continue
        if a.get(k, 'MISSING') != b.get(k, 'MISSING'): bad.append((k, a.get(k, 'MISSING'), b.get(k, 'MISSING')))
    return 'reproduces' if not bad else bad[:10]
rows = []
for f in glob.glob(LEAN + '/**/*.lean', recursive=True):
    for ln, line in enumerate(open(f, encoding='utf-8'), 1):
        m = TAG.search(line)
        if not m: continue
        fp, key, raw, lit, dr, kind = m.groups(); key = key.strip('"'); n = norm(fp)
        src = None
        if n in STAGE_OF: st, fn = STAGE_OF[n]; src = ('direct', st, fn, key)
        elif n == 'step3nl_v4c/v4bcert/out/e0v4b_constants.json' and key.startswith('constants/'):
            nm = key.split('/')[1]
            if nm in SD_NAMES: src = ('e0v4b<-e0_strip_drift', 'e0_strip_drift', 'e0_strip_drift.json', nm)
            elif nm in ALIN: src = ('e0v4b<-alin(max over regions)', 'alin_E0_spec', 'alin_E0_spec_0.001.json', nm)
            else: src = ('e0v4b (downstream, not rerun)', None, None, nm)
        elif n == 'step3nl_v4c/v4bcert/out/e0_lemma_consts.json':
            src = ('e0_lemma_consts (downstream, not rerun)', None, None, key)
        if src is None: continue
        how, st, fn, k2 = src
        r = dict(stage=st, lean=os.path.relpath(f, LEAN) + f':{ln}', file=n, key=key, raw=raw, lit=lit, dir=dr, kind=kind, via=how)
        if st is None: r['status'] = 'NOT_RERUN'; rows.append(r); continue
        vals = {}
        for mode in ('c3_1', 'c4_1', 'c4_2'):
            d = load(st, mode, fn)
            if d is None: continue
            vals[mode] = (max(d['sup'][rg][ALIN[k2]] for rg in d['sup']) if how.startswith('e0v4b<-alin') else get(d, k2))
        if 'c4_1' not in vals: r['status'] = 'PENDING'; rows.append(r); continue
        L = Fr(lit); v = Fr(vals['c4_1']); r['c3'] = vals.get('c3_1'); r['c4'] = vals['c4_1']
        r['raw_matches_c3'] = (vals.get('c3_1') is not None and float(vals['c3_1']) == float(raw))
        if dr == 'up': ok = v <= L; room = (L - v) / abs(L) if L else None
        elif dr in ('down', 'exact'): ok = v >= L; room = (v - L) / abs(L) if L else None
        else: ok = None; room = None
        r['status'] = 'PASS' if ok else 'FAIL'; r['room_rel'] = float(room) if room is not None else None
        if dr == 'exact': r['note'] = "dir=exact treated as a lower bound (ag_min = inf alpha_g); exact equality also reported"; r['exact_equal'] = (v == L)
        rows.append(r)
stages = sorted({v[0] for v in STAGE_OF.values()} | {'alin_E0_spec', 'bg2_g3', 'bloop_rem'})
REF = {'cubic_E0fine': '/home/claude/s1spec/step3nl_v4c/cubic_E0fine_0.001_0.01_0.01.json', 'psi3ip': '/home/claude/s1spec/step3nl_v4c/psi3ip.json',
       'e0_strip_drift': '/home/claude/s1spec/step3nl_v4c/v4bcert/out/e0_strip_drift.json', 'lem_integrals': '/home/claude/s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json',
       'mod_gram2_g1s4': '/home/claude/s1spec/step3nl_v4c/agent_mod/gram8_g1s4.json', 'bloop_pair': '/home/claude/s1spec/step3nl_v4c/agent_mod/bloop/pair_f3.json',
       'bloop_forms': '/home/claude/s1spec/step3nl_v4c/agent_mod/bloop/bloop.json', 'alin_E0_spec': '/home/claude/s1spec/step3nl_v4c/alin_E0_spec_0.001.json',
       'bg2_g3': '/home/claude/s1spec/step3nl_v4c/agent_mod/bloop/gram7_g3.json', 'bloop_rem': '/home/claude/s1spec/step3nl_v4c/agent_mod/bloop/rem.json'}
st_info = {}
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
for st in stages:
    fn = os.path.basename(REF[st]); info = dict(baseline=base_check(st, fn, REF[st]))
    p1, p2 = (os.path.join(ROOT, 'runs', st, m, fn) for m in ('c4_1', 'c4_2'))
    info['double_run'] = ('identical' if (os.path.exists(p1) and os.path.exists(p2) and sha(p1) == sha(p2)) else
                          ('differs' if os.path.exists(p2) else 'missing'))
    for m in ('c3_1', 'c4_1', 'c4_2'):
        a = os.path.join(ROOT, 'runs', st, m, 'args.json')
        if os.path.exists(a): info[f'runtime_{m}_s'] = round(json.load(open(a))['runtime_s'], 1)
        lg = os.path.join(ROOT, 'runs', st, m, 'run.log')
        if os.path.exists(lg):
            w = [l for l in open(lg) if l.startswith('WATCHDOG')]
            if w: info[f'watchdog_{m}'] = w[-1].strip()
    # all numeric changes c3 -> c4 (relative)
    a, b = load(st, 'c3_1', fn), load(st, 'c4_1', fn)
    if a and b:
        ch = []
        A_, B_ = dict(leaves(a)), dict(leaves(b))
        for k in A_:
            if any(s in k for s in SKIP_LEAF): continue
            x, y = A_[k], B_.get(k)
            if isinstance(x, (int, float)) and isinstance(y, (int, float)) and not isinstance(x, bool) and x != y:
                ch.append((abs(y - x) / max(abs(x), 1e-300), k, x, y))
        ch.sort(reverse=True); info['n_changed_leaves'] = len(ch); info['max_rel_change'] = ch[:3]
    st_info[st] = info
json.dump(dict(stages=st_info, tags=rows), open(os.path.join(ROOT, 'out', 'compare.json'), 'w'), indent=1)
from collections import Counter
print(Counter((r['via'].split(' ')[0], r['status']) for r in rows))
for st, i in st_info.items(): print(st, {k: v for k, v in i.items() if k != 'max_rel_change'})
