"""premises42.py: run inside `unshare -rm`: step3nl_v4c_premises run_all.sh sequence (s1_arms, step4_clock, misc_checks, mk_tags) unmodified in a private overlay (ns42), output compared leaf-wise with the stored out/ -> out_v42/premises_repro.json.
The Lean sources read by the stage got @cert tags on Dec 21 (commit 8d5917c): the bytes recorded by the stage are taken from git (5a4fc78 or 8d5917c, hash asserted) and bind-mounted inside
the private namespace only; the later edits of these files are compared with comments stripped (lean_changed)."""
import sys, json; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42'); from ns42 import *
D = DIRS['prem']; ref = {f: open(f'{D}/out/{f}', 'rb').read() for f in ('s1_arms.json', 'step4_clock.json', 'misc_checks.json', 'PROPOSED_TAGS.txt')}
n = NS('prem_' + sys.argv[1]); RP = '/mnt/c/Users/micahw/hairclip'; lean = {}
def strip(t):                                                                  # Lean text without (nested) block comments, line comments and blank space
    o, i, d = [], 0, 0
    while i < len(t):
        if t.startswith('/-', i): d += 1; i += 2
        elif d and t.startswith('-/', i): d -= 1; i += 2
        elif d: i += 1
        elif t.startswith('--', i): i = (t.find('\n', i) + 1 or len(t) + 1) - 1
        else: o.append(t[i]); i += 1
    return ''.join(''.join(o).split())
for f in ('s1_arms', 'step4_clock', 'misc_checks'):
    for p, h in json.loads(ref[f + '.json'])['args']['inputs'].items():
        h = h['sha256'] if isinstance(h, dict) else h
        if not p.startswith(RP) or p in lean or sha(p) == h: continue
        b = next(b for c in ('5a4fc78', '8d5917c') for b in [subprocess.run(['git', '-c', 'safe.directory=*', '-C', RP, 'cat-file', 'blob', f'{c}:{p[len(RP)+1:]}'], capture_output=True).stdout] if hashlib.sha256(b).hexdigest() == h)
        cur = open(p).read(); q = f'{n.scr}/lean_{len(lean)}'; open(q, 'wb').write(b); lean[p] = dict(recorded=h, current=sha(p), code_equal_without_comments=strip(cur) == strip(b.decode()))
        subprocess.run(['mount', '--bind', q, p], check=True); assert sha(p) == h
O = f'{n.scr}/prem/up/out_v42'
for s in ('s1_arms', 'step4_clock', 'misc_checks', 'mk_tags'): n.go('premises ' + s, ['python3', '-I', '-B', s + '.py'], D, {'PREM_OUT': D + '/out_v42', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1'})
def fl(o, k=''):
    if isinstance(o, dict):
        for a, b in o.items(): yield from fl(b, k + '/' + a)
    elif isinstance(o, list):
        for i, b in enumerate(o): yield from fl(b, k + f'/{i}')
    else: yield k, o
out = {}
for f, r in ref.items():
    b = open(f'{O}/{f}', 'rb').read() if os.path.exists(f'{O}/{f}') else b''
    if b == r: out[f] = dict(identical=True); continue
    if f.endswith('.txt') or not b: out[f] = dict(identical=False, present=bool(b)); continue
    x, y = dict(fl(json.loads(b))), dict(fl(json.loads(r))); d = sorted(k for k in set(x) | set(y) if x.get(k) != y.get(k)); val = [k for k in d if '/args' not in k and 'sha256' not in k and '/inputs' not in k and 'pinned_by' not in k and 'unpinned' not in k]
    out[f] = dict(identical=False, n=len(y), record_only=len(d) - len(val), record_keys=d[:12], value_differences=[(k, str(x.get(k))[:60], str(y.get(k))[:60]) for k in val])
ok = all(r['rc'] == 0 for r in n.rows) and all(v['identical'] or v.get('value_differences') == [] for v in out.values())
json.dump(dict(ok=ok, lean_changed=lean, files=out, rc=[(r['stage'], r['rc'], r['loads_store']) for r in n.rows]), open(n.scr + '/premises_repro.json', 'w'), indent=1); print(json.dumps(lean, indent=0)); print('ok' if ok else 'DIFFERENCES', json.dumps(out)[:1500])
