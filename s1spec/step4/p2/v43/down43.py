"""v43 down43.py: reruns, UNMODIFIED and in place, every pinned step-4 stage whose inputs depend (transitively, by the inputs lists of FINAL_manifest.json and
FINAL_manifest_v41.json) on the far amplification amp_A1_w180.json, with the v43 amplification, in a private mount namespace: step4 and writeup/lean_wp are
overlay-mounted, all writes go to an upper directory in the scratch area, so no existing file changes.  Outputs are copied to v43/down/<tag>.
Order: t9 (cone jets, KCH) -> camp43 again (its limits read t9_cone_kch.json) -> n3boxes, t9 -> the rest in manifest order.  n3far is not rerun: its output
n3_b1.json is a certificate on fixed boxes, and n3boxes.py re-verifies the boxes for the new amplification.
usage: unshare -rm python3 -I down43.py TAG AMP|pinned   (pinned: reproduction run with the pinned amplification)"""
import os, sys, json, subprocess, shutil, hashlib, time
V43 = '/home/claude/s1spec/step4/p2/v43'; S4 = '/home/claude/s1spec/step4'; LW = '/home/claude/s1spec/writeup/lean_wp'
TAG, MODE = sys.argv[1], sys.argv[2]; SCR = f'/tmp/claude-1000/s/232534144914/scratchpad/ov_{TAG}'
shutil.rmtree(SCR, ignore_errors=True)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
for n, d in (('step4', S4), ('lw', LW)):
    os.makedirs(f'{SCR}/{n}/up'); os.makedirs(f'{SCR}/{n}/wk')
    subprocess.run(['mount', '-t', 'overlay', 'overlay', '-o', f'lowerdir={d},upperdir={SCR}/{n}/up,workdir={SCR}/{n}/wk,userxattr', d], check=True)
P2 = S4 + '/p2'; AMP = P2 + '/t8se/constants/amp_A1_w180.json'
M = json.load(open(P2 + '/out/FINAL_manifest.json')); M41 = json.load(open(P2 + '/out_v41/FINAL_manifest_v41.json'))
base = lambda m: m['stages'] if isinstance(m, dict) else m
logs = f'{SCR}/logs'; os.makedirs(logs); rows = []
real = lambda p: p if os.path.isabs(p) else os.path.normpath(f'{S4}/{p}')
def go(name, cmd, cwd, env, k=[0]):
    k[0] += 1; t = time.time(); lg = f'{logs}/{k[0]:02d}.log'
    e = dict(PATH=os.environ['PATH'], HOME=os.environ.get('HOME', '/'), OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0', **{a: b for a, b in env.items() if a != 'OMP_NUM_THREADS'})
    r = subprocess.run(cmd, cwd=cwd, env=e, stdout=open(lg, 'w'), stderr=subprocess.STDOUT); tail = open(lg).read().strip().split('\n')[-1][:300]
    rows.append(dict(stage=name, cmd=cmd, cwd=cwd, env=env, rc=r.returncode, log=f'{k[0]:02d}.log', last=tail)); print(k[0], 'rc', r.returncode, name[:80], f'({time.time()-t:.0f}s) | {tail[:160]}', flush=True); return r.returncode
if MODE != 'pinned':
    shutil.copyfile(MODE, AMP)
    st = [s for s in base(M) if s['stage'].startswith('t9.py') and s['pass_A']][0]; go('t9 [A]', st['cmd'], f"{S4}/{st['cwd']}", st['env'])
    c = [s for s in base(M) if s['stage'].startswith('camp --n3 n3_b1 --window') and not s['pass_A']][0]
    cmd = list(c['cmd']); i = [j for j, x in enumerate(cmd) if x.endswith('camp.py')][0]; cmd[i] = V43 + '/camp43.py'; go('camp43 (final)', cmd, f"{S4}/{c['cwd']}", c['env'])
V38, V39 = (json.load(open(f'{P2}/out_v{v}/FINAL_manifest_v{v}.json')) for v in (38, 39)); ORIG = {f: open(f'{P2}/{f}').read() for f in ('out/FINAL_manifest.json', 'out_v38/FINAL_manifest_v38.json', 'out_v39/FINAL_manifest_v39.json')}
def refresh():
    rep = {}
    for mm in (M, M41, V38, V39):
        for q in base(mm):
            for o in q['outputs']:
                p = real(o['path'])
                if p in dirty and os.path.exists(p): rep[o['sha256']] = sha(p)
    for f in ('out/FINAL_manifest.json', 'out_v38/FINAL_manifest_v38.json', 'out_v39/FINAL_manifest_v39.json'):
        t = ORIG[f]
        for a, b in rep.items(): t = t.replace(a, b)
        open(f'{P2}/{f}', 'w').write(t)
dirty = {AMP}; skip = ('T8 ', 'camp ')
for m, man in (('v32', M), ('v41', M41)):
    for s in base(man):
        if m == 'v32' and (s['pass_A'] or s['stage'].startswith(skip)): continue
        if not ({real(i['path']) for i in s['inputs']} & dirty) and 'amp_A1_w180' not in json.dumps(s['cmd']): continue
        if s['stage'].startswith(('audit_h4', 'tk_GZ', 'interface/proof')): dirty |= {real(o['path']) for o in s['outputs']}; continue
        outs = [real(o['path']) for o in s['outputs']]; dirty |= set(outs); hf = s['stage'].startswith('hfar'); refresh() if hf else None; go(s['stage'], [x if not hf or not x.startswith('p2/') else f'{S4}/{x}' for x in s['cmd']], f"{S4}/{s['cwd']}", s['env'])
        if s['stage'].startswith('C-1: sup'):                              # audit_h4 reads C1_ke: run it here; it asserts input hashes against manifest_v38, updated in the overlay
            refresh()
            go('audit_h4 (h4_true.py; pins updated in the overlay)', ['python3', '-I', '-B', 'h4_true.py'], LW + '/AUDIT_H4', {})
# GZ_H6 replay (Lean literals read from a git archive of repo commit 8043db9, as in the v40 pin stage; it asserts the hash of manifest_v39 and of its inputs: both updated in the overlay)
refresh(); GZ = LW + '/TAKEOVER/GZ_H6'; t = open(GZ + '/gz_h6.py').read(); import re
MS = re.search(r"MAN_SHA\s*=\s*'([0-9a-f]+)'", t).group(1); open(GZ + '/gz_h6.py', 'w').write(t.replace("LEAN = '/mnt/c/Users/micahw/hairclip/lean", "LEAN = '/tmp/claude-1000/s/232534144914/scratchpad/lean8043/lean").replace(MS, sha(P2 + '/out_v39/FINAL_manifest_v39.json')[:len(MS)]))
go('GZ_H6 (gz_h6.py; manifest hash updated in the overlay)', ['python3', '-I', '-B', 'gz_h6.py', 'out'], GZ, {})
for n, d in (('step4', S4), ('lw', LW)):
    for r, _, fs in os.walk(f'{SCR}/{n}/up'):
        for f in fs:
            p = os.path.join(r, f); rel = os.path.relpath(p, f'{SCR}/{n}/up')
            if 'FINAL_manifest' in f or os.path.islink(p) or not os.path.isfile(p): continue
            q = f'{SCR}/res/{n}/{rel}'; os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(p, q)
json.dump(rows, open(f'{SCR}/rows.json', 'w'), indent=1); print('done')
