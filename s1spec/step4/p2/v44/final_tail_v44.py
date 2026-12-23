"""v44 driver: manifest stage of Dec 23 2026 (independent checks).  Writes p2/out_v44/FINAL_manifest_v44.json (atomically).  New files only; every earlier file is read only.
(The name v43 belongs to the repair of Theorem P2, which is pinned in v42; there is no manifest v43.)
At the start and the end: v3.2 / v3.3 / v38 / v39 / v40 / v41 are verified by the functions of the v42 driver (imported read-only) and every pin of FINAL_manifest_v42.json is re-hashed; a mismatch
is accepted only by the three known exceptions.  Stages 0-82 CARRIED from v42 by hash (not rerun).  83- new, all of kind 'files' (long runs by the checkers, NOT repeated by the driver) with a cheap check
run by the driver: litcheck.py (literals and definitions against the Lean text) and tally44.py (pin list of the checker re-hashed; pass/fail counts from the raw outputs).
usage: nice -n 19 python3 -I -B final_tail_v44.py [--final PATH]"""
import os, sys, json, hashlib, subprocess, time, glob, importlib.util
H = '/home/claude'; S1 = f'{H}/s1spec'; S4 = f'{S1}/step4'; P2 = f'{S4}/p2'; V = f'{P2}/v44'; OV = f'{P2}/out_v44'; V41 = f'{P2}/v42'
V41MAN = f'{P2}/out_v42/FINAL_manifest_v42.json'; V41MAN_SHA = 'efe4719e293792cbdc3bcbc29ae77f536a80d325c9b73fd88d1d9659167174c3'
REPO = '/mnt/c/Users/micahw/hairclip'; TK = f'{REPO}/s1spec/writeup/lean_wp/TAKEOVER'; SDL = f'{REPO}/lean'
FINAL = sys.argv[sys.argv.index('--final') + 1] if '--final' in sys.argv else f'{OV}/FINAL_manifest_v44.json'; assert FINAL.startswith(OV + '/')
os.makedirs(f'{OV}/logs', exist_ok=True)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else 'MISSING'
ab = lambda p: p if p.startswith('/') else os.path.join(S4, p)
rel = lambda p: os.path.relpath(p, S4) if p.startswith(S4 + '/') else p
_a = sys.argv; sys.argv = [f'{V41}/final_tail_v42.py']; _s = importlib.util.spec_from_file_location('final_tail_v42', f'{V41}/final_tail_v42.py'); D41 = importlib.util.module_from_spec(_s); _s.loader.exec_module(D41); sys.argv = _a
D40, D39, D38, accepted, write_atomic = D41.D40, D41.D39, D41.D38, D41.accepted, D41.write_atomic
git = lambda *a: subprocess.run(['git', '-C', REPO, *a], capture_output=True)
HEAD = 'b6fb860eb56ea5ae15c567e5a4a9d425dab3cfc9'
blobs = {l.split('\t', 1)[1]: l.split()[2] for l in git('ls-tree', '-r', '--full-tree', '-z', HEAD).stdout.decode().split('\0') if l}
def repo_pin(p, role):
    g = os.path.relpath(p, REPO); r = dict(path=p, git_path=g, sha256=sha(p), role=role); assert r['sha256'] != 'MISSING', p
    if g in blobs and hashlib.sha256(git('cat-file', 'blob', blobs[g]).stdout).hexdigest() == r['sha256']: r['git_commit'] = HEAD
    else: r['git_commit'] = None; r['note'] = 'not in the commit at pin time (untracked or changed); pinned by the working-tree bytes'
    return r
git_sha = lambda g: hashlib.sha256(git('cat-file', 'blob', blobs[g]).stdout).hexdigest() if g in blobs else None   # v42 pinned files that were untracked then: the working tree or the commit HEAD must have those bytes
def verify_v42():
    m = json.load(open(V41MAN)); last = {}
    for P in m['stages']:
        for f in P['inputs']: last.setdefault(f['path'], f['sha256'])
        for f in P['outputs']: last[f['path']] = f['sha256']
    groups = dict(stage_paths=last, reused_v32=dict(m['reused_v32']), script_sha256=m['script_sha256'], logs={P['log']['path']: P['log']['sha256'] for P in m['stages'] if isinstance(P.get('log'), dict)})
    accd, other = {}, {}
    for g, d in groups.items():
        for q, h in d.items():
            if sha(ab(q)) != h: a = accepted(q, h); (accd if a else other)[q] = dict(group=g, pinned_sha256=h, current_sha256=sha(ab(q)), accepted_by=a)
    rb = [r['path'] for P in m['stages'] for r in P.get('repo_inputs', []) if not ((sha(ab(r['overlay_copy'])) == r['sha256']) if r.get('overlay_copy') else D40.blob_ok(r) if r['git_commit'] else sha(r['path']) == r['sha256'] or git_sha(r['git_path']) == r['sha256'])]
    return dict(manifest=rel(V41MAN), manifest_sha256=sha(V41MAN), stages=len(m['stages']), pins_rehashed=sum(len(d) for g, d in groups.items() if g != 'logs'), accepted_by_exception=accd, other_mismatches=other,
                repo_input_mismatches=rb, ok=sha(V41MAN) == V41MAN_SHA and not other and not rb), m
def verify_all():
    r = D41.verify_all()[0]; r['v42'], M = verify_v42()
    for k, v in r.items(): assert v['ok'], (k, v)
    return r, M
BASE_ENV = dict(PATH='/home/micahw/venv/bin:/usr/bin:/bin', LC_ALL='C.UTF-8', PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', HOME='/home/micahw')
def tree(d, skip=()):
    r = []
    for a, ds, fs in os.walk(d):
        ds[:] = sorted(x for x in ds if x != '__pycache__' and os.path.relpath(os.path.join(a, x), d) not in skip)
        r += [os.path.join(a, f) for f in sorted(fs) if not f.endswith(('.pid', '.tmp', '.pyc')) and os.path.relpath(os.path.join(a, f), d) not in skip and os.path.isfile(os.path.join(a, f))]
    return r
py = lambda *a: ['python3', '-I', '-B', *a]
STORE = f'{S4}/t1/ckpt_polished_v2'
exec(open(f'{V}/stages44.py').read())                                          # STAGES: list of dict(name, title, kind, cmds, inputs, outputs, repo, note)
if __name__ == '__main__':
    T0 = time.time(); c0, M41 = verify_all(); print('v3.2, v3.3, v38-v42 verify;', c0['v42']['pins_rehashed'], 'pins of v42; accepted', sorted(c0['v42']['accepted_by_exception']), flush=True)
    man = dict(note=__doc__, v42_manifest=dict(path=rel(V41MAN), sha256=V41MAN_SHA), **{f'v{k}_manifest': M41[f'v{k}_manifest'] for k in (41, 40, 39, 38, 33, 32)}, repo_commit=HEAD, stages=[], checks={f'{k}_manifest_at_start': v for k, v in c0.items()},
               environment=dict(base_env=BASE_ENV, interpreter=sys.executable, flags=['-I', '-B']))
    for i, P in enumerate(M41['stages']):
        P = json.loads(json.dumps(P)); bad = [f['path'] for f in P['inputs'] + P['outputs'] if sha(ab(f['path'])) != f['sha256'] and not accepted(f['path'], f['sha256'])]; assert not bad, (P['stage'], bad)
        P['carried_from_v42'] = dict(manifest=rel(V41MAN), manifest_sha256=V41MAN_SHA, index=i, rerun=False, verified=f"{len(P['inputs'])} inputs + {len(P['outputs'])} outputs re-hashed equal")
        if i in SUPERSEDED: P['superseded_by_v44'] = SUPERSEDED[i]
        man['stages'].append(P)
    NC = len(M41['stages']); print(f'[0-{NC-1}] carried', flush=True)
    for k, s in enumerate(STAGES, start=NC):
        t = time.time(); log = f"{OV}/logs/{s['name']}.log"
        with open(log, 'w') as lf:
            for c in s.get('cmds', []):
                r = subprocess.run(c['cmd'], cwd=c.get('cwd', V), env=dict(BASE_ENV, **c.get('env', {})), stdout=open(c['stdout'], 'w') if c.get('stdout') else lf, stderr=lf); assert r.returncode == 0, (s['name'], c, open(log).read()[-3000:])
        ins = sorted(set(s.get('inputs', []))); outs = sorted(set(s['outputs'])); assert not [p for p in ins + outs if sha(p) == 'MISSING'], [p for p in ins + outs if sha(p) == 'MISSING'][:5]
        man['stages'].append(dict(stage=f"{s['name']}: {s['title']}", kind=s['kind'], cwd='p2/v44', cmd=[c['cmd'] for c in s.get('cmds', [])], env=BASE_ENV, note=s.get('note', ''), inputs=[dict(path=rel(p), sha256=sha(p)) for p in ins],
                                  outputs=[dict(path=rel(p), sha256=sha(p)) for p in outs], repo_inputs=[repo_pin(p, 'record' if s['kind'] == 'files' else 'input') for p in sorted(set(s.get('repo', [])))],
                                  log=dict(path=rel(log), sha256=sha(log), note='timing field'), seconds=round(time.time() - t, 1)))
        print(f"[{k}] {s['name']} ({s['kind']}): {len(ins)} in, {len(outs)} out, {len(s.get('repo', []))} repo ({time.time()-t:.0f}s)", flush=True)
    last = {}
    for P in man['stages']:
        for f in P['inputs']: last.setdefault(f['path'], f['sha256'])
        for f in P['outputs']: last[f['path']] = f['sha256']
    man['reused_v32'] = M41['reused_v32']; man['script_sha256'] = dict(M41['script_sha256'], **{rel(f): sha(f) for f in sorted(glob.glob(f'{V}/*.py') + glob.glob(f'{V}/*.sh'))})
    bad = [q for q, h in list(last.items()) + list(man['script_sha256'].items()) if sha(ab(q)) != h and not accepted(q, h)]; assert not bad, bad
    c1, _ = verify_all(); man['checks'].update({f'{k}_manifest_at_end': v for k, v in c1.items()}); old = {f['path'] for P in M41['stages'] for f in P['inputs'] + P['outputs']}
    ra = [r for P in man['stages'][NC:] for r in P['repo_inputs']]
    man['checks']['pin_counts'] = dict(stage_paths=len(last), reused_v32=len(man['reused_v32']), scripts=len(man['script_sha256']), total=len(last) + len(man['reused_v32']) + len(man['script_sha256']), new_stage_paths=len(set(last) - old),
                                       repo_pins_new=len(ra), repo_pins_untracked=sum(r['git_commit'] is None for r in ra), carried=NC, new=len(man['stages']) - NC, convention='as v42')
    write_atomic(FINAL, man); print('pins', json.dumps(man['checks']['pin_counts'])); print(f"manifest {FINAL} ({len(man['stages'])} stages) sha256 {sha(FINAL)} ({time.time()-T0:.0f}s)")
