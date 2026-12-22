"""ns42.py: private overlay for reruns with the stored tip knots.  Must run as: unshare -rm python3 -I <driver>.  setup(tag, knots) overlay-mounts step4, writeup/lean_wp, writeup/lemmaU
and the listed step-3 directories (all writes go to SCR/ov_<tag>/<name>/up) and, if knots, bind-mounts v42/rep_knots.py over t1/rep.py inside the namespace.  No script is edited.
go() runs one stage with a clean environment, nice 19 (inherited), and an RSS watchdog (800 MB over the process tree)."""
import os, sys, json, subprocess, shutil, hashlib, time
S = '/home/claude/s1spec'; S4 = S + '/step4'; P2 = S4 + '/p2'; V = P2 + '/v42'; OV = P2 + '/out_v42'; SC = '/tmp/claude-1000/s/232534144914/scratchpad'
DIRS = dict(step4=S4, lw=S + '/writeup/lean_wp', lu=S + '/writeup/lemmaU', prem=S + '/step3nl_v4c_premises')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else 'MISSING'
real = lambda p: p if os.path.isabs(p) else os.path.normpath(f'{S4}/{p}')
class NS:
    def __init__(s, tag, knots=True, keep=False):
        s.tag, s.scr, s.rows, s.k = tag, f'{SC}/ov42_{tag}', [], 0
        if not keep: shutil.rmtree(s.scr, ignore_errors=True)
        for n, d in DIRS.items():
            os.makedirs(f'{s.scr}/{n}/up', exist_ok=True); shutil.rmtree(f'{s.scr}/{n}/wk', ignore_errors=True); os.makedirs(f'{s.scr}/{n}/wk')
            subprocess.run(['mount', '-t', 'overlay', 'overlay', '-o', f'lowerdir={d},upperdir={s.scr}/{n}/up,workdir={s.scr}/{n}/wk,userxattr', d], check=True)
        open(V + '/mesh_use.log', 'a').close()
        if knots: subprocess.run(['mount', '--bind', V + '/rep_knots.py', S4 + '/t1/rep.py'], check=True); assert sha(S4 + '/t1/rep.py') == sha(V + '/rep_knots.py')
        os.makedirs(f'{s.scr}/logs', exist_ok=True); s.knots = knots
    def go(s, name, cmd, cwd, env=None, ok=(0,)):
        s.k += 1; t = time.time(); lg = f'{s.scr}/logs/{s.k:03d}.log'
        e = dict(PATH='/home/micahw/venv/bin:/usr/local/bin:/usr/bin:/bin', HOME='/home/micahw', LANG='C.UTF-8', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', V42_STAGE=name.replace(' ', '_')[:60], **{a: b for a, b in (env or {}).items() if a not in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')})
        n0 = len(open(V + '/mesh_use.log').readlines()); p = subprocess.Popen(cmd, cwd=cwd, env=e, stdout=open(lg, 'w'), stderr=subprocess.STDOUT); mx = 0
        while p.poll() is None:
            r = 0; todo = [p.pid]
            while todo:
                q = todo.pop()
                try:
                    r += int([l for l in open(f'/proc/{q}/status') if l.startswith('VmRSS')][0].split()[1]); todo += [int(c) for c in open(f'/proc/{q}/task/{q}/children').read().split()]
                except Exception: pass
            mx = max(mx, r)
            if r > 800000: subprocess.run(['kill', '-9', str(p.pid)]); print('KILLED: RSS', r, flush=True)
            time.sleep(0.3 if time.time() - t > 2 else 0.05)
        tail = (open(lg).read().strip().split('\n') or [''])[-1][:300]; u = len(open(V + '/mesh_use.log').readlines()) - n0
        s.rows.append(dict(stage=name, cmd=cmd, cwd=cwd, env=env, rc=p.returncode, log=f'{s.k:03d}.log', loads_store=u, last=tail, seconds=round(time.time() - t, 1), maxrss_kB=mx))
        print(s.k, 'rc', p.returncode, name[:90], f'({time.time()-t:.0f}s, {mx//1024} MB, mesh loads {u}) | {tail[:150]}', flush=True); json.dump(s.rows, open(f'{s.scr}/rows.json', 'w'), indent=1); return p.returncode
    def collect(s):
        shutil.rmtree(f'{s.scr}/res', ignore_errors=True)
        for n in DIRS:
            for r, _, fs in os.walk(f'{s.scr}/{n}/up'):
                if '__pycache__' in r: continue
                for f in fs:
                    p = os.path.join(r, f); rel = os.path.relpath(p, f'{s.scr}/{n}/up')
                    if os.path.islink(p) or not os.path.isfile(p) or rel.endswith('t1/rep.py'): continue
                    q = f'{s.scr}/res/{n}/{rel}'; os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(p, q)
        print('done', s.tag, flush=True)
