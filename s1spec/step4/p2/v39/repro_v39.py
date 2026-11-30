"""v39 reproduction harness for the certified stages created after FINAL_manifest_v38.json (approved by Micah, Nov 28 2026).
usage: nice -n 19 python3 -I -B repro_v39.py <stage>      (stage names: see SPECS)
For one stage it
  1. builds a fresh scratch copy p2/v39/scratch/<stage>/ of the stage's CODE files only (no outputs).  Where a script hard-codes its own stage
     directory (HERE = ... and 'writes only into HERE/out' asserts), that directory string is replaced by the scratch directory in the copy; the
     replacement count per file is recorded, and every other byte of the copy equals the original (checked: undoing the replacement gives the
     original bytes).  Nothing is written in the proof-tree stage directory.
  2. runs the stage's own commands (as recorded in the argv of the stage's args blocks / its report) in the scratch copy, one process at a
     time, RLIMIT_AS 800 MB where the stage itself ran under ulimit -v 800000, inheriting nice 19 from the driver.
  3. compares every pinned output of the proof-tree stage with the scratch output: both JSON files are loaded; in the scratch one the scratch
     directory string (absolute, and relative to /home/claude) is mapped back to the stage directory and the sha256 of each scratch code copy / scratch output is mapped to the sha256 of
     the original file it reproduces (outputs only after they were themselves found identical); then the two trees are compared leaf by leaf.
     A differing leaf is accepted only if it is a timing field: a key in TIMING_KEYS (or under such a key), or a string under a 'log' key that
     differs only in numbers of the form '<n>.<d>s' / '<n>s' (wall times printed into the log list).  Every accepted difference is listed.
  4. asserts every input sha256 recorded in the args blocks of the proof-tree outputs (absolute paths) equal to the disk now.
Writes p2/out_v39/<stage>/repro.json (no timing: raw scratch hashes and seconds go to stdout = the stage log).  Exit 1 if not reproduced."""
import os, sys, json, hashlib, shutil, subprocess, time, re, resource
H = '/home/claude'; S = f'{H}/s1spec'; V = f'{S}/step4/p2/v39'; OV = f'{S}/step4/p2/out_v39'
PY = sys.executable
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
TIMING_KEYS = {'timing', 'seconds', 'secs', 'runtime_s', 'time_s', 'elapsed', 'elapsed_s', 'wall', 'wall_s', 'maxrss', 'maxrss_MB', 'maxrss_mb'}
ENV0 = {'PATH': f'{os.path.dirname(PY)}:/usr/bin:/bin', 'LC_ALL': 'C.UTF-8', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1'}
L2cmds = lambda u0: [['tools/l2tree.py', '--mode', 'u0'] + a for a in u0] + [['tools/l2tree.py', '--mode', 'export'], ['tools/l2tree.py', '--mode', 'replay']]
SPECS = {
  'v4c_sliver': dict(src=f'{S}/step3nl_v4c_sliver', code=['sliver.py', 'sliver_common.py', 'compare_runs.py', 'run_all.sh'], flags=['-B'], ulimit=False,
       cmds=[['sliver.py', c] for c in ('garding', 'c3', 'n3d', 'res3', 'c2', 'collect')], absargv=True, env={'SLIVER_OUT': '@SCR@/out/run_A'},
       outputs=[f'out/run_A/{f}.json' for f in ('garding', 'c3', 'n3d', 'res3', 'c2', 'sliver_summary')], extra_pins=['out/compare_runs.json', 'out/run_B/sliver_summary.json'],
       mkdirs=['out/run_A']),
  'audit_h4': dict(src=f'{S}/writeup/lean_wp/AUDIT_H4', code=['h4_true.py'], flags=['-I', '-B'], ulimit=True, cmds=[['h4_true.py']], outputs=['h4_true.json']),
  'audit_chi32': dict(src=f'{S}/writeup/lean_wp/AUDIT_chi32', code=['cert_chi32.py'], flags=['-I', '-B'], ulimit=True, cmds=[['cert_chi32.py']], absargv=True,
       outputs=['cert_chi32.json'], extra_pins=['AUDIT_CHI32.md', f'{H}/s1_tight/README.md']),
  'v4c_d1export': dict(src=f'{S}/step3nl_v4c_d1export', code=['d1_export.py', 'd1_replay_v3.py', 'lib/d1_replay_v2.py', 'tools_tagcheck.py', 'tools_margins.py'],
       flags=['-B'], ulimit=True, cmds=[['d1_export.py'], ['d1_replay_v3.py']], checks=[['tools_tagcheck.py'], ['tools_margins.py']],
       outputs=['out/work/d1_tree_v2_reimport.json', 'out/d1_export.json', 'out/d1_tree_v3.json'], mkdirs=['out/work'], extra_pins=['D1EXPORT_REPORT.md']),
  'v4c_d1export_L2': dict(src=f'{S}/step3nl_v4c_d1export_L2', code=['tools/l2tree.py', 'tools/audit_outer_L2.py', 'tools/diag_alloc_float.py', 'tools/tagcheck.py', 'lib/d1_replay_v3.py'],
       flags=['-B'], ulimit=True, cmds=L2cmds([['--ln2', 'd9'], ['--ln2', 'd16']]) + [['tools/audit_outer_L2.py'], ['tools/diag_alloc_float.py']], checks=[['tools/tagcheck.py']],
       outputs=['out/u0/u0_d9.json', 'out/u0/u0_d16.json', 'out/d1_export_L2.json', 'out/d1_tree_L2_v4.json', 'out/audit_outer_L2.json', 'out/diag_alloc_float.json']
               + [f'out/work/base_tree_{m}.json' for m in ('u0_d9', 'u0_d16', 'export_d9', 'replay_d9')], mkdirs=['out/work', 'out/u0'], extra_pins=['D1EXPORT_L2_REPORT.md']),
  'v4c_d1export_L2b': dict(src=f'{S}/step3nl_v4c_d1export_L2b', code=['tools/l2tree.py', 'tools/tagcheck.py', 'lib/d1_replay_v3.py', 'tools/l2tree_pre_L2b.py'],
       flags=['-B'], ulimit=True, cmds=L2cmds([[]]), checks=[['tools/tagcheck.py']],
       outputs=['out/u0/u0_d9.json', 'out/d1_export_L2b.json', 'out/d1_tree_L2b_v5.json'] + [f'out/work/base_tree_{m}_d9.json' for m in ('u0', 'export', 'replay')],
       mkdirs=['out/work', 'out/u0'], extra_pins=['D1EXPORT_L2b_REPORT.md']),
  'v4c_outer2_addendum': dict(src=f'{S}/step3nl_v4c_outer2_addendum', code=['tools/outer2_addendum.py'], flags=['-B'], ulimit=True, cmds=[['tools/outer2_addendum.py']],
       outputs=['out/outer2_addendum.json'], mkdirs=['out'], extra_pins=['ADDENDUM_REPORT.md', 'ERRATUM_LINE.md', 'STEP5_TEXT_FIX.md']),
  'v4c_d1export_L2c': dict(src=f'{S}/step3nl_v4c_d1export_L2c', code=['tools/l2tree.py', 'tools/tagcheck.py', 'lib/d1_replay_v3.py', 'tools/l2tree_pre_L2c.py'],
       flags=['-B'], ulimit=True, cmds=L2cmds([[]]), checks=[['tools/tagcheck.py']],
       outputs=['out/u0/u0_d9.json', 'out/d1_export_L2c.json', 'out/d1_tree_L2c_v6.json'] + [f'out/work/base_tree_{m}_d9.json' for m in ('u0', 'export', 'replay')],
       mkdirs=['out/work', 'out/u0'], extra_pins=['D1EXPORT_L2c_REPORT.md']),
}

def args_inputs(p):
    """absolute input paths with the sha256 recorded in the args block of JSON output p (dict path->sha, path->{sha256}, or list of {path, sha256};
    also args.scripts)"""
    x = json.load(open(p)); a = x.get('args') if isinstance(x, dict) else None; out = {}
    if not isinstance(a, dict): return out
    for key in ('inputs', 'scripts'):
        inp = a.get(key, {})
        if isinstance(inp, list): inp = {d['path']: d['sha256'] for d in inp if isinstance(d, dict) and 'path' in d}
        for k, v in (inp.items() if isinstance(inp, dict) else []):
            if isinstance(v, dict): v = v.get('sha256')
            if isinstance(k, str) and k.startswith('/') and isinstance(v, str) and len(v) == 64: out[k] = v
    return out

def leafdiff(a, b, path, out):
    if type(a) != type(b): out.append((path, a, b)); return
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b: out.append((path + [k], a.get(k, '<absent>'), b.get(k, '<absent>')))
            else: leafdiff(a[k], b[k], path + [k], out)
    elif isinstance(a, list):
        if len(a) != len(b): out.append((path, f'<list len {len(a)}>', f'<list len {len(b)}>')); return
        if a != b and all(isinstance(x, str) for x in a + b) and sorted(a) == sorted(b): out.append((path + ['<sorted path list: order only>'], a, b)); return
        for i, (x, y) in enumerate(zip(a, b)): leafdiff(x, y, path + [i], out)
    elif a != b: out.append((path, a, b))

TNUM = re.compile(r'\b\d+(\.\d+)?s\b')
def timing_ok(path, a, b):
    if path and path[-1] == '<sorted path list: order only>': return True      # a sorted list of path strings: the scratch directory name changes the sort order only
    if any(isinstance(k, str) and k in TIMING_KEYS for k in path): return True
    if any(k == 'log' for k in path) and isinstance(a, str) and isinstance(b, str): return TNUM.sub('<t>s', a) == TNUM.sub('<t>s', b)
    return False

def mask(o, path=()):
    """canonical form with accepted timing leaves masked (for the deterministic normalised hash)"""
    if any(isinstance(k, str) and k in TIMING_KEYS for k in path): return '<timing>'
    if isinstance(o, dict): return {k: mask(v, path + (k,)) for k, v in o.items()}
    if isinstance(o, list): return [mask(v, path + (i,)) for i, v in enumerate(o)]
    if isinstance(o, str) and 'log' in path: return TNUM.sub('<t>s', o)
    return o

def remap(o, subs):
    if isinstance(o, dict): return {remap(k, subs): remap(v, subs) for k, v in o.items()}
    if isinstance(o, list): return [remap(v, subs) for v in o]
    if isinstance(o, str):
        for x, y in subs: o = o.replace(x, y)
    return o

if __name__ == '__main__':
    name = sys.argv[1]; P = SPECS[name]; SRC = P['src']; SCR = f'{V}/scratch/{name}'; OD = f'{OV}/{name}'
    assert SCR.startswith(V + '/scratch/') and OD.startswith(OV + '/')
    if os.path.exists(SCR): shutil.rmtree(SCR)
    os.makedirs(SCR); os.makedirs(OD, exist_ok=True)
    for d in P.get('mkdirs', []): os.makedirs(f'{SCR}/{d}', exist_ok=True)
    copies = []; shamap = {}
    for c in P['code']:
        b = open(f'{SRC}/{c}', 'rb').read(); n = b.count(SRC.encode()); nb = b.replace(SRC.encode(), SCR.encode())
        assert nb.replace(SCR.encode(), SRC.encode()) == b, ('replacement not reversible', c)
        os.makedirs(os.path.dirname(f'{SCR}/{c}'), exist_ok=True); open(f'{SCR}/{c}', 'wb').write(nb); shutil.copymode(f'{SRC}/{c}', f'{SCR}/{c}')
        shamap[hashlib.sha256(nb).hexdigest()] = hashlib.sha256(b).hexdigest()
        copies.append(dict(file=c, sha256_original=hashlib.sha256(b).hexdigest(), replacements_of_stage_dir=n, sha256_copy=hashlib.sha256(nb).hexdigest()))
    env = dict(ENV0, **{k: v.replace('@SCR@', SCR) for k, v in P.get('env', {}).items()})
    def lim():
        if P['ulimit']: resource.setrlimit(resource.RLIMIT_AS, (800 * 1024 * 1024, 800 * 1024 * 1024))
    runs = []
    for c in P['cmds']:
        script = f'{SCR}/{c[0]}' if P.get('absargv') else c[0]
        t0 = time.time()
        r = subprocess.run([PY] + P['flags'] + [script] + c[1:], cwd=SCR, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, preexec_fn=lim)
        txt = r.stdout.decode(errors='replace')
        print(f'--- {c}: rc {r.returncode} ({time.time() - t0:.1f}s)\n' + txt[-4000:], flush=True)
        runs.append(dict(cmd=['python3'] + P['flags'] + [c[0]] + c[1:], rc=r.returncode))
        if r.returncode != 0:
            json.dump(dict(stage=name, reproduced=False, failed_cmd=c, rc=r.returncode, tail=txt[-3000:]), open(OD + '/repro.json', 'w'), indent=1); sys.exit(1)
    checks = []
    for c in P.get('checks', []):                        # read-only check tools of the stage, run as they are (original file) on the ORIGINAL outputs
        t0 = time.time(); r = subprocess.run([PY] + P['flags'] + [f'{SRC}/{c[0]}'] + c[1:], cwd=SCR, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, preexec_fn=lim)
        txt = r.stdout.decode(errors='replace'); print(f'--- check {c} (original script, original outputs): rc {r.returncode} ({time.time() - t0:.1f}s)\n' + txt[-1500:], flush=True)
        checks.append(dict(cmd=['python3'] + P['flags'] + [os.path.relpath(f'{SRC}/{c[0]}', H)] + c[1:], rc=r.returncode, last_line=txt.strip().split('\n')[-1] if txt.strip() else ''))
    subs = [(SCR, SRC), (os.path.relpath(SCR, H), os.path.relpath(SRC, H)), (os.path.relpath(SCR, S), os.path.relpath(SRC, S))]   # absolute, then relative to /home/claude and to s1spec (cert_tag file=...)
    files = []; allok = True
    for o in P['outputs']:
        po, ps = f'{SRC}/{o}', f'{SCR}/{o}'
        if not os.path.exists(ps): files.append(dict(file=o, identical_apart_from_timing=False, error='scratch output missing')); allok = False; continue
        A = json.load(open(po)); B = remap(json.load(open(ps)), subs + list(shamap.items()))
        d = []; leafdiff(A, B, [], d)
        acc = [x for x in d if timing_ok(*x)]; bad = [x for x in d if not timing_ok(*x)]
        ok = not bad; allok &= ok
        nh = hashlib.sha256(json.dumps(mask(A), sort_keys=True).encode()).hexdigest()
        if ok: shamap[sha(ps)] = sha(po)
        print(f'{o}: {"REPRODUCED" if ok else "DIFFER"}; scratch raw sha {sha(ps)}; accepted timing leaves {len(acc)}; other {len(bad)}', flush=True)
        for x in bad[:20]: print('   DIFF', json.dumps([x[0], str(x[1])[:200], str(x[2])[:200]]))
        print('   accepted (timing / sort order):', sorted({'/'.join(str(k) for k in x[0]) for x in acc}), flush=True)   # log only: which timing leaves differ depends on the run
        files.append(dict(file=o, sha256=sha(po), identical_apart_from_timing=ok, sha256_normalised_masked=nh,
                          other_differences=[['/'.join(str(k) for k in x[0]), str(x[1])[:300], str(x[2])[:300]] for x in bad[:50]]))
    ins = {}
    for o in P['outputs']:
        for q, h in args_inputs(f'{SRC}/{o}').items():
            ins.setdefault(q, set()).add(h)
    inp = []; inok = True
    for q in sorted(ins):
        hs = sorted(ins[q]); now = sha(q); own_out = q.startswith(SRC + '/') and os.path.relpath(q, SRC) in P['outputs']
        ok = len(hs) == 1 and hs[0] == now
        if not ok and not own_out: inok = False
        inp.append(dict(path=q, sha256_recorded=hs, sha256_now=now, ok=ok, own_output=own_out))
    res = dict(stage=name, src=SRC, scratch=SCR, copies=copies, commands=runs, checks_on_original=checks, outputs=files, inputs_from_args=inp,
               inputs_all_match=inok, reproduced=allok and inok and all(c['rc'] == 0 for c in checks), timing_keys=sorted(TIMING_KEYS), log_time_regex=TNUM.pattern)
    tmp = OD + '/repro.json.tmp'; json.dump(res, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, OD + '/repro.json')
    print('STAGE', name, 'REPRODUCED' if res['reproduced'] else 'NOT REPRODUCED', '(inputs match: %s)' % inok)
    sys.exit(0 if res['reproduced'] else 1)
