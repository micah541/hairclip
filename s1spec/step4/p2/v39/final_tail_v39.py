"""v39 driver: step-4 manifest stage that pins the certified stages created after FINAL_manifest_v38.json (approved by Micah, Nov 28 2026).
Writes p2/out_v39/FINAL_manifest_v39.json (atomically).  New file; every v38 file (driver, scripts, exception record, out_v38/) is read only.
At the start and at the end:
  - the closed v3.2 manifest (e01cb4da...) and the v3.3 manifest (8bc47e83...) are verified by the v38 driver's own functions verify_v32 / verify_v33
    (imported read-only from p2/v38/final_tail_v38.py): verify_v32 accepts a mismatch only through p2/v33/EXCEPTION_v32_*.json (the B8 incident,
    s1_tight/consistency/check_outA5.json); verify_v33 accepts only the documented F34 circular pin of constants_needed_v34.json (V33_KNOWN);
  - every pin of FINAL_manifest_v38.json (be909bbf..., asserted) is re-hashed: stage inputs/outputs at their last write, reused_v32, script_sha256,
    and the stage logs (timing files, reported separately).  A mismatch is accepted only by the same two rules (v32 exception record, V33_KNOWN).
Stages:
  0-28  CARRIED from FINAL_manifest_v38.json by hash (record copied; every input/output sha256 re-checked against the disk; not rerun);
  29    v4c runs pins with the v38 exception record EXCEPTION_v4c_PA_reg_e2v4b.json (v39 copy of verify_v4c_runs_with_exceptions.py, output path only);
  30-37 new certified stages, each reproduced by repro_v39.py in a fresh scratch copy p2/v39/scratch/<stage>/ and compared with the proof-tree
        outputs (identical apart from timing; rules in repro_v39.py); pinned: the proof-tree outputs, the stage code, every input recorded in the
        args blocks of those outputs (each asserted equal to the disk; this pins the 5 helper modules of v4c_sliver and the unpinned inputs listed in
        D1EXPORT_REPORT.md section 4), the stage reports, and out_v39/<stage>/repro.json:
        30 v4c_sliver, 31 audit_h4, 32 audit_chi32, 33 v4c_d1export, 34 v4c_d1export_L2, 35 v4c_d1export_L2b, 36 v4c_outer2_addendum, 37 v4c_d1export_L2c.
A stage that does not reproduce stops the driver (it is then not pinned).
usage: nice -n 19 python3 -I -B final_tail_v39.py [--final PATH]"""
import os, sys, json, hashlib, subprocess, time, glob, importlib.util
H = '/home/claude'; S4 = f'{H}/s1spec/step4'; P2 = f'{S4}/p2'; V = f'{P2}/v39'; OV = f'{P2}/out_v39'; V38 = f'{P2}/v38'; OV38 = f'{P2}/out_v38'
V38MAN = f'{OV38}/FINAL_manifest_v38.json'; V38MAN_SHA = 'be909bbf42543ab017bb9c81ba58227c80fc4f010cc1b50a66a515b848f90418'
FINAL = sys.argv[sys.argv.index('--final') + 1] if '--final' in sys.argv else f'{OV}/FINAL_manifest_v39.json'
assert FINAL.startswith(OV + '/')
os.makedirs(f'{OV}/logs', exist_ok=True)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
ab = lambda p: p if p.startswith('/') else os.path.join(S4, p)
rel = lambda p: os.path.relpath(p, S4) if p.startswith(S4 + '/') else p
def write_atomic(path, obj):
    tmp = path + '.tmp'
    with open(tmp, 'w') as fh:
        json.dump(obj, fh, indent=1); fh.flush(); os.fsync(fh.fileno())
    os.replace(tmp, path)
# --- the v38 driver's verification functions (read only; its import has no side effect beyond makedirs(exist_ok) of existing out_v38 dirs)
_argv = sys.argv; sys.argv = [f'{V38}/final_tail_v38.py']
_spec = importlib.util.spec_from_file_location('final_tail_v38', f'{V38}/final_tail_v38.py'); D38 = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(D38)
sys.argv = _argv
sys.path.insert(0, V); import repro_v39 as RP

def accepted(q, h):
    """the two documented rules of v38: a v32 exception record (B8), or the v33 F34 circular pin"""
    exc = D38.exceptions()
    if q in exc and sha(exc[q]['abs_path']) == exc[q]['current_sha256'] and h == exc[q]['pinned_sha256']: return 'EXCEPTION_v32 ' + exc[q]['record']
    if D38._known_ok(ab(q), h): return 'V33_KNOWN (F34 circular pin)'
    return None
def verify_v38():
    m = json.load(open(V38MAN)); last = {}
    for P in m['stages']:
        for f in P['inputs']: last.setdefault(f['path'], f['sha256'])
        for f in P['outputs']: last[f['path']] = f['sha256']
    groups = dict(stage_paths=last, reused_v32=dict(m['reused_v32']), script_sha256=m['script_sha256'],
                  logs={P['log']['path']: P['log']['sha256'] for P in m['stages'] if isinstance(P.get('log'), dict)})
    res = dict(manifest=rel(V38MAN), manifest_sha256=sha(V38MAN), manifest_sha256_expected=V38MAN_SHA, stages=len(m['stages']))
    ok = sha(V38MAN) == V38MAN_SHA; accd = {}; other = {}
    for g, d in groups.items():
        bad = {q: h for q, h in d.items() if sha(ab(q)) != h}
        for q, h in bad.items():
            a = accepted(q, h)
            if a: accd[q] = dict(group=g, pinned_sha256=h, current_sha256=sha(ab(q)), accepted_by=a)
            else: other[q] = dict(group=g, pinned_sha256=h, current_sha256=sha(ab(q)))
        res[g] = len(d)
    res['pins_rehashed'] = sum(len(d) for g, d in groups.items() if g != 'logs'); res['logs_rehashed'] = len(groups['logs'])
    res.update(accepted_by_exception=accd, other_mismatches=other, ok=ok and not other)
    return res, m

NEW = ['v4c_sliver', 'audit_h4', 'audit_chi32', 'v4c_d1export', 'v4c_d1export_L2', 'v4c_d1export_L2b', 'v4c_outer2_addendum', 'v4c_d1export_L2c']
TITLE = dict(v4c_sliver='V-1 sliver stage on fin13v4c: slivers at x0 = 10.25, 16.25, 26, 34.25 certified with right-hand parameters (step3nl_v4c_sliver)',
             audit_h4='(H4) for the TRUE hand-off curve on y in [14, 700] from pinned v38 data (writeup/lean_wp/AUDIT_H4/h4_true.py)',
             audit_chi32='chi_32 boundary audit: true cutoff ends, sliver bounds, W strip bound (writeup/lean_wp/AUDIT_chi32/cert_chi32.py)',
             v4c_d1export='d1_export: 77 certified Num fields of the Lean (D1) tree, levels 0/1, + replay v3 (step3nl_v4c_d1export)',
             v4c_d1export_L2='d1_export_L2: U0 gate (d9, d16), 67 level-2 fields, replay v4, outer_L2 audit, alloc float diagnosis (step3nl_v4c_d1export_L2)',
             v4c_d1export_L2b='d1_export_L2b: F3 [250,350] re-export with the side-b weight rise (R_L2S F-2), replay v5 (step3nl_v4c_d1export_L2b)',
             v4c_outer2_addendum='outer level-2 addendum: kappa^o_2k with the 4^p factor and T5 as sup of sum, certified <= pinned and <= SAlit (step3nl_v4c_outer2_addendum)',
             v4c_d1export_L2c='d1_export_L2c: level-2 export on L2b + addendum (ROUTE_OUT2 parameters), replay v6 (step3nl_v4c_d1export_L2c)')
BASE_ENV = {'PATH': f'{os.path.dirname(sys.executable)}:/usr/bin:/bin', 'LC_ALL': 'C.UTF-8', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1'}

def run(cmd, log):
    t0 = time.time()
    with open(log, 'w') as lf:
        r = subprocess.run([sys.executable, '-I', '-B'] + cmd, cwd=V, env=BASE_ENV, stdout=lf, stderr=subprocess.STDOUT)
    return r.returncode, round(time.time() - t0, 1)

if __name__ == '__main__':
    T0 = time.time()
    v32_start, _, _ = D38.verify_v32(); assert v32_start['ok'], v32_start['other_mismatches']
    v33_start, _ = D38.verify_v33(); assert v33_start['ok'], v33_start['other_mismatches'][:20]
    v38_start, M38 = verify_v38(); assert v38_start['ok'], v38_start['other_mismatches']
    print(f"v3.2 ok (accepted by exception: {sorted(v32_start['accepted_by_exception'])}); v3.3 ok (known: {sorted(v33_start['known_documented'])}); "
          f"v38 ok: {v38_start['pins_rehashed']} pins + {v38_start['logs_rehashed']} logs re-hashed, accepted {sorted(v38_start['accepted_by_exception'])}", flush=True)
    man = dict(note=__doc__, v38_manifest=dict(path=rel(V38MAN), sha256=v38_start['manifest_sha256']), v33_manifest=M38['v33_manifest'], v32_manifest=M38['v32_manifest'],
               stages=[], checks=dict(v32_manifest_at_start=v32_start, v33_manifest_at_start=v33_start, v38_manifest_at_start=v38_start),
               environment=dict(base_env=BASE_ENV, interpreter=sys.executable, flags=['-I', '-B'], repro_env=RP.ENV0,
                                note='children get base_env only; repro_v39.py gives each stage command ENV0 + the stage env (SLIVER_OUT for v4c_sliver), '
                                     'RLIMIT_AS 800 MB where the stage ran under ulimit -v 800000; nice 19 is inherited from the driver'))
    for i, P in enumerate(M38['stages']):                                   # carried by hash
        P = json.loads(json.dumps(P)); bad = [f['path'] for f in P['inputs'] + P['outputs'] if sha(ab(f['path'])) != f['sha256'] and not accepted(f['path'], f['sha256'])]
        assert not bad, ('carried stage: hash mismatch', P['stage'], bad)
        P['carried_from_v38'] = dict(manifest=rel(V38MAN), manifest_sha256=V38MAN_SHA, index=i, rerun=False,
                                     verified=f"{len(P['inputs'])} inputs + {len(P['outputs'])} outputs re-hashed equal")
        man['stages'].append(P)
    print(f"[0-{len(M38['stages']) - 1}] carried from v38 by hash", flush=True)
    # 29: v4c runs pins with the v38 exception record
    log = f'{OV}/logs/v4c_runs_pins_v39.log'; out = f'{OV}/v4c_runs_pins_v39.json'
    if os.path.exists(out): os.remove(out)
    rc, secs = run(['verify_v4c_runs_with_exceptions_v39.py'], log); assert rc == 0, open(log).read()[-3000:]
    vr = json.load(open(out)); assert vr['all_ok']
    ins = [f'{V}/verify_v4c_runs_with_exceptions_v39.py', f'{V38}/verify_v4c_runs_with_exceptions.py', f'{V38}/EXCEPTION_v4c_PA_reg_e2v4b.json'] + sorted(vr['args']['inputs'])
    ins = list(dict.fromkeys(ins))
    for q, h in vr['args']['inputs'].items(): assert sha(q) == h
    man['stages'].append(dict(stage='verifier fin13v4c runs: runs/P pins; runs/P_A, runs/reg_fin13v4b with p2/v38/EXCEPTION_v4c_PA_reg_e2v4b.json, not pinned (verify_v4c_runs_with_exceptions_v39.py)',
                              cwd=rel(V), cmd=['python3', '-I', '-B', 'verify_v4c_runs_with_exceptions_v39.py'], env={}, env_child=BASE_ENV,
                              inputs=[dict(path=rel(q), sha256=sha(q)) for q in ins], outputs=[dict(path=rel(out), sha256=sha(out))],
                              log=dict(path=rel(log), sha256=sha(log), note='timing field'), seconds=secs))
    print(f'[29] v4c runs pins with exception: ok ({secs}s)', flush=True)
    # 30-37: new certified stages
    for k, name in enumerate(NEW, start=30):
        Sp = RP.SPECS[name]; SRC = Sp['src']; log = f'{OV}/logs/{name}.log'; rj = f'{OV}/{name}/repro.json'
        if os.path.exists(rj): os.remove(rj)
        rc, secs = run(['repro_v39.py', name], log)
        R = json.load(open(rj)) if os.path.exists(rj) else {}
        print(f"[{k}] {name}: rc {rc}, reproduced {R.get('reproduced')} ({secs}s)", flush=True)
        assert rc == 0 and R.get('reproduced') is True, ('stage does not reproduce: NOT pinned', name, open(log).read()[-3000:])
        declared = [f'{V}/repro_v39.py'] + [f'{SRC}/{c}' for c in Sp['code']] + [p if p.startswith('/') else f'{SRC}/{p}' for p in Sp.get('extra_pins', [])]
        ins = [dict(path=rel(q), sha256=sha(q)) for q in declared]
        outs = [f'{SRC}/{o}' for o in Sp['outputs']]
        for i in R['inputs_from_args']:
            if i['own_output']: continue
            assert i['ok'] and sha(i['path']) == i['sha256_now'], i
            if i['path'] in declared or i['path'] in outs: continue
            ins.append(dict(path=rel(i['path']), sha256=i['sha256_now'], from_args=True))
        assert all(i['sha256'] != 'MISSING' for i in ins), [i['path'] for i in ins if i['sha256'] == 'MISSING']
        o2 = [dict(path=rel(p), sha256=sha(p), reproduced_in_scratch=True) for p in outs] + [dict(path=rel(rj), sha256=sha(rj))]
        assert [o['sha256'] for o in R['outputs']] == [o['sha256'] for o in o2[:-1]]
        man['stages'].append(dict(stage=f'{name}: {TITLE[name]}', cwd=rel(V), cmd=['python3', '-I', '-B', 'repro_v39.py', name], env={}, env_child=BASE_ENV,
                                  stage_dir=SRC, stage_commands=R['commands'], stage_checks_on_original=R['checks_on_original'], code_copies=R['copies'],
                                  inputs=ins, outputs=o2, log=dict(path=rel(log), sha256=sha(log), note='timing field (wall times, raw scratch hashes)'), seconds=secs))
        write_atomic(FINAL[:-5] + '.partial.json', man)
    # results
    J = lambda p: json.load(open(p))
    res = {}
    sv = J(f'{H}/s1spec/step3nl_v4c_sliver/out/run_A/sliver_summary.json'); cr = J(f'{H}/s1spec/step3nl_v4c_sliver/out/compare_runs.json')
    res['v4c_sliver'] = dict(n_needed=sv['n_needed'], n_needed_fail=sv['n_needed_fail'], min_margin_needed=sv['min_margin_needed'], n_info_fail=sv['n_info_fail'],
                             original_double_run_identical=cr['all_identical'], ok=sv['all_needed_ok'] and sv['n_needed_fail'] == 0 and cr['all_identical'])
    h4 = J(f'{H}/s1spec/writeup/lean_wp/AUDIT_H4/h4_true.json'); res['audit_h4'] = dict(true=h4['true'], ok=h4['ok'])
    c32 = J(f'{H}/s1spec/writeup/lean_wp/AUDIT_chi32/cert_chi32.json')
    res['audit_chi32'] = dict(x0=c32['x0_true_left_end'], x1=c32['x1_true_right_end'], W_le_W3125=c32['W_le_W3125_arb_on_x_ge_31p249'], ok=True, note='the script asserts its claims; rc 0')
    for n, f, nf in (('v4c_d1export', 'step3nl_v4c_d1export/out/d1_export.json', 77), ('v4c_d1export_L2', 'step3nl_v4c_d1export_L2/out/d1_export_L2.json', 67),
                     ('v4c_d1export_L2b', 'step3nl_v4c_d1export_L2b/out/d1_export_L2b.json', 67), ('v4c_d1export_L2c', 'step3nl_v4c_d1export_L2c/out/d1_export_L2c.json', 68)):
        x = J(f'{H}/s1spec/{f}'); res[n] = dict(n_fields=len(x['fields']), sha256=sha(f'{H}/s1spec/{f}'), ok=len(x['fields']) == nf)
    ad = J(f'{H}/s1spec/step3nl_v4c_outer2_addendum/out/outer2_addendum.json'); res['v4c_outer2_addendum'] = dict(certificate=ad['certificate'], ok=ad['all_ok'])
    res['v4c_runs_pins'] = dict(n_checks=len(vr['checks']), ok=vr['all_ok'])
    for n in NEW: res[n]['reproduced_in_scratch'] = True
    man['results'] = res; man['checks']['all_items_ok'] = all(v['ok'] for v in res.values()); assert man['checks']['all_items_ok'], {k: v['ok'] for k, v in res.items()}
    # final re-hash of everything this manifest pins
    last = {}; seen = {}
    for P in man['stages']:
        for f in P['inputs']: last.setdefault(f['path'], f['sha256']); seen.setdefault(f['path'], set()).add(f['sha256'])
        for f in P['outputs']: last[f['path']] = f['sha256']
    last38 = {}
    for P in M38['stages']:
        for f in P['inputs'] + P['outputs']: last38.setdefault(f['path'], set()).add(f['sha256'])
    new_seen = {}
    for P in man['stages'][len(M38['stages']):]:
        for f in P['inputs'] + P['outputs']: new_seen.setdefault(f['path'], set()).add(f['sha256'])
    two = sorted(p for p, v in new_seen.items() if len(v) > 1)
    man['checks']['new_paths_with_two_versions'] = two; assert not two, two
    clash = sorted(p for p, v in new_seen.items() if p in last38 and not v <= last38[p])
    man['checks']['new_vs_v38_different_sha'] = clash; assert not clash, clash
    man['reused_v32'] = M38['reused_v32']
    man['script_sha256'] = dict(M38['script_sha256'], **{rel(f): sha(f) for f in sorted(glob.glob(f'{V}/*.py'))})
    bad = [q for q, h in last.items() if sha(ab(q)) != h and not accepted(q, h)]; assert not bad, bad
    bad = [q for q, h in man['script_sha256'].items() if sha(ab(q)) != h]; assert not bad, bad
    v32_end, _, _ = D38.verify_v32(); assert v32_end['ok']
    v33_end, _ = D38.verify_v33(); assert v33_end['ok']
    v38_end, _ = verify_v38(); assert v38_end['ok']
    man['checks'].update(v32_manifest_at_end=v32_end, v33_manifest_at_end=v33_end, v38_manifest_at_end=v38_end)
    newp = set(new_seen)
    man['checks']['pin_counts'] = dict(stage_paths=len(last), reused_v32=len(man['reused_v32']), scripts=len(man['script_sha256']),
                                       total=len(last) + len(man['reused_v32']) + len(man['script_sha256']),
                                       convention='stage paths at last write + reused_v32 + script_sha256 (v38 hashes_verified_at_end convention: 629 + 262 + 55 = 946)',
                                       new_stage_paths=len(newp), new_stage_paths_not_pinned_by_v38=len(newp - set(last38) - set(dict(M38['reused_v32'])) - set(M38['script_sha256'])),
                                       carried_stages=len(M38['stages']), new_stages=len(man['stages']) - len(M38['stages']))
    write_atomic(FINAL, man)
    if os.path.exists(FINAL[:-5] + '.partial.json'): os.remove(FINAL[:-5] + '.partial.json')
    print('results:', json.dumps({k: v.get('ok') for k, v in res.items()}))
    print('pin counts:', json.dumps(man['checks']['pin_counts']))
    print(f'manifest: {FINAL} ({len(man["stages"])} stages) sha256 {sha(FINAL)}  ({time.time() - T0:.0f}s)')
