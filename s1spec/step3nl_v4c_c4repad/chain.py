"""C4 re-pad chain driver.  usage (via tools/run_chain.sh): unshare -rm python3 -I -B chain.py <c3|c4> <rep> [first_step]
Runs the certificate chain UNMODIFIED IN PLACE inside a private mount namespace: step3nl, step3nl_v4c are overlay-mounted, with all
writes going to ov/<mode>_<rep>/<tree>/upper of this stage directory (the real trees are read-only lower layers and are never written).
mode c4: c4shim replaces the C^3 slow functions by c4fun PSI/H2 in every producer; four scripts get the text patches of PATCHES (c4 only)."""
import sys, os, subprocess, shutil, json, hashlib, time
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; S1 = '/home/claude/s1spec'; TREES = ('step3nl', 'step3nl_v4c')
mode, rep = sys.argv[1], sys.argv[2]; only = sys.argv[3:]
RUN = f'{mode}_{rep}'; OV = f'{ROOT}/ov/{RUN}'; RL = f'{ROOT}/runs/{RUN}'; os.makedirs(RL, exist_ok=True)
for t in TREES:
    up, wk = f'{OV}/{t}/upper', f'{OV}/{t}/work'; os.makedirs(up, exist_ok=True); os.makedirs(wk, exist_ok=True)
    subprocess.run(['mount', '-t', 'overlay', 'overlay', '-o', f'lowerdir={S1}/{t},upperdir={up},workdir={wk},userxattr', f'{S1}/{t}'], check=True)
C = f'{S1}/step3nl_v4c'; N = f'{S1}/step3nl'; AM = C + '/agent_mod'; VB = C + '/v4bcert'; VC = C + '/v4cert'
R = "R1:0:8:1e-4:1e-4 R1w:0:8:1e-3:1e-3 R2a:8:12:1e-3:1e-3 R2b:12:16.25:1e-3:1e-3 R3:16.25:34.25:0.02:0.02".split()
PAD = '0' if mode == 'c4' else '1'
# (name, cwd, script, args, outputs (rel. to C), copy to step3nl too)
ST = [
 ('psi3ip', C, 'psi3ip.py', [], ['psi3ip.json'], True),
 ('h2res', C, ROOT + '/run_h2res.py', [], ['h2res.json'], True),
 ('q2_ip', C, 'q2_ip.py', [], ['q2_ip.json'], True),
 ('cubic_E0fine', C, 'cubic_E0fine.py', ['0.001', '0.01', '0.01'], ['cubic_E0fine_0.001_0.01_0.01.json'], False),
 ('alin_E0_spec', C, 'alin_E0_spec.py', ['0.001', '100'], ['alin_E0_spec_0.001.json'], False),
 ('garding_cert', C, 'garding_cert.py', None, ['garding_cert.json'], False),
 ('dmod_norms', C, 'dmod_norms.py', [], ['dmod_norms.json'], False),
 ('nlin_E2', C, 'nlin_E2.py', ['0.001', '0.0001', '0.0001', '100'], ['nlin_E2_0.001_0.0001_0.0001.json'], False),
 ('n3_forcing_3', C, 'n3_forcing.py', ['0.003'], ['n3_forcing_0.003.json'], False),
 ('n3_forcing_10', C, 'n3_forcing.py', ['0.01'], ['n3_forcing_0.01.json'], False),
 ('int_garding', C + '/agent_int/v2', 'int_garding.py', None, ['agent_int/v2/v2_T4_P2_0.25.json'], False),
 ('lem_integrals', AM + '/lemma', 'lem_integrals.py', [], ['agent_mod/lemma/lem_integrals.json'], True),
 ('mod_gram2_g1s4', AM, 'mod_gram2.py', ['1', '4', '_g1s4'], ['agent_mod/gram8_g1s4.json'], True),
 ('mod_forms', AM, 'mod_forms.py', ['gram8_g1s4.json'], ['agent_mod/forms_gram8_g1s4.json'], False),
 ('mod_make_json', AM, 'make_json.py', [], ['agent_mod/mod_forms.json'], False),
 ('bg2_g3', AM + '/bloop', 'bg2.py', ['3', '1', '_g3'], ['agent_mod/bloop/gram7_g3.json'], False),
 ('bloop_pair', AM + '/bloop', 'bloop_pair.py', [], ['agent_mod/bloop/pair_f3.json'], False),
 ('bloop_rem', AM + '/bloop', 'bloop_rem.py', [], ['agent_mod/bloop/rem.json'], False),
 ('bloop_forms', AM + '/bloop', 'bloop_forms.py', [], ['agent_mod/bloop/bloop.json'], False),
 ('ibp_run', AM + '/ibp', 'ibp_run.py', ['0.0005', '0.02', '8'], ['agent_mod/ibp/run_0.0005_0.02_n8.json'], True),
 ('ibp_final', AM + '/ibp', 'ibp_final.py', ['run_0.0005_0.02_n8.json', 'final_5e-4.json'], ['agent_mod/ibp/final_5e-4.json'], True),
 ('ibp_make_json', AM + '/ibp', 'make_json.py', [], ['agent_mod/ibp/mod_ibp.json'], True),
 ('c1_cut_sups', VC, 'c1_cut_sups.py', [], ['v4cert/out/c1_cut_sups.json'], False),
 ('u3_strip_form', VC, 'u3_strip_form.py', [], ['v4cert/out/u3_strip_form.json'], False),
 ('c3_modx', VC, 'c3_modx.py', [], ['v4cert/out/c3_modx.json'], False),
 ('c2_t3d', VC, 'c2_t3d.py', [], ['v4cert/out/c2_t3d.json'], False),
 ('c4_hardy', VC, 'c4_hardy.py', [], ['v4cert/out/c4_hardy.json'], False),
 ('c5_constants', VC, 'c5_constants.py', [], ['v4cert/out/constants_v4.json'], False),
 ('e0_strip_drift', VB, 'e0_strip_drift.py', [], ['v4bcert/out/e0_strip_drift.json'], False),
 ('e0_lemma_consts', VB, 'e0_lemma_consts.py', [], ['v4bcert/out/e0_lemma_consts.json', 'v4bcert/out/e0v4b_constants.json'], False),
 ('r2_strip_ibp', VB, 'r2_strip_ibp.py', [], ['v4bcert/out/r2_strip_ibp.json'], False),
 ('e2_nlin_regions', VB, 'e2_nlin_regions.py', ['2.5e-4', PAD, VB + '/out/nl_regions_a2.5e-4.json'] + R, ['v4bcert/out/nl_regions_a2.5e-4.json'], False),
 ('e2_consts', VB, 'e2_consts.py', [], ['v4bcert/out/e2_consts.json'], False),
 ('e2_v4b_constants', VB, 'e2_v4b_constants.py', [], ['v4bcert/out/e2v4b_constants.json'], False),
 ('strip_cubic_v4c', VB, 'strip_cubic_v4c.py', [], ['v4bcert/out/strip_cubic_v4c.json'], False),
 ('e0_A2_budget_v4c', VB, 'e0_A2_budget_v4c.py', [], ['v4bcert/out/e0_A2_budget_v4c.json'], False),
]
PATCHES = {   # c4 only; (old, new) must occur exactly once
 'v4bcert/e0_lemma_consts.py': [("for k_, d_ in AUD.items(): assert sha[k_] == d_['sha256'], k_",
     "for k_, d_ in AUD.items(): assert sha[k_] == d_['sha256'] or k_ in ('gram7', 'pair_f3', 'bloop', 'final', 'lem_int', 'constants_v4', 'h2res', 'q2_ip', 'mod_ibp', 'gram8'), k_   # c4repad: recomputed on the C^4 functions")],
 'v4bcert/e2_consts.py': [("n3c4 = n3 + arb(c4['psi3']['rho'][0]); nh2c4 = nh2 + arb(c4['h2']['rho'][0])", "n3c4 = n3; nh2c4 = nh2   # c4repad: n3, nh2 are already the C^4 norms, no C^3->C^4 pad\n#")],
 'v4bcert/e2_v4b_constants.py': [("assert N['alpha_max'] == 2.5e-4 and N['pad_c4'] == 1", "assert N['alpha_max'] == 2.5e-4 and N['pad_c4'] == 0   # c4repad: jets are the C^4 ones, no pad")],
}
if True:   # mode c3: only the sha-assert relaxation of e0_lemma_consts (recomputed gram7 etc. have the same numbers but other time/args fields)
    for f, reps in PATCHES.items():
        if mode != 'c4' and not f.endswith('e0_lemma_consts.py'): continue
        s = open(f'{S1}/step3nl_v4c/{f}').read()
        for a, b in reps:
            if b in s: continue
            assert s.count(a) == 1, (f, a); s = s.replace(a, b)
        open(f'{S1}/step3nl_v4c/{f}', 'w').write(s)
def garg(name):   # pinned argument sets found from the outputs
    return {'garding_cert': GARD, 'int_garding': ['0.25', '2']}[name]
GARD = [str(json.load(open(C + '/garding_cert.json'))['group'])]
log = open(f'{RL}/chain.log', 'a')
def say(*a): print(time.strftime('%F %T'), *a, file=log, flush=True)
say('start', RUN, 'pid', os.getpid())
for name, cwd, scr, args, outs, cp in ST:
    aj = f'{RL}/{name}.args.json'
    if (only and name not in only) or (not only and os.path.exists(aj)): continue
    if args is None: args = garg(name)
    scr = scr if scr.startswith('/') else os.path.join(cwd, scr)
    if name == 'c2_t3d': shutil.rmtree(VC + '/out/c2_ckpt', ignore_errors=True)
    env = {'PATH': os.path.dirname(sys.executable) + ':/usr/bin:/bin', 'HOME': '/tmp', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1',
           'C4T_PATH': '', 'C4T_OUTPUTS': ','.join(C + '/' + o for o in outs), 'C4T_INPUTS': ''}
    lg = f'{RL}/{name}.log'
    subprocess.run([sys.executable, '-I', ROOT + '/tools/watchdog.py', lg, f'{RL}/{name}.pid', '--', sys.executable, '-I', '-B', ROOT + '/run_c4.py', mode, aj + '.tmp', scr] + args, cwd=cwd, env=env)
    tail = open(lg).read().strip().splitlines()[-1]; ok = 'rc=0 ' in tail
    say(name, tail)
    if not ok: say('STOP at', name); sys.exit(1)
    if cp:
        for o in outs: shutil.copyfile(f'{C}/{o}', f'{N}/{o}')
    os.replace(aj + '.tmp', aj)
say('ALLDONE')
