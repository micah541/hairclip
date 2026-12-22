"""stage driver: python3 -I -B stages.py <stage> <mode c3|c4> <rep>   -- sets up runs/<stage>/<mode>_<rep>/, copies the producer
script (and its relative-path inputs) there, runs it under the watchdog (nice 19, RSS <= 800 MB), sequentially.  Never writes
outside /home/claude/s1spec/step3nl_v4c_c4transfer."""
import sys, os, shutil, subprocess, json
ROOT = '/home/claude/s1spec/step3nl_v4c_c4transfer'; V4C = '/home/claude/s1spec/step3nl_v4c'
AM = V4C + '/agent_mod'
S = {
 'cubic_E0fine': dict(src=V4C + '/cubic_E0fine.py', args=['0.001', '0.01', '0.01'], out=['cubic_E0fine_0.001_0.01_0.01.json'],
                      ref={'cubic_E0fine_0.001_0.01_0.01.json': V4C + '/cubic_E0fine_0.001_0.01_0.01.json'}),
 'alin_E0_spec': dict(src=V4C + '/alin_E0_spec.py', args=['0.001', '100'], out=['alin_E0_spec_0.001.json'],
                      ref={'alin_E0_spec_0.001.json': V4C + '/alin_E0_spec_0.001.json'}),
 'psi3ip': dict(src=V4C + '/psi3ip.py', args=[], out=['psi3ip.json'], ref={'psi3ip.json': V4C + '/psi3ip.json'}),
 'e0_strip_drift': dict(src=V4C + '/v4bcert/e0_strip_drift.py', args=[], out=['e0_strip_drift.json'], path=[V4C + '/v4bcert'],
                        copy={'tc_weighted.pkl': V4C + '/v4bcert/out/tc_weighted.pkl'}, v4bout=True,
                        ref={'e0_strip_drift.json': V4C + '/v4bcert/out/e0_strip_drift.json'}),
 'lem_integrals': dict(src=AM + '/lemma/lem_integrals.py', args=[], out=['lem_integrals.json'], copy={'outA5.txt': AM + '/lemma/outA5.txt'},
                       ref={'lem_integrals.json': AM + '/lemma/lem_integrals.json'}),
 'mod_gram2_g1s4': dict(src=AM + '/mod_gram2.py', args=['1', '4', '_g1s4'], out=['gram8_g1s4.json'], path=[AM],
                        ref={'gram8_g1s4.json': AM + '/gram8_g1s4.json'}),
 'bg2_g3': dict(src=AM + '/bloop/bg2.py', args=['3', '1', '_g3'], out=['gram7_g3.json'], ref={'gram7_g3.json': AM + '/bloop/gram7_g3.json'}),
 'bloop_pair': dict(src=AM + '/bloop/bloop_pair.py', args=[], out=['pair_f3.json'], path=[AM + '/bloop'],
                    ref={'pair_f3.json': AM + '/bloop/pair_f3.json'}),
 'bloop_rem': dict(src=AM + '/bloop/bloop_rem.py', args=[], out=['rem.json'], ref={'rem.json': AM + '/bloop/rem.json'}),
 # post-processor (no jets): bloop.json from gram7_g3 + pair_f3 + rem of the SAME mode/rep
 'bloop_forms': dict(src=AM + '/bloop/bloop_forms.py', args=[], out=['bloop.json'], path=[AM],
                     dep={'gram7_g3.json': 'bg2_g3', 'pair_f3.json': 'bloop_pair', 'rem.json': 'bloop_rem'},
                     ref={'bloop.json': AM + '/bloop/bloop.json'}),
}
def main(stage, mode, rep):
    c = S[stage]; rd = os.path.join(ROOT, 'runs', stage, f'{mode}_{rep}')
    if os.path.exists(rd): shutil.rmtree(rd)
    os.makedirs(rd)
    scr = os.path.join(rd, os.path.basename(c['src'])); shutil.copy2(c['src'], scr)
    ins = []
    for dst, src in c.get('copy', {}).items(): shutil.copy2(src, os.path.join(rd, dst)); ins.append(dst)
    for dst, st in c.get('dep', {}).items():
        shutil.copy2(os.path.join(ROOT, 'runs', st, f'{mode}_{rep}', dst), os.path.join(rd, dst)); ins.append(dst)
    env = {'PATH': os.path.dirname(sys.executable) + ':/usr/bin:/bin', 'HOME': os.environ.get('HOME', '/tmp'), 'PYTHONHASHSEED': '0',
           'C4T_PATH': ':'.join(c.get('path', [])), 'C4T_OUTPUTS': ','.join(c['out']), 'C4T_INPUTS': ','.join(ins)}
    if c.get('v4bout'): env['V4BOUT'] = rd
    cmd = [sys.executable, '-I', '-B', os.path.join(ROOT, 'run_c4.py'), mode, os.path.join(rd, 'args.json'), scr] + c['args']
    log = os.path.join(rd, 'run.log')
    subprocess.run([sys.executable, '-I', os.path.join(ROOT, 'tools', 'watchdog.py'), log, os.path.join(rd, 'pid'), '--'] + cmd, cwd=rd, env=env, check=True)
    tail = open(log).read().strip().splitlines()[-1]; print(stage, mode, rep, tail, flush=True)
    return 'rc=0 ' in tail
if __name__ == '__main__':
    ok = main(sys.argv[1], sys.argv[2], sys.argv[3]); sys.exit(0 if ok else 1)
