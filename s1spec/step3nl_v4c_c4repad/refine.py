"""Finer-subdivision runs of three interval-sup producers on the C^4 functions (sharper upper bounds of the SAME quantities; no constant is changed):
cubic_E0fine (GROUP 100 -> G, chunks N 50 -> N), alin_E0_spec (same), v4bcert/e0_strip_drift (GROUP 10 -> G2, NB 50 -> N).
If the refined certified sup is <= the current Lean literal, the literal is TRUE for the C^4 functions.   usage: refine.py c4|c3 G N G2"""
import sys, os, subprocess
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; T = '/home/claude/s1spec/step3nl_v4c'
mode, G, N, G2 = sys.argv[1:5]; D = f'{ROOT}/refine/{mode}_{G}_{N}_{G2}'; os.makedirs(D, exist_ok=True)
def rep(s, a, b): assert s.count(a) == 1, (a, s.count(a)); return s.replace(a, b)
J = []
s = rep(open(T + '/cubic_E0fine.py').read(), '    N = 50\n', f'    N = {N}\n'); open(D + '/cubic_E0fine.py', 'w').write(s); J.append(('cubic_E0fine.py', ['0.001', '0.01', '0.01', G], 'cubic_E0fine_0.001_0.01_0.01.json'))
s = rep(open(T + '/alin_E0_spec.py').read(), '    N = 50\n', f'    N = {N}\n'); open(D + '/alin_E0_spec.py', 'w').write(s); J.append(('alin_E0_spec.py', ['0.001', G], 'alin_E0_spec_0.001.json'))
s = open(T + '/v4bcert/e0_strip_drift.py').read(); s = rep(s, 'NB = 50; NS = 200', f'NB = {N}; NS = 200'); s = rep(s, 'GROUP = 10;', f'GROUP = {G2};'); s = rep(s, "dump(os.path.join(OUT, 'e0_strip_drift.json'), res)", "dump('e0_strip_drift.json', res)")
open(D + '/e0_strip_drift.py', 'w').write(s); J.append(('e0_strip_drift.py', [], 'e0_strip_drift.json'))
for scr, a, out in J:
    n = scr[:-3]
    env = {'PATH': os.path.dirname(sys.executable) + ':/usr/bin:/bin', 'HOME': '/tmp', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1', 'C4T_PATH': T + '/v4bcert:' + T, 'C4T_OUTPUTS': out, 'C4T_INPUTS': ''}
    subprocess.run([sys.executable, '-I', ROOT + '/tools/watchdog.py', f'{D}/{n}.log', f'{D}/{n}.pid', '--', sys.executable, '-I', '-B', ROOT + '/run_c4.py', mode, f'{D}/{n}.args.json', f'{D}/{scr}'] + a, cwd=D, env=env)
    print(n, open(f'{D}/{n}.log').read().strip().splitlines()[-1], flush=True)
