"""Negative tests: copies of slab files with one corruption each; every case must be rejected.  neg.py RUNDIR slab OUT"""
import sys, os, json, zlib, pickle, shutil, subprocess, hashlib
d, k, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]; me = os.path.dirname(os.path.abspath(__file__)); f = lambda b, i, e: f'{b}/s_{i:05d}.{e}'
jo = json.load(open(f(d, k, 'json'))); zo = open(f(d, k, 'pkl.z'), 'rb').read(); pr, CI = pickle.loads(zlib.decompress(zo)); one = 1 << pr; Q = jo['Q']; sub = [0, Q // 2, Q - 1]
def case(nm, mj=None, mc=None, expect=False, rehash=True):
    t = f'{out}/{nm}'; shutil.rmtree(t, ignore_errors=True); os.makedirs(t); j = json.loads(json.dumps(jo)); z = zo
    for x in ['init.json'] + [os.path.basename(f(d, i, 'json')) for i in range(k)]: shutil.copy(f'{d}/{x}', t)
    if mc: C = [list(r) for r in CI]; mc(C); z = zlib.compress(pickle.dumps((pr, C)), 1); 
    if mc and rehash: j['sha256'] = hashlib.sha256(z).hexdigest()
    if mj: mj(j)
    open(f(t, k, 'pkl.z'), 'wb').write(z); json.dump(j, open(f(t, k, 'json'), 'w'))
    subprocess.run([sys.executable, '-I', '-B', me + '/check_rate.py', t, t + '/res', '--slabs', str(k), '--sub', ','.join(map(str, sub))], stdout=subprocess.DEVNULL)
    r = json.loads(open(t + '/res/rate_results.jsonl').read().splitlines()[-1]); acc = not r['bad']
    print(('INFO ' if expect is None else 'OK  ' if acc == expect else 'BAD ') + f'{nm}: ' + ('accepted' if acc else 'rejected') + ' | ' + str(r['bad'])[:260], flush=True); shutil.rmtree(t)
def mu(fac, both):
    def g(j):
        for q in sub:
            j['N'][q]['mu'] *= fac
            if both: j['mu'][q] *= fac
    return g
def mode(n, a):
    def g(C): C[0][n - 1] += int(a * 2 ** 60) * one >> 60
    return g
case('control', expect=True)
case('mu_N_-1pct', mu(.99, False))
case('mu_N_and_record_-1pct (hash chain not visible here)', mu(.99, True), expect=True)
case('mu_both_-15pct', mu(.85, True))
case('mode_shift_no_rehash', mc=mode(5, 1e-6), rehash=False)
nK = int(max(jo['T'][0] ** 1, 20) / 2)
case('mode_%d_shift_0.05_rehash (small: the inequality can stay true)' % nK, mc=mode(nK, 5e-2), expect=None)
case('mode_%d_shift_0.5_rehash' % nK, mc=mode(nK, .5))
case('mode_%d_shift_-0.5_rehash' % nK, mc=mode(nK, -.5))
def nan(j): j['N'][0]['mu'] = float('nan'); j['mu'][0] = float('nan')
case('mu_nan', nan)
def s0(j): j['s0'] = [str(int(j['s0'][0]) + 1), j['s0'][1]]
case('start_time_shift', s0)
def drop(j): j['N'].pop()
case('N_record_dropped', drop)
