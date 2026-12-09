"""G_HJW gate (prototype, not a certified stage): rerun closure.unconditional() of fin13v4c on the pinned rate table and
record the per-cell r1_k (bb.bound_cell U, theta/delta mode, L dropped), Phi_k (unc.Phi, with its kappas) and the tail
anchor (delta_t, r1*, Phi(a*)).  Asserts input hashes (manifest v39 / rate-table args).  Writes only into ../out/.
Run: python3 -B tools/watchdog.py python3 -B tools/gate_unc.py"""
import os, sys, json, hashlib, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(os.path.dirname(HERE), 'out'); os.makedirs(OUT, exist_ok=True)
V = '/home/claude/s1spec/step3nl_v4c/verifier'
RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
sys.path.insert(0, HERE); from pins import pins
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
P = pins()
assert sha(RT) in P[RT], 'rate table hash'
rt = json.load(open(RT))
for p_, h_ in rt['args']['inputs'].items():
    assert sha(p_) == h_, p_
    if p_ in P: assert h_ in P[p_], ('manifest', p_)
# environment of run_v4c.sh (production pass, V4CFLAG=1)
env = dict(PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
           DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20', TAG='gate', LY1SQ='5e-8')
for k_, v_ in rt['args']['env'].items():
    if v_ is not None and k_ != 'TAG': assert env.get(k_) == v_, (k_, v_, env.get(k_))
os.environ.update(env)
assert os.environ.get('PYTHONHASHSEED') == '0', 'run with PYTHONHASHSEED=0'
sys.path.insert(0, V)
import closure, unc
calls = []
_rate = closure.Oracle.rate
def rate(self, a_up, Llo, Lhi, floors=True):
    r = _rate(self, a_up, Llo, Lhi, floors=floors); row = dict(self.rows[-1]); row['delta'] = closure.K.DELTA_NEG; row['theta'] = closure.K.THETA
    calls.append(('rate', row)); return r
closure.Oracle.rate = rate
_Phi = unc.Phi
def Phi(a_hi, delta, theta):
    r = _Phi(a_hi, delta, theta); calls.append(('Phi', dict(a_hi=a_hi, delta=delta, theta=theta, Phi=r[0], kappa=r[1]))); return r
unc.Phi = Phi
logl = []
def log(s): print(s, flush=True); logl.append(s)
t0 = time.time()
u = closure.unconditional(rt, float(env['THETA']), float(env['DELTA']), closure.Oracle(tol=5e-4, rtol=0.005, log=log), log)
same = json.dumps(u, sort_keys=True) == json.dumps(rt['unc'], sort_keys=True)
log(f'reproduces stored unc block exactly: {same}')
rates = [c[1] for c in calls if c[0] == 'rate']; phis = [c[1] for c in calls if c[0] == 'Phi']
K = len(rt['steps'])
cells = []
for k, st in enumerate(rt['steps']):
    r, p = rates[k], phis[k]
    assert r['alpha_hi'] == st['alpha_up'] and r['Ly_lo'] == st['Ly_hi'] == r['Ly_hi'] and p['a_hi'] == st['alpha_up']
    cells.append(dict(k=k, D=st['D'], tau_end=st['tau'], alpha_up=st['alpha_up'], Ly_hi=st['Ly_hi'], Ly_lo_march=st['Ly_lo'], r1=r['U'], r1_lb=r['lb'], nleaf=r['nleaf'],
                      delta=r['delta'], theta=r['theta'], Phi=p['Phi'], kappa=p['kappa']))
tail_rates = rates[K:]; tail_phi = phis[K:]
res = dict(note='G_HJW gate prototype (not a certified stage); per-cell data of closure.unconditional() fin13v4c a1=1.5e-4',
           reproduces_stored_unc=same, unc=u, cells=cells, tail_rate_calls=tail_rates, tail_Phi=tail_phi, tail=rt['tail'], Ly1=rt['Ly1'],
           runtime_s=round(time.time() - t0, 1),
           args=dict(argv=sys.argv, env=env, inputs={RT: sha(RT), **rt['args']['inputs'], os.path.abspath(__file__): sha(os.path.abspath(__file__))}))
json.dump(res, open(os.path.join(OUT, 'unc_cells.json'), 'w'), indent=1)
open(os.path.join(OUT, 'unc_cells.log'), 'w').write('\n'.join(logl) + '\n')
print('done', res['runtime_s'], 's')
