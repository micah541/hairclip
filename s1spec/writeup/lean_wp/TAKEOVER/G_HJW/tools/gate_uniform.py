"""G_HJW option U (prototype): ONE theta/delta-mode cell covering the whole march (alpha <= max alpha_up = 1.6e-4,
Lambda <= max Ly_hi), plus Phi at 1.6e-4 (unc.Phi, same kappa search).  Same environment and asserts as gate_unc.py."""
import os, sys, json, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(os.path.dirname(HERE), 'out')
V = '/home/claude/s1spec/step3nl_v4c/verifier'; RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
sys.path.insert(0, HERE); from pins import pins
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
P = pins(); assert sha(RT) in P[RT]; rt = json.load(open(RT))
for p_, h_ in rt['args']['inputs'].items(): assert sha(p_) == h_, p_
env = dict(PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
           DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20', TAG='gateU', LY1SQ='5e-8')
os.environ.update(env); sys.path.insert(0, V)
import closure, unc, rhs_iv as R
aU = max(s['alpha_up'] for s in rt['steps']); LU = max(s['Ly_hi'] for s in rt['steps'])
R.set_theta(0.05); R.set_mode(0.2, True)
try:
    orc = closure.Oracle(tol=5e-4, rtol=0.005, log=print)
    r1 = orc.rate(aU, LU, LU); row = orc.rows[-1]
    ph, kap = unc.Phi(aU, 0.2, 0.05)
finally:
    R.set_theta(0.0); R.set_mode(0.0, False)
res = dict(alpha_up=aU, Ly_hi=LU, r1=r1, r1_lb=row['lb'], nleaf=row['nleaf'], Phi=ph, kappa=kap, args=dict(env=env, inputs={RT: sha(RT), os.path.abspath(__file__): sha(os.path.abspath(__file__))}))
json.dump(res, open(os.path.join(OUT, 'unc_uniform.json'), 'w'), indent=1); print(res)
