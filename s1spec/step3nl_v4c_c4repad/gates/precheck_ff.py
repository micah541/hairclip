"""UNITM_S1b precheck (exact rationals) of the numeric nodes used by the new Lean files:
FFields (AGL, agC/agS rooms, field literals vs lem_integrals / r2_strip_ibp), ContSetM (none: monotonicity only).
usage: nice -n 19 python3 -I -B tools/precheck_ff.py > out/precheck_ff.json"""
import json, re, sys, hashlib
from fractions import Fraction as Fr
LEM = '/home/claude/s1spec/step3nl_v4c_c4repad/out/cert/step3nl_v4c/agent_mod/lemma/lem_integrals.json'
FE = '/home/claude/s1spec/writeup/lean_wp/R_UNITM_S1/out/fe_strip_k.json'
R2 = '/home/claude/s1spec/step3nl_v4c_c4repad/out/cert/step3nl_v4c/v4bcert/out/r2_strip_ibp.json'
CONST = '/home/claude/s1spec/step3nl_v4c_c4repad/shadow/ModM/Const.lean'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
lem = json.load(open(LEM)); fe = json.load(open(FE)); r2 = json.load(open(R2))
AGL = Fr('0.983055791092600994574013384408317506313323974609375')
res = {'inputs': {p: sha(p) for p in (LEM, FE, R2, CONST)}, 'nodes': {}}
ok = True
def node(name, lhs, rhs):
    global ok
    good = lhs <= rhs
    ok = ok and good
    res['nodes'][name] = dict(ok=good, lhs=float(lhs), rhs=float(rhs), room=float(rhs - lhs))
node('AGL = exact double of ag_min', abs(AGL - Fr(lem['ag_min'])), Fr(0))
node('agC: core need <= 1 - AGL', Fr(fe['core_need_k_times_u0_plus_001']), 1 - AGL)
node('agS: strip need <= 1 - AGL', Fr(fe['strip_need_k_times_u0_plus_002']), 1 - AGL)
lit = {}
for l in open(CONST, encoding='utf-8'):
    m = re.match(r'\s+(\w+)\s*:=\s*(-?[\d.]+(?:[eE][-+]?\d+)?)\s*(?:--.*)?$', l)
    if m: lit[m.group(1)] = Fr(m.group(2))
for j in range(3):
    J = j + 1
    for k, key in (('e1', 'e1'), ('ISq', 'ISq'), ('e2', 'e2'), ('ISc', 'ISc'), ('Pq0', 'Pq0'), ('Pc0', 'Pc0'),
                   ('ISqk', 'ISqk'), ('ISck', 'ISck')):
        node(f'{k}_{j} literal >= cert', Fr(lem[f'{key}_{J}']), lit[f'{k}_{j}'])
    for k in ('Pq1', 'Pc1'):   # field: integral <= lit^2; cert: integral <= (sqrt upper)^2 = cert^2
        node(f'{k}_{j}^2 literal >= cert^2', Fr(lem[f'{k}_{J}']) ** 2, lit[f'{k}_{j}'] ** 2)
    for i in range(4):
        node(f'kap{j}_{i} literal >= cert', Fr(lem[f'kappa_{J}'][i]), lit[f'kap{j}_{i}'])
for j in range(3):
    node(f'kapR{j}_2 literal >= cert', Fr(r2['kappa_new'][str(j + 1)][2]), lit[f'kapR{j}_2'])
res['all_ok'] = ok
json.dump(res, open('/home/claude/s1spec/step3nl_v4c_c4repad/out/gates/precheck_ff.json', 'w'), indent=1)
print('all_ok', ok, 'nodes', len(res['nodes']), 'min room', min((v['room'], k) for k, v in res['nodes'].items()))
