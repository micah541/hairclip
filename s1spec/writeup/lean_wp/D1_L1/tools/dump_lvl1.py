"""D1_L1: read-only exec of the d1_replay_v3.py prefix (up to section 2, zones), dumping level-1 weights internals.
Writes only D1_L1/out/lvl1_dump.json."""
import sys, json, io, contextlib
SRC = '/home/claude/s1spec/step3nl_v4c_d1export/d1_replay_v3.py'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L1/out/lvl1_dump.json'
src = open(SRC).read(); cut = src.index('# ============================================================== 2. zones')
sys.argv = [SRC]
g = {'__name__': 'd1_replay_v3_prefix', '__file__': SRC}
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(compile(src[:cut], SRC, 'exec'), g)
WX = g['WX']; T = g['T']; W = g['W']
def s(x): return x.str(25, radius=True) if hasattr(x, 'str') else str(x)
def sd(d): return {str(k): s(v) for k, v in d.items()}
out = {'T1': {str(k): {str(kk): str(vv) for kk, vv in v.items()} for k, v in T[1].items()}}
for nm in ('RC', 'RS', 'RO'):
    R = g[nm]
    out[nm] = dict(amin=s(R.amin), M1=s(R.M1), box=[str(R.M0q), str(R.M1q), str(R.Uq), str(R.z0q), str(R.z1q)])
    out[nm]['items1'] = [[str(a) for a in it[:-1]] + [s(it[-1])] for it in WX.classify_x(T, 1, R.z1q, R.At, M0zq=R.z0q)]
W1 = W[1]
for k in ('dC', 'dS', 'dO'):
    out[k] = dict(YC=sd(W1[k]['YC']), used=s(W1[k]['used']), L4=sd(W1[k]['L4']), S33=s(W1[k]['S33']))
for k in ('YCc', 'YCs', 'YCo'):
    out[k] = sd(W1[k])
for k in ('used_c', 'used_s', 'used_o', 'Yc', 'Yt1', 'Yt2', 'slack_r', 'ret_c', 'rreq_c', 'rreq_s', 'fw', 'ofoot'):
    out[k] = s(W1[k])
out['CC'] = {str(k): [s(x) for x in (v if isinstance(v, tuple) else (v,))] for k, v in W1['CC'].items()}
out['CO'] = {str(k): [s(x) for x in (v if isinstance(v, tuple) else (v,))] for k, v in W1['CO'].items()}
out['bc'] = dict(c=str(W1['bc_c']), s=str(W1['bc_s']), o=str(W1['bc_o']))
for k in ('Gc', 'Gs', 'Go', 'Gr'): out[k] = sd(W1[k])
out['F1'] = {str(k): [str(v[2])] for k, v in g['_F1'].items()}
out['HF'] = s(g['HF']); out['etap'] = s(g['etap'])
json.dump(out, open(OUT, 'w'), indent=1)
