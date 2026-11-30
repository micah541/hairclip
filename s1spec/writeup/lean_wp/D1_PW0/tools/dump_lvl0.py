"""D1_PW0: read-only exec of the d1_replay_v3.py prefix (up to section 2, zones), dumping level-0 weights internals.
Writes only D1_PW0/out/lvl0_dump.json."""
import sys, json, io, contextlib
SRC = '/home/claude/s1spec/step3nl_v4c_d1export/d1_replay_v3.py'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_PW0/out/lvl0_dump.json'
src = open(SRC).read(); cut = src.index('# ============================================================== 2. zones')
sys.argv = [SRC]
g = {'__name__': 'd1_replay_v3_prefix', '__file__': SRC}
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(compile(src[:cut], SRC, 'exec'), g)
WX = g['WX']; T = g['T']; W = g['W']
def s(x): return x.str(25, radius=True) if hasattr(x, 'str') else str(x)
out = {'T0': {str(k): {str(kk): str(vv) for kk, vv in v.items()} for k, v in T[0].items()}}
for nm in ('RC', 'RS', 'RO'):
    R = g[nm]
    out[nm] = dict(At={str(k): {str(kk): s(vv) for kk, vv in v.items()} for k, v in R.At.items() if k[1] <= 3},
                   amin=s(R.amin), M1=s(R.M1), box=[str(R.M0q), str(R.M1q), str(R.Uq), str(R.z0q), str(R.z1q)])
    out[nm]['items0'] = [[str(a) for a in it[:3]] + [s(it[3])] for it in WX.classify_x(T, 0, R.z1q, R.At, M0zq=R.z0q)]
W0 = W[0]
for k in ('dC', 'dS', 'dO'):
    out[k] = dict(YC={str(kk): s(vv) for kk, vv in W0[k]['YC'].items()}, used=s(W0[k]['used']))
for k in ('YCc', 'YCs', 'YCo'):
    out[k] = {str(kk): s(vv) for kk, vv in W0[k].items()}
for k in ('used_c', 'used_s', 'used_o', 'Yc', 'Yt1', 'Yt2', 'slack_r', 'ret_c', 'rreq_c', 'rreq_s'):
    out[k] = s(W0[k])
out['bc'] = dict(c=str(W0['bc_c']), s=str(W0['bc_s']), o=str(W0['bc_o']))
out['Gc'] = {str(k): s(v) for k, v in W0['Gc'].items()}; out['Gs'] = {str(k): s(v) for k, v in W0['Gs'].items()}
out['Go'] = {str(k): s(v) for k, v in W0['Go'].items()}; out['Gr'] = {str(k): s(v) for k, v in W0['Gr'].items()}
out['F1'] = {str(k): [str(v[2])] for k, v in g['_F1'].items()}
json.dump(out, open(OUT, 'w'), indent=1)
