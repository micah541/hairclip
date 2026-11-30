"""D1_ASM: instrumented read-only run of step3nl_v4c_d1export/d1_replay_v3.py up to the level-0/1 assembly.
Executes the replay's own source up to `RA = AR.assemble(HO, GSL)` (no file is written by that prefix), wraps the
chain's trq / trp to record their arguments and point values (eta, l), then calls AR.assemble. Writes only
D1_L1/out/asm1_trace.json."""
import sys, json, io, contextlib, hashlib
SRC = '/home/claude/s1spec/step3nl_v4c_d1export/d1_replay_v3.py'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L1/out/asm1_trace.json'
src = open(SRC).read(); cut = src.index('RA = AR.assemble(HO, GSL)')
sys.argv = [SRC]
g = {'__name__': 'd1_replay_v3_prefix', '__file__': SRC}
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(compile(src[:cut], SRC, 'exec'), g)
AR = g['AR']; arb = g['arb']
def s(x): return x.str(20, radius=True) if hasattr(x, 'str') else str(x)
REC = []
_trq, _trp, _pt = AR.trq, AR.trp, AR._pt
def trq(tw, td, gp, rho):
    r = _trq(tw, td, gp, rho)
    e = None if (td is None or td.upper() == 0) else _pt((td/gp/tw).sqrt())
    REC.append(dict(kind='trq', tw=s(tw), td=None if td is None else s(td), gp=s(gp), rho=s(rho), e=None if e is None else s(e),
                    d=s(r.d), c=s(r.c), sl=s(r.s)))
    return r
def trp(X, Y):
    r = _trp(X, Y); l = _pt((Y.c/X.c).sqrt())
    REC.append(dict(kind='trp', Xd=s(X.d), Xc=s(X.c), Xs=s(X.s), Yd=s(Y.d), Yc=s(Y.c), Ys=s(Y.s), l=s(l), d=s(r.d), c=s(r.c), sl=s(r.s)))
    return r
AR.trq, AR.trp = trq, trp
_ck = AR.AS.convk
def convk(k, t, J, G):
    v = _ck(k, t, J, G)
    REC.append(dict(kind='convk', k=k, t={str(m): s(x) for m, x in t.items()}, J={str(m): s(x) for m, x in J.items()},
                    G=None if G is None else {str(i): s(x) for i, x in G.items()}, val=s(v)))
    return v
AR.AS.convk = convk
with contextlib.redirect_stdout(buf):
    RA = AR.assemble(g['HO'], g['GSL'])
out = dict(src_sha256=hashlib.sha256(open(SRC, 'rb').read()).hexdigest(), records=REC,
           level1=dict(gp=s(RA['gp'][1]), parts={k: s(v) for k, v in RA['parts'][1].items() if hasattr(v, 'str')},
                       D=s(RA['info'][1]['D']), Dc=s(RA['info'][1]['D_window_const']), Ds=s(RA['info'][1]['D_window_slope']),
                       rho_w=s(RA['info'][1]['rho_w']), deltas={k: s(v) for k, v in RA['info'][1]['deltas'].items()},
                       classes=[{kk: (s(vv) if hasattr(vv, 'str') else vv) for kk, vv in c.items()} for c in RA['info'][1]['classes']]),
           SLACK1=s(AR.SLACK[1]), FOOTW1=s(AR.FOOTW[1]), top1={kk: (s(vv) if hasattr(vv,'str') else vv) for kk,vv in RA['info'][1]['top'].items()}, Jf2=s(RA['info'][1]['Jf2']), AMIN_R=s(AR.AMIN_R), RHO=s(AR.CHC['RHO']), cbar=s(RA['cbar']))
json.dump(out, open(OUT, 'w'), indent=1)
print('records', len(REC))
