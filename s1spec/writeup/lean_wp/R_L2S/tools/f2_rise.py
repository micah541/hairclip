#!/usr/bin/env python3
"""R_L2S F-2: side-b S33 weight on [250,350] at level 2.  Read-only on the chain (imports rigor/weights_t2.py, arlib.py; no main(), no dump).
Chain-mode data (chain F1 sups, exact ln2/pi, arb prec 200, outward), as WP23b_DESIGN/tools/l2_kill.py; alloc = l2tree.alloc_arb (arb constants 3/2, 1/2).
Side b = SEGMENT data + O constants + six halves, with the S33 weight w(t) = wS + (wO - wS) r(t) on t in [t0,1] (continuous, piecewise C^1),
w'(s) = (wO - wS) r'(t)/ell;  g = (KAP sqrt(chi) + q) w + sqrt(chi) w'  in the S33 products AND in half (H3);  (H4) usage dl*chi*w^2.
Shapes: 'jump' (r = 0: Lean WP23b_S route, has the point term at 350), 'const' (w = wO), 'lin' (r = (t-t0)/(1-t0)), 'ss' (r = S((t-t0)/(1-t0))).
Output: sup of the z3^2 coefficient vs Ytilde_O, budget, rate ratios.  Writes out/f2_rise.json."""
import os, sys, json, math, hashlib, resource
sys.dont_write_bytecode = True
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
HERE = '/home/claude/s1spec/writeup/lean_wp/R_L2S'
sys.path.insert(0, C + '/rigor')
_cwd = os.getcwd()
import arlib as L
from arlib import WX, A, Q_, arb
import weights_t2 as WT
os.chdir(_cwd)
assert L.CFG.VER == 'fin13v4c' and L.CFG.R3ON and L.CFG.R2ON
KAP = WT.KAP; LN2 = WT.LN2; PI = WT.PI; S_, S1_ = WT.S_, WT.S1_
WRJ = L.load(C + '/out/weights_t2.json'); T = WX.build_tables()
RC = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100')
RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
amin_c, amin_s, amin_o = RC.amin, RS.amin, RO.amin
etap = A(Q_(15, 8))/LN2; M1r = A(Q_(52, 100)); e28 = arb(28)**-4; R2Q = Q_(1, 1000)
def f(x): return float(x.upper())
def alloc_arb(data, Cc, j, chi=arb(1), q=arb(0), foot=None, YC=None, used=None):
    n = j + 2; M1 = data['M1']; fw = arb(0)
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt())
    YC = YC if YC is not None else {k: arb(0) for k in range(n + 1)}; used = [used if used is not None else arb(0)]
    def prod(c, a, x, b, y, key):
        ar, br, am = Cc[key]
        if x == n: a, x, b, y, ar, br = b, y, a, x, br, ar
        if y == n:
            d = A(WT.DFRAC)*am/(br*br); used[0] += d*b*b; YC[x] += c*c*a*a/(4*d)
        else:
            mu = br/ar; YC[x] += c*mu*a*a/2; YC[y] += c*b*b/(2*mu)
    for r, W_ in data['L4'].items():
        Wc = W_*sc
        prod(3, Wc, r, M1*sc, 3, ('L4', r, 3)); prod(1, Wc, r, M1*(KAP*sc + q), 2, ('L4', r, 'k'))
        if foot is not None:
            M1r_, etap_ = foot; cf = 2*M1r_*etap_; Wr = Cc[('foot', r)]; D_ = A(WT.DEL[3] if r == 3 else WT.DEL[2])
            YC[r] += cf*D_*Wc*Wc/Wr; fw += cf*Wr/(4*D_)
    if data['S33'] > 0:
        w = data['S33']; gq = (KAP*sc + q)*w + sc*data.get('S33p', arb(0)); wz = sc*w; X3 = M1*sc; X2 = M1*(KAP*sc + q)
        h32, h12 = arb(3)/2, arb(1)/2
        prod(h32, X3, 3, gq, 3, ('S33', 33)); prod(h32, X3, 3, wz, 4, ('S33', 34))
        prod(h12, X2, 2, gq, 3, ('S33', 23)); prod(h12, X2, 2, wz, 4, ('S33', 24))
        if foot is not None:
            M1r_, etap_ = foot; cf = M1r_*etap_; gr = Cc[('S33', 'foot3')]; D_ = A(WT.DEL[3])
            YC[3] += cf*D_*gq*gq/gr; fw += cf*gr/(4*D_)
            dl = Cc[('S33', 'foot4')]; used[0] += dl*wz*wz; fw += cf*cf/(4*dl)
    return YC, used[0], fw
j = 2; n = 4; CW = WRJ['levels']['2']
dC, dS, dO = RC.level(T, j), RS.level(T, j), RO.level(T, j)
for d_, R_ in ((dC, RC), (dS, RS), (dO, RO)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
Gc = {int(k): v for k, v in CW['core']['Ghat'].items()}; Yt2 = CW['Ytilde']['plateau_O']
Z1o = RO.M1; wS, wO = dS['S33'], dO['S33']; DW = wO - wS; assert DW.lower() > 0
rreq_s = A(R2Q)*amin_c/amin_s; ya, yb = arb(250), arb(350); ell = (yb/ya).log()
def clip(u):
    lo, hi = u.lower(), u.upper()
    if hi <= 0: return arb(0)
    if lo >= 1: return arb(1)
    a = arb(0) if lo < 0 else arb(lo); b = arb(1) if hi > 1 else arb(hi); return a.union(b)
def prof(t, shape, t0):
    if shape == 'jump': return wS, arb(0)
    if shape == 'const': return wO, arb(0)
    u = (t - A(t0))/(1 - A(t0)); uc = clip(u)
    if shape == 'lin':
        if u.upper() <= 0: rp = arb(0)
        elif u.lower() >= 0: rp = arb(1)/(1 - A(t0))
        else: rp = arb(0).union(arb(1)/(1 - A(t0)))
        return wS + DW*uc, DW*rp/ell
    return wS + DW*S_(uc), DW*abs(S1_(uc))/(1 - A(t0))/ell
def halves(dd, chi, q, YC):
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt()); mr = dd['M1']/Z1o
    for r, WrO in dO['L4'].items():
        mu = (dO['YC'][r] + 1)/(Z1o*WrO*WrO); YC[r] = YC[r] + Z1o/2*mu*chi*dd['L4'][r]**2
    w = dd['S33']; g = (KAP*sc + q)*w + sc*dd.get('S33p', arb(0))
    mu = (dO['YC'][3] + 1)/(Z1o*(KAP*wO)**2); YC[3] = YC[3] + Z1o/4*mu*g*g
    dl = A(WT.FOOT_RES)*amin_o/(wO*wO); z4 = dl*chi*w*w
    YC[3] = YC[3] + (dO['YC'][3] + 1)/2*chi*mr*mr
    YC[2] = YC[2] + (dO['YC'][2] + 1)/2*(sc + q/KAP)**2*mr*mr
    return YC, z4
def cell(t, shape, t0):
    th = PI/2*S_(t); q = PI*abs(S1_(t))/ell
    YC = {k: arb(0) for k in range(n + 1)}; used = arb(0)
    ca, cb = th.cos()**2, th.sin()**2
    ca = arb(0).union(arb(ca.upper())) if ca.lower() < 0 else ca; cb = arb(0).union(arb(cb.upper())) if cb.lower() < 0 else cb
    YC, used, _ = alloc_arb(dS, CC, j, chi=ca, q=q, foot=(M1r, etap), YC=YC, used=used)
    for k in range(n + 1): YC[k] = YC[k] + ca*dS['YC'][k]
    used = used + ca*dS['used']
    dd = dict(dS); w, wp = prof(t, shape, t0); dd['S33'] = w; dd['S33p'] = wp
    YC, used, _ = alloc_arb(dd, CO, j, chi=cb, q=q, foot=None, YC=YC, used=used)
    for k in range(n + 1): YC[k] = YC[k] + cb*dS['YC'][k]
    used = used + cb*dS['used']
    YC, z4 = halves(dd, cb, q, YC)
    return YC, used, z4
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
SC = [('jump', 0), ('const', 0)] + [(sh, t0) for sh in ('lin', 'ss') for t0 in (Q_(0), Q_(1, 4), Q_(1, 2), Q_(3, 5), Q_(7, 10), Q_(4, 5), Q_(9, 10))]
TAG = ''
if len(sys.argv) > 2:
    TAG = '_' + sys.argv[2]; SC = [('jump', 0)] + [('lin', Q_(a)) for a in sys.argv[3].split(',')]
OUT = dict(N=N, wS=f(wS), wO=f(wO), Ytilde_O=float(Yt2.lower()), rows={})
for shape, t0 in SC:
    supY = arb(0); arg = None; minav = None; supr = [0.0]*(j + 1); maxz4 = 0.0; okb = True; prof_pts = {}
    for i in range(N):
        t = (arb(i)/N).union(arb(i + 1)/N)
        YC, used, z4 = cell(t, shape, t0)
        if f(YC[3]) > f(supY): supY = arb(YC[3].upper()); arg = (i + 0.5)/N
        avail = 2 - (used + z4)/amin_s - rreq_s
        minav = avail.lower() if minav is None or avail.lower() < minav else minav
        maxz4 = max(maxz4, f(z4/amin_s))
        if avail.lower() <= 0: okb = False; continue
        bc = A(Q_(math.floor(float(avail.lower())*10**6) - 1, 10**6))
        y = ya*(t*ell).exp(); G = WT.ghat(YC, j, Yt2, arb(0), arb(0), bc, amin_s)
        for k in range(j + 1): supr[k] = max(supr[k], f(y**-4*G[k]/(e28*Gc[k])))
    okY = (supY - Yt2).upper() <= 0
    key = '%s/t0=%s' % (shape, t0)
    OUT['rows'][key] = dict(supY=f(supY), argmax_t=arg, okY=bool(okY), room_abs=float((Yt2 - supY).lower()), room_rel=float(((Yt2 - supY)/supY).lower()),
                            budget_ok=okb, min_avail=float(minav), z4_half_over_amin_s=maxz4, rate_ratio=supr)
    print('%-12s supY %.8g (t~%.3f) okY %s room %.1f (%.3f) | min avail %.5f z4half %.5f | rate %s' % (key, f(supY), arg, bool(okY), OUT['rows'][key]['room_abs'],
          OUT['rows'][key]['room_rel'], float(minav), maxz4, ['%.3g' % r for r in supr]), flush=True)
ins = [C + '/rigor/weights_t2.py', C + '/rigor/arlib.py', C + '/out/weights_t2.json', os.path.abspath(__file__)]
OUT['args'] = dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'V36_VER', 'V36_R3', 'V36_R2')},
                   inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in ins})
json.dump(OUT, open(HERE + '/out/f2_rise_N%d%s.json' % (N, TAG), 'w'), indent=1, sort_keys=True)
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
