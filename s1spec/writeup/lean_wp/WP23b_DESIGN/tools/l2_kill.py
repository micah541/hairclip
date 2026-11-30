#!/usr/bin/env python3
"""WP23b_DESIGN kill check (REVIEW_L1 F-2 at level 2).  Read-only on the chain: imports rigor/weights_t2.py, arlib.py unmodified (no main(), no dump).
Chain mode (chain F1 sups, exact ln 2 / pi, arb prec 200, outward).  Writes only out/l2_kill.json.

weights_t2.py:194-203 puts the BASE halves of the outer-foot AM-GM/Young splits of the P2 identities (L4 halves for r in {2,3}; S33: g-half, z4-half
(reserve), h_s halves on z3 and z2) on the O plateau only (YCo), not on side b of the partition zone [250,350] (parts P2 = (dO, CO, None)).
The products are norms in the weight phi_2 = chi_b*Theta over all of P2 = [250,700], so on [250,350] the coefficient must also carry (reading [hand]):
  L4, r:      Z1o/2 * mu_r * chi * W_r(data)^2                       -> YC[r]          (mu_r = (YC_O^base[r]+1)/(Z1o W_r(O)^2), fixed at O, L(iii))
  S33 g:      Z1o/4 * mu_g * ((KAP sqrt(chi) + q) w(data))^2          -> YC[3]          (mu_g = (YC_O^base[3]+1)/(Z1o (KAP w_O)^2))
  S33 z4:     dl * chi * w(data)^2                                     -> used (budget) (dl = FOOT_RES amin_o / w_O^2; on O it is paid by the reserve, on [250,350] there is none)
  h_s, z3:    (YC_O^base[3]+1)/2 * chi * (M1(data)/Z1o)^2            -> YC[3]          (X_chi <= M1 (3||sqrt(chi) z3|| + ||(KAP sqrt(chi)+q) z2||) + Z1||h_f z2||)
  h_s, z2:    (YC_O^base[2]+1)/2 * (sqrt(chi) + q/KAP)^2 * (M1(data)/Z1o)^2 -> YC[2]
Routes for side b:  'O' = chain data dO (as the chain's zone), 'S' = segment data dS (box_seg covers [60,350]; the Lean route of level 1).
Checks per route, cells N in {64, 512, 4096}:  sup YC[3] <= Ytilde_O (chain plateau_O);  budget avail = 2 - used/amin_s - rreq_s > 0;
  rate eps(y) Ghat_2k <= eps(28) Ghat^core_2k (k = 0,1,2) with bc = avail rounded down."""
import os, sys, json, math, hashlib, resource
sys.dont_write_bytecode = True
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
HERE = '/home/claude/s1spec/writeup/lean_wp/WP23b_DESIGN'
sys.path.insert(0, C + '/rigor')
_cwd = os.getcwd()
import arlib as L
from arlib import WX, A, Q_, arb
import weights_t2 as WT
os.chdir(_cwd)
assert L.CFG.VER == 'fin13v4c' and L.CFG.R3ON and L.CFG.R2ON
KAP = WT.KAP; LN2 = WT.LN2; PI = WT.PI; S_, S1_ = WT.S_, WT.S1_
WRJ = L.load(C + '/out/weights_t2.json')
T = WX.build_tables()
RC = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100')
RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
amin_c, amin_s, amin_o = RC.amin, RS.amin, RO.amin
etap = A(Q_(15, 8))/LN2; M1r = A(Q_(52, 100)); e28 = arb(28)**-4
R2Q = Q_(1, 1000)
def f(x): return float(x.upper())
def rel(a, b): return float(((a - b)/b).upper())
OUT = dict(levels={})

def halves(dd, dO, chi, q, YC, used, on=True):
    """outer-foot base halves at partition value chi (see module doc); returns z4-half separately"""
    if not on: return YC, used, arb(0)
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt()); Z1o = RO.M1; mr = dd['M1']/Z1o
    for r, WrO in dO['L4'].items():
        mu = (dO['YC'][r] + 1)/(Z1o*WrO*WrO); YC[r] = YC[r] + Z1o/2*mu*chi*dd['L4'][r]**2
    z4 = arb(0)
    if dO['S33'] > 0:
        wO = dO['S33']; w = dd['S33']; g = (KAP*sc + q)*w
        mu = (dO['YC'][3] + 1)/(Z1o*(KAP*wO)**2); YC[3] = YC[3] + Z1o/4*mu*g*g
        dl = A(WT.FOOT_RES)*amin_o/(wO*wO); z4 = dl*chi*w*w
        YC[3] = YC[3] + (dO['YC'][3] + 1)/2*chi*mr*mr
        YC[2] = YC[2] + (dO['YC'][2] + 1)/2*(sc + q/KAP)**2*mr*mr
    return YC, used, z4

for j in (1, 2):
    n = j + 2; CW = WRJ['levels'][str(j)]
    dC, dS, dO = RC.level(T, j), RS.level(T, j), RO.level(T, j)
    for d_, R_ in ((dC, RC), (dS, RS), (dO, RO)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
    CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
    Gc = {int(k): v for k, v in CW['core']['Ghat'].items()}
    Yt2 = CW['Ytilde']['plateau_O']; Yt1 = CW['Ytilde']['plateau1']
    # regression: O plateau of the chain (with halves) from this script's formulas at chi = 1, q = 0
    YCo, uo, _ = WT.alloc(dO, CO, j); YCo = {k: dO['YC'][k] + YCo[k] for k in range(n + 1)}
    YCo, _, z4o = halves(dO, dO, arb(1), arb(0), YCo, arb(0))
    reg = {k: rel(YCo[k], CW['O']['YC'][str(k)] if str(k) in CW['O']['YC'] else CW['O']['YC'][k]) for k in range(n)}
    assert all(abs(v) < 1e-40 for v in reg.values()), reg
    assert abs(rel(z4o/amin_o, CW['O']['outer_foot_reserve'])) < 1e-40 if j == 2 else True
    rreq_s = (A(Q_(5, 4))*amin_c/amin_s) if j < 2 else A(R2Q)*amin_c/amin_s
    ya, yb = arb(250), arb(350); ell = (yb/ya).log()
    PS = (dS, CC, (M1r, etap))
    def cell(t, route, on):
        th = PI/2*S_(t); q = PI*abs(S1_(t))/ell
        YC = {k: arb(0) for k in range(n + 1)}; used = arb(0)
        ca, cb = th.cos()**2, th.sin()**2
        ca = arb(0).union(arb(ca.upper())) if ca.lower() < 0 else ca; cb = arb(0).union(arb(cb.upper())) if cb.lower() < 0 else cb
        YC, used, _ = WT.alloc(dS, CC, j, chi=ca, q=q, foot=(M1r, etap), YC=YC, used=used)
        for k in range(n + 1): YC[k] = YC[k] + ca*dS['YC'][k]
        used = used + ca*dS['used']
        dd = dO if route == 'O' else dS
        YC, used, _ = WT.alloc(dd, CO, j, chi=cb, q=q, foot=None, YC=YC, used=used)
        for k in range(n + 1): YC[k] = YC[k] + cb*dd['YC'][k]
        used = used + cb*dd['used']
        YC, used, z4 = halves(dd, dO, cb, q, YC, used, on)
        return YC, used, z4
    res = {}
    for route in ('O', 'S'):
        for on in (False, True):
            for N in (64, 512, 4096):
                supY = arb(0); supr = [0.0]*(j + 1); minav = None; maxz4 = 0.0; ok_b = True; arg = None; supYC = [0.0]*(n+1)
                for i in range(N):
                    t = (arb(i)/N).union(arb(i + 1)/N)
                    YC, used, z4 = cell(t, route, on)
                    if f(YC[j + 1]) > f(supY): supY = arb(YC[j + 1].upper()); arg = (i + 0.5)/N
                    for k in range(n + 1): supYC[k] = max(supYC[k], f(YC[k]))
                    avail = 2 - (used + z4)/amin_s - rreq_s
                    minav = avail.lower() if minav is None or not (avail.lower() >= minav) else minav
                    maxz4 = max(maxz4, f(z4/amin_s))
                    if not math.isfinite(float(avail.lower())) or avail.lower() <= 0: ok_b = False; continue
                    bc = A(Q_(math.floor(float(avail.lower())*10**6) - 1, 10**6)); assert (bc - avail).upper() <= 0
                    y = ya*(t*ell).exp(); G = WT.ghat(YC, j, Yt2, arb(0), arb(0), bc, amin_s)
                    for k in range(j + 1): supr[k] = max(supr[k], f(y**-4*G[k]/(e28*Gc[k])))
                okY = (supY - Yt2).upper() <= 0
                key = '%s/%s/N%d' % (route, 'halves' if on else 'chain', N)
                res[key] = dict(supY=f(supY), argmax_t=arg, Ytilde_O=float(Yt2.lower()), okY=bool(okY), room_Y=float(((Yt2 - supY)/supY).lower()),
                                supYC=supYC, budget_ok=ok_b, min_avail=float(minav), z4_half_over_amin_s=maxz4, rate_ratio=supr, rate_ok=all(r < 1 for r in supr))
                print('level %d %-16s supY %.9g  Ytilde_O %.9g  okY %s room %.3e | min avail %.6f (z4 half <= %.5f) | rate ratios %s' %
                      (j, key, f(supY), float(Yt2.lower()), bool(okY), res[key]['room_Y'], float(minav), maxz4, ['%.3g' % r for r in supr]), flush=True)
    if j == 2:  # regression vs chain zone: route O / chain / N64 supY vs transition2.partition.supY (agreement 7.4e-11 only: 64-cell wide balls,
        # 30-bit radius rounding is operation-order sensitive, cf. U0_REPORT 'Observation'; tolerance 1e-9; N >= 512 results do not depend on it)
        assert abs(res['O/chain/N64']['supY']/f(CW['transition2']['partition']['supY']) - 1) < 1e-9, (res['O/chain/N64']['supY'], f(CW['transition2']['partition']['supY']))
    res['data'] = dict(YC_base={nm: {k: f(d['YC'][k]) for k in range(n + 1)} for nm, d in (('C', dC), ('S', dS), ('O', dO))},
                       L4={nm: {str(r): f(v) for r, v in d['L4'].items()} for nm, d in (('C', dC), ('S', dS), ('O', dO))},
                       S33={nm: f(d['S33']) for nm, d in (('C', dC), ('S', dS), ('O', dO))},
                       used_over_amin={nm: f(d['used']/d['amin']) for nm, d in (('C', dC), ('S', dS), ('O', dO))},
                       Yo_plateau=f(YCo[j + 1]), plateau1=f(Yt1), plateau_O=f(Yt2), rreq_s=f(rreq_s))
    OUT['levels'][str(j)] = res
ins = [C + '/rigor/weights_t2.py', C + '/rigor/arlib.py', C + '/out/weights_t2.json', C + '/base_ibp/rigor/tables_exact.pkl', C + '/base_ibp/rigor/weights_exact.py', os.path.abspath(__file__)]
OUT['args'] = dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'V36_VER', 'V36_R3', 'V36_R2')},
                   inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in ins})
json.dump(OUT, open(HERE + '/out/l2_kill.json', 'w'), indent=1, sort_keys=True)
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
