#!/usr/bin/env python3
"""Diagnostic of the chain finding (weights_t2.alloc, S33 products): sympy Q_(3,2), Q_(1,2) times an arb ball gives a sympy Float of the ball's
MIDPOINT (radius dropped), which arb then reads as an exact 15-digit decimal.  On point data (chi = 1, q = 0) this is a ~1e-16 rounding; on cell
balls (t-cells of the transition zones, where chi, q, the S33 weight rise are wide balls) the enclosure is lost.
Chain mode (chain F1 sups, exact ln 2 / pi, arb prec 200), level 2, the chain's own 64-cell zones of weights_t2.main():
  [50,60] (S33 weight rises w_c -> w_s; 'one'), [250,350] chain route (side b = O data, no halves) -- sup of the z_3^2 coefficient with
  weights_t2.alloc (chain) and with alloc_arb (the same code with the two constants as arb).  Read-only on the chain; writes out/diag_alloc_float.json."""
import os, sys, json, hashlib, platform
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_d1export_L2'
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor')
_cwd = os.getcwd()
import arlib as L                       # noqa: E402
from arlib import WX, A, Q_, arb        # noqa: E402
import weights_t2 as WT                 # noqa: E402
os.chdir(_cwd)
def alloc_arb(data, C_, j, chi=arb(1), q=arb(0), foot=None, YC=None, used=None):     # = l2tree.alloc_arb (weights_t2.alloc with arb constants)
    n = j + 2; M1 = data['M1']; fw = arb(0)
    sc = chi.sqrt() if chi.lower() > 0 else arb(0).union(arb(chi.upper()).sqrt())
    YC = YC if YC is not None else {k: arb(0) for k in range(n + 1)}; used = [used if used is not None else arb(0)]
    def prod(c, a, x, b, y, key):
        ar, br, am = C_[key]
        if x == n: a, x, b, y, ar, br = b, y, a, x, br, ar
        if y == n:
            d = A(WT.DFRAC)*am/(br*br); used[0] += d*b*b; YC[x] += c*c*a*a/(4*d)
        else:
            mu = br/ar; YC[x] += c*mu*a*a/2; YC[y] += c*b*b/(2*mu)
    for r, W_ in data['L4'].items():
        Wc = W_*sc
        prod(3, Wc, r, M1*sc, 3, ('L4', r, 3)); prod(1, Wc, r, M1*(WT.KAP*sc + q), 2, ('L4', r, 'k'))
        if foot is not None:
            M1r_, etap_ = foot; cf = 2*M1r_*etap_; Wr = C_[('foot', r)]; D_ = A(WT.DEL[3] if r == 3 else WT.DEL[2])
            YC[r] += cf*D_*Wc*Wc/Wr; fw += cf*Wr/(4*D_)
    if data['S33'] > 0:
        w = data['S33']; gq = (WT.KAP*sc + q)*w + sc*data.get('S33p', arb(0)); wz = sc*w; X3 = M1*sc; X2 = M1*(WT.KAP*sc + q)
        h32, h12 = A(Q_(3, 2)), A(Q_(1, 2))
        prod(h32, X3, 3, gq, 3, ('S33', 33)); prod(h32, X3, 3, wz, 4, ('S33', 34))
        prod(h12, X2, 2, gq, 3, ('S33', 23)); prod(h12, X2, 2, wz, 4, ('S33', 24))
        if foot is not None:
            M1r_, etap_ = foot; cf = M1r_*etap_; gr = C_[('S33', 'foot3')]; D_ = A(WT.DEL[3])
            YC[3] += cf*D_*gq*gq/gr; fw += cf*gr/(4*D_)
            dl = C_[('S33', 'foot4')]; used[0] += dl*wz*wz; fw += cf*cf/(4*dl)
    return YC, used[0], fw
T = WX.build_tables(); j = 2; n = 4
RC = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100'); RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
dC, dS, dO = RC.level(T, j), RS.level(T, j), RO.level(T, j)
for d_, R_ in ((dC, RC), (dS, RS), (dO, RO)): d_['M1'] = R_.M1; d_['amin'] = R_.amin
CC, CO = WT.piece_constants([dC, dS], j), WT.piece_constants(dO, j)
etap = A(Q_(15, 8))/arb(2).log(); M1r = A(Q_(52, 100)); PI = arb.pi()
CW = L.load(C + '/out/weights_t2.json')['levels']['2']
wc, ws = dC['S33'], dS['S33']
def dW(t, ell):
    d_ = dict(dC); d_['S33'] = wc + (ws - wc)*WT.S_(t); d_['S33p'] = abs(ws - wc)*abs(WT.S1_(t))/ell; return d_
def supY(ya, yb, parts, fn, NC=64):
    ell = (A(yb)/A(ya)).log(); best = arb(0)
    for i in range(NC):
        t = (arb(i)/NC).union(arb(i + 1)/NC); th = PI/2*WT.S_(t); qv = PI*abs(WT.S1_(t))/ell
        YC = {k: arb(0) for k in range(n + 1)}
        for (dd_, C_, ft, side) in parts:
            if callable(dd_): dd_ = dd_(t, ell)
            if side == 'one': chi, q = arb(1), arb(0)
            else:
                c_ = th.cos()**2 if side == 'a' else th.sin()**2
                chi = arb(0).union(arb(c_.upper())) if c_.lower() < 0 else c_; q = qv
            YC, _, _ = fn(dd_, C_, j, chi=chi, q=q, foot=ft, YC=YC)
            for k in range(n + 1): YC[k] = YC[k] + chi*dd_['YC'][k]
        best = max(best, YC[3].upper())
    return arb(best)
OUT = {}
for nm, ya, yb, parts, ch in (('S33_50_60', 50, 60, [(dW, CC, (M1r, etap), 'one')], CW['transition1']['partition']['supY']),
                              ('chi_250_350_chain_route', 250, 350, [(dS, CC, (M1r, etap), 'a'), (dO, CO, None, 'b')], CW['transition2']['partition']['supY'])):
    a_ = supY(ya, yb, parts, WT.alloc); b_ = supY(ya, yb, parts, alloc_arb)
    OUT[nm] = dict(chain_json_supY=float(ch.upper()), with_weights_t2_alloc=float(a_.upper()), with_alloc_arb=float(b_.upper()),
                   rel_excess=float(((b_ - a_)/a_).upper()), plateau=dict(S33_50_60=float(CW['Ytilde']['plateau1'].upper()), chi_250_350_chain_route=float(CW['Ytilde']['plateau_O'].upper()))[nm])
    print(nm, OUT[nm], flush=True)
ins = [C + '/rigor/weights_t2.py', C + '/rigor/arlib.py', C + '/out/weights_t2.json', C + '/base_ibp/rigor/tables_exact.pkl', os.path.abspath(__file__)]
OUT['args'] = dict(argv=['tools/diag_alloc_float.py'], python=sys.version.split()[0], platform=platform.platform(), env={k: os.environ.get(k) for k in ('PYTHONHASHSEED',)},
                   inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in ins})
json.dump(OUT, open(HERE + '/out/diag_alloc_float.json', 'w'), indent=1, sort_keys=True)
