#!/usr/bin/env python3
"""Independent arb re-check of the fixed-number predicate Glue.GS2Sups (psi3^, h2^ parts only; k not checked):
  [8,16.25]: |psi3| <= 140, |h2| <= 430;  [16.25,60]: |psi3| <= 2400, |h2| <= 32100;
  [0,60]: |psi3'| <= 83.4, |h2'| <= 1700.
Uses this session's c4fun.py (C^4 profiles, arb jets on balls), cells of width 1/64.  Read-only. nice 19, < 300 MB."""
import sys, json
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c/agent_int/v3')
from flint import arb, ctx
ctx.prec = 80
import c4fun as C
N = 64
def up(a): return float(abs(a).upper())
res = {}
for name, F in (('psi3', C.PSI), ('h2', C.H2)):
    s0 = {}; s1 = {}
    for i in range(60 * N):
        lo = i / N; hi = (i + 1) / N; xc = (lo + hi) / 2
        X = arb(xc, (hi - lo) / 2)
        J = F.jets_any(X, xc, 2)
        v0, v1 = up(J[0]), up(J[1])
        reg = '0-8' if hi <= 8 else '8-16.25' if hi <= 16.25 else '16.25-60'
        s0[reg] = max(s0.get(reg, 0), v0); s1['0-60'] = max(s1.get('0-60', 0), v1)
    res[name] = dict(sup=s0, dsup=s1)
print(json.dumps(res, indent=1))
ok = (res['psi3']['sup']['8-16.25'] <= 140 and res['h2']['sup']['8-16.25'] <= 430 and
      res['psi3']['sup']['16.25-60'] <= 2400 and res['h2']['sup']['16.25-60'] <= 32100 and
      res['psi3']['dsup']['0-60'] <= 83.4 and res['h2']['dsup']['0-60'] <= 1700)
print('GS2Sups (psi3/h2 parts):', 'PASS' if ok else 'FAIL')
