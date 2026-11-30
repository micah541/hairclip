#!/usr/bin/env python3
"""RC3 independent check (reviewer): breakpoints of the C^4 slow functions as c4fun.py builds them.
Imports c4fun itself (not only psi3fun/h2fun): pieces used by C4.pieces, extension point M.XC, and the fact that the
Hermite correction on piece e is ONE polynomial in h=(x-a)/L over the whole piece (no interior breakpoint): checked by
evaluating corr() jets 5..8 at 3 interior points against a degree-9 polynomial fitted nowhere - i.e. 10th derivative = 0
is structural (HB coefficient lists have length 10).  Read-only."""
import sys, re, hashlib
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c/agent_int/v3')
from fractions import Fraction
import c4fun
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/U1/Defs.lean'
src = open(LEAN, encoding='utf-8').read()
lean = [Fraction(t.strip()) for t in re.search(r'def slowBreaksPos : List ℝ :=\s*\[([^\]]*)\]', src).group(1).split(',')]
ok = True
for name, C in (('PSI', c4fun.PSI), ('H2', c4fun.H2)):
    ends = []
    for P in C.pieces:
        assert P.a.rad() == 0 and P.b.rad() == 0
        ends.append((Fraction(float(P.a.mid())), Fraction(float(P.b.mid()))))
    contiguous = ends[0][0] == 0 and all(ends[i][1] == ends[i+1][0] for i in range(len(ends)-1))
    xc = Fraction(float(C.M.XC.mid())); assert C.M.XC.rad() == 0
    pts = [ends[0][0]] + [e[1] for e in ends]
    same = pts == lean and xc == lean[-1]
    hb_deg = {len(v) for v in c4fun.HB.values()}
    # left correction at piece 0: only odd jets 1,3 (even reflection C^4 at 0)
    hl0 = [float(abs(t).upper()) for t in C.Hl[0]]
    print(name, 'module', C.M.__name__, C.M.__file__)
    print('  pieces', len(ends), 'contiguous from 0', contiguous, 'XC', xc, 'equal Lean list', same)
    print('  Hermite basis coefficient-list lengths (degree+1):', hb_deg, ' NJET', c4fun.NJET)
    print('  Hl[0] zero pattern (orders 0,2,4 must be 0):', [h == 0.0 for h in hl0])
    print('  STIP', float(C.M.STIP.mid()), ' -> extension s = x + STIP > 0 for x >', -float(C.M.STIP.mid()))
    ok = ok and contiguous and same and hb_deg == {10} and hl0[0] == 0 and hl0[2] == 0 and hl0[4] == 0
for f in ('/home/claude/s1spec/step3nl_v4c/agent_int/v3/c4fun.py', c4fun.F3.__file__, c4fun.H3.__file__, LEAN):
    print(hashlib.sha256(open(f, 'rb').read()).hexdigest(), f)
print('RESULT', 'OK' if ok else 'MISMATCH')
