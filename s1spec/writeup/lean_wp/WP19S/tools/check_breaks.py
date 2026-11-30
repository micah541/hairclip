#!/usr/bin/env python3
"""WP-19-S fidelity check: the Lean breakpoint list `slowBreaksPos` (CWFlow/Hairclip/U1/Defs.lean) against the
piece endpoints of psi3fun/h2fun (the modules wrapped by step3nl_v4c/agent_int/v3/c4fun.py) and the extension point XC.
Read-only. usage: python3 check_breaks.py"""
import sys, re, hashlib
from fractions import Fraction
sys.path.insert(0, '/home/claude/s1spec/step3nl'); sys.path.insert(0, '/home/claude/s1spec/step3')
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/U1/Defs.lean'
C4 = '/home/claude/s1spec/step3nl_v4c/agent_int/v3/c4fun.py'
import psi3fun as F3, h2fun as H3
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
src = open(LEAN, encoding='utf-8').read()
m = re.search(r'def slowBreaksPos : List ℝ :=\s*\[([^\]]*)\]', src)
lean = [Fraction(t.strip()) for t in m.group(1).split(',')]
ok = True
for M in (F3, H3):
    ends = sorted({Fraction(str(float(P.a.mid()))) for P in M.PIECES} | {Fraction(str(float(P.b.mid()))) for P in M.PIECES})
    exact = all(P.a.rad() == 0 and P.b.rad() == 0 for P in M.PIECES) and M.XC.rad() == 0
    xc = Fraction(str(float(M.XC.mid())))
    pieces = [(Fraction(str(float(P.a.mid()))), Fraction(str(float(P.b.mid())))) for P in M.PIECES]
    contiguous = all(pieces[i][1] == pieces[i + 1][0] for i in range(len(pieces) - 1)) and pieces[0][0] == 0
    same = ends == lean and xc == lean[-1] and pieces[-1][1] == xc
    print(M.__name__, M.__file__, 'sha256', sha(M.__file__))
    print('  pieces', len(pieces), 'contiguous from 0:', contiguous, 'exact endpoints:', exact, 'XC =', xc)
    print('  endpoints', [str(e) for e in ends])
    print('  equal to Lean slowBreaksPos (and XC = last):', same)
    ok = ok and same and contiguous and exact
print('c4fun', C4, 'sha256', sha(C4))
print('Lean', LEAN, 'sha256', sha(LEAN))
print('Lean slowBreaksPos', [str(e) for e in lean])
print('RESULT', 'OK' if ok else 'MISMATCH')
sys.exit(0 if ok else 1)
