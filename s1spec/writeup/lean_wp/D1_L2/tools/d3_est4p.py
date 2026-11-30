"""D3 estimate (NOT a certificate): rerun chain outer_L2.main with level_classes patched to include the eps-derivative
factor 4**p in the Leibniz expansion of the integrated-by-parts outer coefficients (as ramp_rep.level_terms does).
Output only into D1_L2/out/. Usage: python3 -B d3_est4p.py [patched|asis]"""
import sys, os
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor'
sys.path.insert(0, C); sys.dont_write_bytecode = True
cwd = os.getcwd(); import arlib as L; import outer_L2 as OLM; import ramp_rep as RR; os.chdir(cwd)
from arlib import A, Q_
mode = sys.argv[1]
def level_classes(j, T, At):
    n = j + 2; cls = {}
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        if j < 2 or b <= j: wts = [((a, b), 0, Q_(1))]; route = 'direct'
        elif a == b: wts = [((j, n), 0, Q_(1)), ((j, j), 2, Q_(1, 2))]; route = 'P(i): IBP top pair'
        elif a == j: wts = [((j, j), 1, Q_(1, 2))]; route = 'P(i): IBP (j,j+1)'
        else: wts = [((a, j), 1, Q_(1)), ((a + 1, j), 0, Q_(1))]; route = 'T4: one IBP'
        for (m, i, r), co in mons.items():
            if m == 0: continue
            for pr, d, v in wts:
                for p, q, u, mult in RR.leib(d):
                    R = r + u; c0 = A(v*mult*4**p*co)
                    for X, val in At[(i, R)].items():
                        I, fac = OLM.fold(list(pr) + list(X))
                        ft = RR.top_jet(i, R, X) if sorted(I) == [2, 2, 3] and X == (3,) else None
                        cls.setdefault((I, ft), []).append(dict(c=c0*val*fac, c_nof=c0*fac, k=(m, q), i=i, R=R, X=X, pr=pr, src=(a, b), route=route))
    return cls
if mode == 'patched': OLM.level_classes = level_classes
sys.argv = ['outer_L2.py', '--out', cwd + '/out/d3_est_outer_%s.json' % mode]
OLM.main()
