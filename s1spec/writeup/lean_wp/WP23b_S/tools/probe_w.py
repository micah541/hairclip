"""probe: symbolic level-2 L4/S33 weights (classify_x with symbolic At), read-only."""
import sys, os
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd(); import arlib as L; from arlib import WX, Q_, A; os.chdir(cwd)
import sympy as sp
T = WX.build_tables()
Asym = L.asym(Q_(1, 20))[0]
print('Asym keys', sorted(Asym.keys())[:40])
for key in [(2, 0), (2, 1), (1, 1), (0, 2), (2, 3), (0, 3)]:
    print(key, {X: v for X, v in Asym[key].items() if X})
# classify symbolic: W[zk] = sum co * At[(i,r)][zk]
n = 4
for (a, b), mons in sorted(T[2].items()):
    if (a, b) == (n, n): continue
    W = {}
    for (m, i, r), co in mons.items():
        for zk, lst in Asym[(i, r)].items():
            if zk: W[zk] = W.get(zk, 0) + sp.Integer(1)*co*sum(sp.Abs(c.as_coeff_Mul()[0])*c.as_coeff_Mul()[1] for c in lst)
    for X, w in W.items():
        R = sorted([x for x in (a, b) if x >= 2] + list(X)); lows = [x for x in (a, b) if x < 2]
        print((a, b), X, 'R', R, 'lows', lows, sp.nsimplify(sp.expand(w)))
