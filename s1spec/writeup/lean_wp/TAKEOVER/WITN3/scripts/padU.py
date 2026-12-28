"""The table U of c6U_table.json with the windows padded (R_WITN5 L-2): m, m' multiplied by 1 - 1e-6 and rounded down (14 digits), v recomputed from the printed m, m', multiplied by 1 + 1e-6 and rounded up (12 digits).  Same knots, windows, ranges.
usage: padU.py OUT"""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exbase
from utab import *
import tab
o = json.load(open(os.path.join(W3OUT, 'c6U_table.json'))); e_ = arb('1e-6'); mx = 0
for a in range(4):
    for k, r in enumerate(o['win'][a]):
        r[2], r[3] = [dn(tab.A(tab.fr(s)) * (1 - e_), 14) for s in r[2:4]]; M, M1 = [tab.A(tab.fr(s)) for s in r[2:4]]
        v = ((nF[a] / M) ** 2 / tab.A(tab.fr(r[1]) - tab.fr(r[0])) + 2 * (nF[a] / M) * (nF[a + 1] / M1)).sqrt(); n = up(v * (1 + e_), 12); mx = max(mx, float(tab.A(tab.fr(n)) / tab.A(tab.fr(o['v'][a][k])))); o['v'][a][k] = n
json.dump(o, open(os.path.abspath(A_[0]), 'w'), indent=0); print('written', len(o['t']), 'max new/old v', mx)
