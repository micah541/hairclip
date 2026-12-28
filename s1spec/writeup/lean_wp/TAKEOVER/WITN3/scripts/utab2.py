"""utab.py with the table U READ from out/c6U_table.json (`python utab2.py make` writes it).  c6err.UU, WIN, VS are the values read; knots TT are the floats of c6err (printed exactly)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import utab; from utab import *
import tab
UF = os.path.join(W3OUT, 'c6U_table.json')
def ds(x): n, d = float(x).as_integer_ratio(); return '%d/2^%d' % (n, d.bit_length() - 1)
if __name__ == '__main__' and sys.argv[1:] == ['make']:
    o = dict(t=[ds(t) for t in TT], v=VS, win=[[[ds(p), ds(q), a, b, i, j] for p, q, a, b, i, j in r] for r in WIN]); json.dump(o, open(UF, 'w'), indent=0); print('written', len(TT))
def load(f=UF):
    o = json.load(open(f)); T_ = [float(tab.fr(s)) for s in o['t']]; assert all(Fr(a) == tab.fr(s) for a, s in zip(T_, o['t'])); TT[:] = T_; assert ER.TT is TT and len(TT) == NC + 1   # floats, exact
    VS[:] = o['v']; ER.UU = [[tab.A(tab.fr(s)) for s in r] for r in VS]; WIN[:] = [[(tab.fr(p), tab.fr(q), a, b, i, j) for p, q, a, b, i, j in r] for r in o['win']]
    WK[:] = [wA(t) for t in TT]; SK[:] = [1 + arb(t) ** 2 / 64 for t in TT]; WC[:] = [[wc(a, i) for i in range(NC)] for a in range(5)]; return hashlib_sha(f)
def hashlib_sha(f): import hashlib; return hashlib.sha256(open(f, 'rb').read()).hexdigest()
if not (__name__ == '__main__'): USHA = load(os.environ.get('C6U', UF))
