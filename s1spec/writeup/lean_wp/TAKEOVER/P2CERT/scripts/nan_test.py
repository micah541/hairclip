"""negative tests of the finiteness guards: every one must raise.  usage: nan_test.py"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
nan = arb('nan'); inf = arb('inf'); r = {}
def t(name, f):
    try: f(); r[name] = 'NOT refused'
    except ArithmeticError: r[name] = 'refused'
t('addrad nan radius', lambda: T.addrad(arb(1), nan)); t('addrad nan centre', lambda: T.addrad(nan, arb(1))); t('addrad inf', lambda: T.addrad(arb(1), inf)); t('addrad 0 radius, nan centre', lambda: T.addrad(nan, arb(0)))
t('tsup_sub', lambda: T.tsup_sub(arb_poly([nan, 1]), -1, 1, 4)); t('up', lambda: up(nan)); t('dn', lambda: dn(inf)); t('fmax', lambda: fmax([arb(1), nan])); t('fmin', lambda: fmin([nan, arb(1)])); t('amax', lambda: amax(arb(1), nan)); t('amax none', lambda: amax(None, nan))
t('inside tp (ttrunc)', lambda: T.ttrunc(arb_poly([1, 1, nan]), 1))
print(json.dumps(r, indent=0)); json.dump(dict(all=all(v == 'refused' for v in r.values()), tests=r), open(os.path.join(OUT, 'nan_test.json'), 'w'), indent=0)
