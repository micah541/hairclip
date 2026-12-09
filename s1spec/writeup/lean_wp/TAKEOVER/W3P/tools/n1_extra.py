#!/usr/bin/env python3
"""W3P N-1 extra (optional, belt and braces): DIRECT stage checks of the certificate recursion on the actual pinned objects,
   chi_k + Dat_k == J((1+E)s) dJ(chi_{k-1} + Dat_{k-1})   for one (code, k) given on the command line (exact cancel, trig atoms independent).
This mechanically confirms, at k = 3 (n1_chart) and k = 3, 4 (chart4_shell), the [D] lemma (J o d/ds = dJ o J) that n1_sym.py proves on generators.
usage: n1_extra.py {n1|c4} K      -> out/n1_extra_<code>_k<K>.json"""
import sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as G
import sympy as sp
code, K = sys.argv[1], int(sys.argv[2])
T0 = time.time(); rss = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
N1PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py'
C4PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/code/chart4_shell.py'
ARGS = G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'common.py'), N1PY, C4PY], required_pinned=[N1PY, C4PY])


def segment(path, first, last):
    L = open(path, encoding='utf-8').read().split('\n')
    i = next(n for n, l in enumerate(L) if l.startswith(first)); j = next(n for n, l in enumerate(L) if n >= i and l.startswith(last))
    return '\n'.join(L[i:j + 1])


class _T:
    @staticmethod
    def s(): return time.time() - T0


if code == 'n1':
    NS = {'sp': sp}; exec(compile(segment(N1PY, "s = sp.Symbol('s', positive=True)", 'EPS_S = '), N1PY, 'exec'), NS)
else:
    NS = {'sp': sp, 'T': _T, 'rss': rss, 'NMAX': 4}; assert '\nNMAX = 4\n' in open(C4PY).read()
    exec(compile(segment(C4PY, "s = sp.Symbol('s', positive=True)", "b2, b3, b4, b5 = "), C4PY, 'exec'), NS)
s = sp.Symbol('s', positive=True); e0 = sp.Symbol('e0'); dd = sp.symbols('d0:7'); bu = sp.symbols('u0 b0 b1 b2 b3 b4 b5'); bb = bu[1:]
ETA_S = 2 * sp.sin(dd[0] / 2) ** 2 + bb[0] * sp.sin(dd[0]) + bu[0] * dd[1] * sp.cos(dd[0])


def dJ(ex):
    assert dd[6] not in ex.free_symbols and bu[6] not in ex.free_symbols
    return (sp.diff(ex, s) + sp.diff(ex, e0) * (-ETA_S) + sp.diff(ex, bu[0]) * bb[0] + sum((sp.diff(ex, dd[i]) * dd[i + 1] for i in range(6)), sp.Integer(0))
            + sum((sp.diff(ex, bb[i]) * bb[i + 1] for i in range(5)), sp.Integer(0)))


ST = {0: {}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}, 4: {1: 1, 2: 7, 3: 6, 4: 1}}
DAT = lambda k: bb[0] if k == 0 else sum((c * s ** m * bb[m] for m, c in ST[k].items()), sp.Integer(0))
MC = NS['to_syms']((1 + NS['Ef']) * s, 0)
print('built (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)
diff = NS['CHI'][K] + DAT(K) - MC * dJ(NS['CHI'][K - 1] + DAT(K - 1))
res = sp.cancel(sp.together(diff)) == 0
print('%s k=%d direct stage check: %s (%.0fs, %d MB)' % (code, K, res, time.time() - T0, rss()), flush=True)
out = dict(stage='W3P N-1 extra direct stage check', code=code, k=K, holds=bool(res), args=ARGS)
out['timing'] = dict(runtime_s=round(time.time() - T0, 1), maxrss_MB=rss())
print(G.dump('n1_extra_%s_k%d.json' % (code, K), out))
assert res
