"""D3 probe (float/arb, read-only on chain): outer_L2.level_classes at j=2 as coded (no 4**p) vs with the eps derivative
factor 4**p (as ramp_rep.level_terms); merged comps per class vs the NumD1L2Comps literals."""
import sys, os, re
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor'
sys.path.insert(0, C); sys.dont_write_bytecode = True
cwd = os.getcwd(); import arlib as L; import outer_L2 as OLM; import ramp_rep as RR; os.chdir(cwd)
from arlib import WX, A, Q_, arb
T = WX.build_tables(); At = L.at_eval(OLM.M0o, OLM.M1o, OLM.Uo)
def lc(j, with4p):
    n = j + 2; cls = {}
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        if j < 2 or b <= j: wts = [((a, b), 0, Q_(1))]; route = 'direct'
        elif a == b: wts = [((j, n), 0, Q_(1)), ((j, j), 2, Q_(1, 2))]; route = 'top'
        elif a == j: wts = [((j, j), 1, Q_(1, 2))]; route = '23'
        else: wts = [((a, j), 1, Q_(1)), ((a + 1, j), 0, Q_(1))]; route = 'T4'
        for (m, i, r), co in mons.items():
            if m == 0: continue
            for pr, d, v in wts:
                for p, q, u, mult in RR.leib(d):
                    R = r + u; c0 = A(v*mult*(4**p if with4p else 1)*co)
                    for X, val in At[(i, R)].items():
                        I, fac = OLM.fold(list(pr) + list(X))
                        ft = RR.top_jet(i, R, X) if sorted(I) == [2, 2, 3] and X == (3,) else None
                        cls.setdefault((I, ft), []).append((c0*val*fac, (m, q)))
    return cls
def merge(l):
    acc = {}
    for c, k in l: acc[k] = acc.get(k, arb(0)) + abs(c)
    return {k: float(v.upper()) for k, v in sorted(acc.items())}
src = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/NumD1L2Comps.lean').read()
lit = {}
for m in re.finditer(r'def c_F4_outer_2_(\w+) : Comps := \[(.*)\]', src):
    lit[m.group(1)] = {(int(a), int(b)): float(c) for a, b, c in re.findall(r'\((\d+), (\d+), ([0-9.e+\-]+)\)', m.group(2))}
for w4 in (False, True):
    cl = lc(2, w4); print('== with 4**p' if w4 else '== as coded')
    for (I, ft), l in sorted(cl.items(), key=lambda kv: str(kv[0])):
        print(I, ft, merge(l))
for k, v in lit.items(): print('lit', k, v)
