import os, sys
sys.dont_write_bytecode = True
CH = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain'; C = CH + '/t2_A'
sys.path.insert(0, C + '/rigor')
sys.argv = ['assembly_rep.py', '--hjw', C + '/out/hjw_rep.json', '--dprof', '/home/claude/s1spec/step4/p2/out_v33/b0_dprof.json', '--chart', CH + '/n1/out/n1_chart_fin13v4c.json']
cwd = os.getcwd()
import arlib as L
from arlib import WX, Q_, arb
import ramp_rep as RRM, outer_L2 as OLM
os.chdir(cwd)
T = WX.build_tables()
print('T[0]:')
for pr, mons in T[0].items(): print('  ', pr, dict(mons))
At = L.at_eval(OLM.M0o, OLM.M1o, OLM.Uo)
for key in sorted(At):
    if key[1] <= 2: print('At_O', key, {X: v.str(8) for X, v in At[key].items()})
Atr = L.at_eval(RRM.M0R, RRM.M1R, RRM.UR); Abr = L.ab_honest(Atr)
for key in sorted(Atr):
    if key[1] <= 2: print('At_R', key, {X: v.str(8) for X, v in Atr[key].items()}, 'Ab', Abr[key].str(8))
jf, cls = RRM.level_terms(0, T, Atr, Abr, 'J')
for k, v in jf.items(): print('jf', k, [(c.str(8), kk) for c, kk in v])
for k, v in cls.items(): print('cls', k, [(e['c'].str(8), e['k'], e['i'], e['R'], e['X'], e['pr']) for e in v])
co = OLM.level_classes(0, T, At)
for k, v in co.items(): print('ocls', k, [(e['c'].str(8), e['k'], e['i'], e['R'], e['X'], e['pr']) for e in v])
print('SUPLOW', RRM.SUPLOW, 'SUP', OLM.SUP, 'M', RRM.M0R, RRM.M1R, RRM.UR, OLM.M0o, OLM.M1o, OLM.Uo)
import resource; print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
