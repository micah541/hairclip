"""probe: level-2 classify_x item kinds per region (chain At, float), read-only."""
import sys, os
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd(); import arlib as L; from arlib import WX, Q_, A; os.chdir(cwd)
import weights_t2 as W2
T = WX.build_tables()
print('T keys level 2:', sorted(T[2].keys()))
for nm, box in (('core', ('11/100','52/100','1/20','1/50','52/100')), ('seg', ('15/100','52/100','8/100','161/1000','61/100')), ('O', ('1/2','1','162/1000','331/500','1166/1000'))):
    R = W2.Reg(nm, *box); lv = R.level(T, 2)
    print(nm, 'YC', {k: float(v.upper()) for k, v in lv['YC'].items()}, 'used', float(lv['used'].upper()), 'L4', {k: float(v.upper()) for k, v in lv['L4'].items()}, 'S33', float(lv['S33'].upper()))
    kinds = {}
    for it in WX.classify_x(T, 2, R.z1q, R.At, M0zq=R.z0q):
        key = (it[0],) + ((it[1], it[2]) if it[0] == 'P' else ((it[1],) if it[0] == 'L4' else ()))
        kinds[key] = kinds.get(key, 0) + 1
    print('  kinds', sorted(kinds.items(), key=str))
