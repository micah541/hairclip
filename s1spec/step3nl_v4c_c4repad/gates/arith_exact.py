#!/usr/bin/env python3
"""Exact (Fraction) recheck of E02Arith eiC e02C, incl. E02Signs, t22/t12, IRW, and the F-3 literal."""
import re, json, sys
from fractions import Fraction as Fr
H='/home/claude/s1spec/step3nl_v4c_c4repad/shadow'
def inst(path, name):
    t=open(path,encoding='utf-8').read().replace('\r\n','\n')
    i=t.index('def %s '%name); body=t[i:]
    d={}
    for m in re.finditer(r'^  (\w+) := (-?[0-9][0-9.eE+-]*)',body,re.M):
        if m.group(1) in d: break
        d[m.group(1)]=Fr(m.group(2))
    return d
C=inst(H+'/E02S/Const.lean','e02C')
import glob
CE=None
for p in glob.glob(H+'/EIS/*.lean'):
    if re.search(r'^def eiC ',open(p,encoding='utf-8').read(),re.M): CE=inst(p,'eiC'); print('eiC from',p.split('/')[-1],len(CE))
print('e02C fields',len(C))
ok=True
def chk(name,lhs,rhs,strict=False):
    global ok
    good = lhs<rhs if strict else lhs<=rhs
    ok&=good
    room = float((rhs-lhs)/abs(rhs)) if rhs!=0 else float(rhs-lhs)
    print(('PASS' if good else 'FAIL'),name,'rel room %.3e'%room)
chk('budget<=PI3', C['N3P']*(C['OFFD']+CE['BETA0_dlead'])+Fr(1,2)*C['H33']*(C['EPS1']*C['N3E2']+C['XU3'])+(C['NEEDE']-C['MODA'])*Fr('2.5e-4'), C['PI3'])
chk('C_DR_CORE<=MODA',C['C_DR_CORE'],C['MODA']); chk('MODA<=NEEDE',C['MODA'],C['NEEDE']); chk('FNEED<=f572',C['FNEED'],C['f572'])
chk('N3P<=b752',C['N3P'],C['b752']); chk('PI3<thOmega',C['PI3'],C['thOmega'],True); chk('0<AG_MIN',Fr(0),C['AG_MIN'],True)
chk('1/AG_MIN<=CB1',1/C['AG_MIN'],C['CB1']); chk('(35/48)^2 IR<=XW^2',Fr(35,48)**2*C['IR'],C['XW_COEF']**2); chk('0<=XW',Fr(0),C['XW_COEF'])
sg=[k for k in C if re.fullmatch(r'CF[0-6]_\d{3}|C3S_\d{3}',k)]
print('sign constants',len(sg),'min',float(min(C[k] for k in sg)),'zeros',sum(C[k]==0 for k in sg)); ok&=len(sg)==149 and all(C[k]>=0 for k in sg)
chk('2.2<=t22',Fr('2.2'),C['t22']); chk('1.2<=t12',Fr('1.2'),C['t12']); chk('0<=IRW',Fr(0),C['IRW'])
# F-3
x=float.fromhex(float(-0.2561532224577463).hex())
j=open('/home/claude/s1spec/step3nl_v4c_c4repad/out/cert/step3nl_v4c/v4bcert/out/e2_consts.json').read()
m=re.search(r'lamt_residual_repr\W+-(0\.\d+)',j); print('cert repr',m.group(1))
ex=Fr(float(m.group(1))); print('LAMTabs literal == exact double of cert repr:',C['LAMTabs']==ex, ' == 576805778605229/2^51:', ex==Fr(576805778605229,2**51)); ok&=C['LAMTabs']==ex
print('ALL PASS' if ok else 'SOME FAIL'); sys.exit(not ok)
