#!/usr/bin/env python3
"""RC1 independent check of SA/Consts.lean (read-only): (1) every tagged literal vs its source re-read (arb string
endpoints where the JSON stores them), exact rationals; (2) EIArith at eiC; (3) SA_leaf_statement in 60-digit mpmath
at the extreme N2 (monotone), with the margins."""
import re, json
from fractions import Fraction as F
from mpmath import mp, mpf, sqrt, log
mp.dps = 60
H='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
txt=open(H+'SA/Consts.lean').read()
def arb_ends(s):
    m=re.match(r'^\[\s*([-+0-9.eE]+)?\s*(?:\+/-\s*([-+0-9.eE]+))?\s*\]$',s.strip())
    mid=F(m.group(1)) if m.group(1) else F(0); rad=F(m.group(2)) if m.group(2) else F(0)
    return mid-rad, mid+rad
def get(o,key):
    parts=key.split('.'); i=0
    while i<len(parts):
        for j in range(len(parts),i,-1):
            k='.'.join(parts[i:j])
            if isinstance(o,dict) and k in o: o=o[k]; i=j; break
            if isinstance(o,list) and j==i+1 and k.isdigit(): o=o[int(k)]; i=j; break
        else: raise KeyError(key)
    return o
L={}; n=0; bad=0; rows=[]; subulp=[]
for m in re.finditer(r'@cert file=(\S+) key=(\S+) raw=(\S+) lit=(\S+) dir=(\w+) kind=(\w+)[^\n]*-/\ndef (\w+) : ℝ := (\S+)',txt):
    f,key,raw,lit,d,kind,name,val=m.groups(); n+=1
    assert lit==val,(name,lit,val)
    o=get(json.load(open('/home/claude/'+f)),key)
    sub=False
    if isinstance(o,dict) and 'arb' in o: lo,hi=arb_ends(o['arb'])
    elif isinstance(o,dict): lo=hi=F(o.get('double',o.get('value',o.get('up'))))
    elif isinstance(o,str) and o.strip().startswith('['): lo,hi=arb_ends(o)
    elif isinstance(o,str): lo=hi=F(o)
    else:
        lo=hi=F(o)
        if F(repr(o))==F(lit) and F(lit)!=F(o): sub=True; subulp.append((name,float((F(lit)-F(o))/F(o)))); lo=hi=F(lit)
    Lq=F(lit); ok=(Lq>=hi) if d=='up' else (Lq<=lo)
    slack=float((Lq-hi)/hi) if d=='up' and hi!=0 else (float((lo-Lq)/lo) if lo!=0 else None)
    if not ok: bad+=1; print('BAD',name,lit,d,float(lo),float(hi))
    rows.append((name,d,slack)); L[name]=mpf(lit)
print('SA tagged literals',n,'bad',bad); print('literal = decimal text of a JSON double (differs from the double by sub-ulp):',subulp)
print('relative slack: min %.2e  median %.2e  max %.2e'%(min(s for _,_,s in rows if s is not None), sorted(s for _,_,s in rows if s is not None)[len(rows)//2], max(s for _,_,s in rows if s is not None)))
print('slack < 1e-12:',sum(1 for _,_,s in rows if s is not None and s<1e-12),'of',n)
print({nm:'%.1e'%s for nm,_,s in rows if nm in('gp0','gp2','F2_0','Dsrc2','Ds2','G21','kap22','kappaJ','J0','s4','peak','sI1','M1ver','chiR0','XR3','b32R','eR','dR1','dC1','dW0','N2_2','kap02','abar','betabar')})
# ---- EIArith at eiC
C={m.group(1):F(m.group(2)) for m in re.finditer(r'^\s+(\w+) := ([0-9.eE+-]+)\s+--',open(H+'EIS/Const.lean').read(),re.M)}
print('EIArith: 2*PSI1<=two_PSI1',2*C['PSI1']<=C['two_PSI1'],' IR_kU<1',C['IR_kU']<1,' (1-kU)^-1<=QUF',1/(1-C['IR_kU'])<=C['QUF'], ' slack %.2e'%float(C['QUF']-1/(1-C['IR_kU'])))
# ---- leaf
g=lambda *a:[L[x] for x in a]
gp=g('gp0','gp1','gp2'); F2=g('F2_0','F2_1','F2_2'); Ds=g('Ds0','Ds1','Ds2'); Dsrc=g('Dsrc0','Dsrc1','Dsrc2')
Gh=[[0,0,0],[L['G10'],0,0],[L['G20'],L['G21'],0]]; kap=[[L['kap%d%d'%(i,j)] for j in range(3)] for i in range(3)]
e28=mpf(1)/28**4; ac=1/(1+mpf('0.11')**2)**2; r=[mpf(1249)/1000,mpf(1249)/1000,mpf(1)/1000]
HO=[mpf('1e-8')+mpf('1e-6'),mpf('1e-6')+mpf('5e-6'),mpf('1e-3')+mpf('1e-5')]
def rsup(gp,F2,A): return A+2*(F2/gp**2)+2*(sqrt(F2)/gp)*sqrt(A+F2/gp**2)
def Eh(N2):
    E=[0,0,0]
    for j in range(3):
        coup=sum(Gh[j][k]*e28*E[k] for k in range(j)); oh=sum(kap[j][k]*N2[k] for k in range(3))
        E[j]=rsup(gp[j],F2[j],HO[j]+Dsrc[j]+(coup+oh)/gp[j])
    return E
def C0(N2,k): return (Eh(N2)[k]+Dsrc[k])/(r[k]*ac)
def C1(N2,k):
    E=Eh(N2); return (2*F2[k]/gp[k]+sum(Gh[k][i]*e28*E[i] for i in range(k))+sum(kap[k][i]*N2[i] for i in range(3))+Ds[k])/(r[k]*ac)
N2s=g('N2_0','N2_1','N2_2'); N4=[mpf(4)/10,mpf(8)/10,mpf(20)]
disp=[mpf('1.2004e-6'),mpf('1.0442e-4'),mpf('0.056789')]
E=Eh(N2s); print('Eh/disp',[mp.nstr(disp[j]/E[j],10) for j in range(3)])
print('C0_0',mp.nstr(mpf('1.1328e-6')/C0(N2s,0),10),'C0_1',mp.nstr(mpf('1.6626e-4')/C0(N2s,1),10),'C1_0',mp.nstr(mpf('1.5226e-9')/C1(N2s,0),10),'C1_1',mp.nstr(mpf('5.5258e-8')/C1(N2s,1),10))
print('C0_2',mp.nstr(mpf('116.3593')/C0(N4,2),12),'C1_2',mp.nstr(mpf('0.2605999')/C1(N4,2),12),'N2sup<=4N2ref',all(N2s[k]<=N4[k] for k in range(3)))
ell=log(mpf(60)/28); c=mpf(60)/28
S0=lambda E:sqrt(c*E[0]/ell+2*sqrt(c*E[0]*c*E[1])); S1=lambda E:sqrt(c*E[1]/ell+2*sqrt(c*E[1]*(c*E[1]+c*E[2])))
p=mpf(5123)/5000; cU=mpf(816)/625; a1=mpf(3)/20000; ws=mpf(1)/524288
U=lambda y:cU*a1*mpf(y)**p
chk=[('S0+dC0<0.0153',mpf('0.0153')/(S0(disp)+L['dC0'])),('S1+dC1+chiC1<0.6',mpf('0.6')/(S1(disp)+L['dC1']+L['chiC1'])),('U60+S0<0.11',mpf('0.11')/(U(60)+S0(disp))),
     ('pU60+S1<0.52',mpf('0.52')/(p*U(60)+S1(disp))),('S1(2E)<0.148',mpf('0.148')/S1([2*x for x in disp])),
     ('ramp f',mpf('0.05')/(L['sI1']+U(28)+L['dR0']+L['chiR0'])),('ramp z0',mpf('0.02')/(L['sI1']+L['dR0']+L['chiR0'])),
     ('ramp z1',mpf('0.52')/(L['M1ver']*(28+ws)/28+L['dR1']+L['chiR1'])),('ramp yfy',mpf('0.52')/(L['M1ver']*(28+ws)/28+L['dR1']+L['chiR1']+p*U(28)))]
for a,b in chk: print(a,'margin x',mp.nstr(b,8))
