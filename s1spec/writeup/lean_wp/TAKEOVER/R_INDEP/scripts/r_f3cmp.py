import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from bx import *
import f3 as FF
AD=FF.AD; SCc=FF.SC
print('SC',SCc,'lam',AD.lam.str(20))
T0=8.0-0; import re
src=open('/home/claude/s1spec/step3nl_v4c/agent_mod/ibp/ibp_boxes.py').read() if os.path.exists('/home/claude/s1spec/step3nl_v4c/agent_mod/ibp/ibp_boxes.py') else ''
T0=2884857583980813/281474976710656
def I(lo,hi): return arb(lo).union(arb(hi))
rows=[]
for line in open('/home/claude/s1spec/step3/outA5.txt'):
    tag=line[:2]
    if tag not in('MB','MC'): continue
    v=list(map(float,line.split()[1:])); h=[(v[2+2*i],v[3+2*i]) for i in range((len(v)-2)//2)]
    if tag=='MB': ws=h[5:9]; x0,x1=(32-v[1]),(32-v[0]); x0=Q(x0)-sig;x1=Q(x1)-sig
    else: ws=h[9:13]; cc=(8-sig)/Q(T0); x0=cc*(Q(T0)-Q(v[1])); x1=cc*(Q(T0)-Q(v[0]))
    rows.append((tag,x0,x1,ws))
print(len(rows))
# scale: from tip row
def val(x,sc):
    s=AD(ser(x,4)); r=1/rho(x); f=[1,1,2,6]; return [s[j]*f[j]*r*sc for j in range(4)]
tip=rows[-1]; print('tip row',tip[0],float(tip[1]),float(tip[2]),tip[3])
for sc in (SCc,):
    bad=[0]*4; mxr=[0]*4; n=0; ex=[]
    for tag,x0,x1,ws in rows:
        x=arb(((x0+x1)/2).mid());
        if not bool(x>0): continue
        n+=1; V=val(x,sc)
        for j in range(4):
            lo,hi=ws[j]; mid=(lo+hi)/2; rad=(hi-lo)/2; d=abs(float(V[j]-Q(mid)))
            q_=d/rad if rad else 9e9
            if q_>1: bad[j]+=1; ex.append((tag,float(x),j,float(V[j]),lo,hi))
            mxr[j]=max(mxr[j],q_)
    print('rows',n,'midpoint outside',bad,'max |own-mid|/rad',mxr); print(ex[:4]); print(ex[-4:])
# relative difference to centre and widths by region, best scale
import numpy as np
for X in (0.1,1,3,6,10,15,20,25,30,33.5):
    r=min(rows,key=lambda r:abs(float((r[1]+r[2])/2)-X)); x=arb(((r[1]+r[2])/2).mid()); V=val(x,SCc); print(X,r[0],[('%.6e'%float(V[j]),'%.2e'%(float(V[j])-(r[3][j][0]+r[3][j][1])/2),'rad %.1e'%((r[3][j][1]-r[3][j][0])/2)) for j in range(4)])
