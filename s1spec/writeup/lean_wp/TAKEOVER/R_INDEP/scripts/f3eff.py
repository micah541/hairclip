"""rho-norm of (checker f3 - original CAPD f3 hull midpoint) and of the hull radii, split at x=31.5. run inside a scripts copy"""
import sys,os; sys.path.insert(0,os.getcwd())
from bx import *
import f3 as FF, math
AD=FF.AD; SCc=FF.SC; T0=2884857583980813/281474976710656
tot={}
for line in open('/home/claude/s1spec/step3/outA5.txt'):
    tag=line[:2]
    if tag not in('MB','MC'): continue
    v=list(map(float,line.split()[1:])); h=[(v[2+2*i],v[3+2*i]) for i in range((len(v)-2)//2)]
    if tag=='MB': ws=h[5:9]; x0,x1=Q(32-v[1])-sig,Q(32-v[0])-sig
    else: ws=h[9:13]; cc=(8-sig)/Q(T0); x0=cc*(Q(T0)-Q(v[1])); x1=cc*(Q(T0)-Q(v[0]))
    x=arb(((x0+x1)/2).mid())
    if not bool(x>0): continue
    f=float((AD(ser(x,1))/rho(x)*SCc)[0]); lo,hi=ws[0]; c=float(chi(x)); w=float(rho(x)*(x1-x0)); r='x<31.5' if float(x)<31.5 else 'x>=31.5'
    a=tot.setdefault(r,[0,0,0]); a[0]+=w*c*c*(f-(lo+hi)/2)**2; a[1]+=w*c*c*((hi-lo)/2)**2; a[2]+=w*c*c*f*f
for r,a in tot.items(): print(r,'|own-mid| %.3e  |hull radius| %.3e  |f3| %.6e'%tuple(math.sqrt(z) for z in a))
