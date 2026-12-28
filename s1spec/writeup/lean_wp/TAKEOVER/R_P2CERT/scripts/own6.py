"""own C6 numbers: lambda_1 L; base part of the ray windows with j=3 (own base, q0 from c6tip.json, theta_inf from chain.json).  xc,L,alpha are confirmed by the smallness of f-U."""
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
d=json.load(open(T+'P2CERT/out/c6tip.json')); xc,L,al=[arb(int(v))/arb(2)**80 for v in d['q0_times_2_80']]
be=arb(json.load(open(T+'S1LINK/out/chain.json'))['thinf'])-arb.pi()/2
B=Base(180,1); print('lam1*L',(B.lnlam.exp()*L).str(12),'room',(arb('6.75e-5')/(B.lnlam.exp()*L)).str(6))
th,_=cum(B.k,B.h,-arb.pi()/2); cU=arb(816)/625; pE=arb(5123)/5000
G=acb(0); Y=[];F2=[]; tot=0
from math import log
rows=[]   # (ln y, x, z0..z3)
def z(e,u):
    t=(th[e](u)-be); K=[L**(j+1)*B.kd(e,j)(u) for j in range(3)]; tt=t.sin()/t.cos(); q=1/t.cos()
    return t,tt,q,K
for e in range(B.N):
    if float(B.x[e])>760: break
    n=max(4,int(float(B.h[e]/B.x[e+1])*400)) if float(B.x[e])>10 else 8
    for i in range(n):
        a,b=arb(i)/n,arb(i+1)/n
        # position by 10-point Gauss via acb.integral
        inc=acb.integral(lambda v,_:(acb(0,1)*th[e](v)).exp(),acb(a),acb(b),abs_tol=arb(2)**-90)*B.h[e]
        gm=G+acb.integral(lambda v,_:(acb(0,1)*th[e](v)).exp(),acb(a),acb((a+b)/2),abs_tol=arb(2)**-90)*B.h[e]; G+=inc
        if float(B.x[e+1])<13: continue
        u=(a+b)/2; y=((gm-acb(xc))*(acb(0,-1)*be).exp()/L).real
        if not y>12: continue
        t,tt,q,K=z(e,u); h2=q**3*K[0]; h3=q**4*(K[1]+3*K[0]**2*tt); h4=q**5*(K[2]+10*K[0]*K[1]*tt+12*K[0]**3*tt**2+3*K[0]**3*q*q); U=cU*al*(y.log()*pE).exp()
        Z=[tt-U,y*h2-pE*U,y*h2+y*y*h3-pE**2*U,y*h2+3*y*y*h3+y**3*h4-pE**3*U]; ds=t.cos()/(L*y)*B.h[e]/n
        j=7; w=(-phi(B.x[e]+B.h[e]*u,j)).exp()*sg(B.x[e]+B.h[e]*u)**3; c3=(28*y**4*q**10*L**5/w).sqrt()
        rows.append((float(y),float(ds),[float(28/y*v*v) for v in Z],[float(v) for v in Z],float(c3)))
print('cells',len(rows),'y',rows[0][0],rows[-1][0]); 
for yy in(14,20,50,100,250,370,690):
    r=min(rows,key=lambda r:abs(r[0]-yy)); print('y %.2f f-U.. '%r[0],['%.3e'%v for v in r[3]])
S=lambda j,a,b:sum(r[1]*r[2][j] for r in rows if a<=r[0]<b)
print('h2 base',['%.4e'%S(j,14,60) for j in range(3)],'h2f base',['%.4e'%S(j,60,700) for j in range(3)])
for yw in(50,150,252.67): print('window',yw,['%.4e'%S(j,yw,1.5*yw) for j in range(4)],'sqrt M3 %.4e'%S(3,yw,1.5*yw)**.5,'c3*n3 %.4e'%(max(r[4] for r in rows if yw<=r[0]<1.5*yw)*4.96702e-8))
