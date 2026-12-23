"""cert for the TRUNCATED tail (review R_S1EX F-2, F-3). python3 -I make_cert.py
Same polynomials as cert_mu15_8.json (sha asserted); start errors enlarged by alpha, W recomputed; alpha, varrho, H, Yq, start errors stored."""
import sys,json,hashlib,os
H=os.path.dirname(os.path.abspath(__file__)); D=os.path.join(H,'../../S1EX'); sys.path.insert(0,os.path.join(D,'scripts'))
import check,tailgate
from fractions import Fraction as F
raw=open(os.path.join(D,'out/cert_mu15_8.json'),'rb').read(); assert hashlib.sha256(raw).hexdigest()=='23d8bc074e3845e087cb4d4841b3d6d4919bb155eff611e823438e222136d786'
c=json.loads(raw); B=150; fr=lambda k:F(int(c[k][0]),int(c[k][1])); em,ep=fr('em'),fr('ep'); mu=F(15,8); N=c['N']
z,rh,al,I,Lp=tailgate.zeta(ep,N,mu); assert z==fr('zeta') and rh==fr('varrho')
up=lambda x,k=B:-((-x.numerator*2**k)//x.denominator)
al=F(up(al,200),2**200)                       # stored literals, 2^-200 grid
I,Lp,Hh=tailgate.ineq(ep,N,al,z,rh,mu); assert all(x<1 for x in I) and max(Lp)<1
s0=3*mu**4; S=4*mu**3; A=tailgate.ans(N); sc=[F(1),mu,4*mu*mu]
Y=[sc[j]*sum(a[j]/s0**n for n,a in enumerate(A)) for j in range(3)]
Yq=[round(y*2**200) for y in Y]; assert all(abs(Y[j]-F(Yq[j],2**200))<=F(1,2**200) for j in range(3))
es=[up((al+2*z)*sc[j]+ep*F(1,2**200)) for j in range(3)]+[up(rh)]   # |U(S)_j - eps Yq_j| <= es_j/2^150 , |U(S)_3-S|<=es_3/2^150
ev=lambda L,t:sum(x*t**k for k,x in enumerate(L))
def E0(pcs,e_,wide):
    st=[F(ev(L,-1),2**B) for L in pcs[0]]; y=[F(q,2**200) for q in Yq]
    return [up(abs(st[j]-e_*y[j])+F(es[j],2**B)+(abs(y[j])*(ep-em) if wide else 0)) for j in range(3)]+[up(abs(st[3]-S)+F(es[3],2**B))]
def rec(pcs,E):
    Ws=[]
    for pc in pcs:
        d=check.defect(pc,3,B); l=[check.l1(x) for x in pc]; row=[]
        for _ in range(4):
            W=[F(x) for x in E]
            for it in range(40): W=[F(-((-x.numerator)//x.denominator)+4) for x in (x*(1+F(1,2**30)) for x in check.rhs(E,W,d,l,3,B,4))]
            W=[int(x) for x in W]; rr=check.rhs(E,W,d,l,3,B,4); assert all(rr[j]<W[j] for j in range(4)) and max(W)<=2**140
            row.append(W); E=W
        Ws.append(row)
    return Ws
c['Em'],c['Ew'],c['Ep']=E0(c['Pm'],em,0),E0(c['Pm'],em,1),E0(c['Pp'],ep,0)
c['Wm'],c['Ww'],c['Wp']=rec(c['Pm'],c['Em']),rec(c['Pm'],c['Ew']),rec(c['Pp'],c['Ep'])
q=lambda x:[str(x.numerator),str(x.denominator)]
c['alpha']=q(al); c['H']=q(Hh); c['Yq200']=Yq; c['es']=es; c['source_sha256']='23d8bc07'
out=os.path.join(H,'../out/cert_trunc.json'); os.makedirs(os.path.dirname(out),exist_ok=True); json.dump(c,open(out,'w'))
print('sha',hashlib.sha256(open(out,'rb').read()).hexdigest())
print('T1-3',[float(x) for x in I],'Lip',[float(x) for x in Lp]); print('alpha %.6g zeta %.6g rho %.6g H %.8g'%tuple(map(float,(al,z,rh,Hh)))); print('hm %.6g hp %.6g'%(float(mu*Hh),float(4*mu*mu*Hh)))
print('Yq',Yq,'es',es); 
for k in ('Wm','Ww','Wp'): print(k,[ '%.4g'%(x/2**150) for x in c[k][-1][-1]])
