"""Exact replay of the refinement (all in int / Fraction).  argv: nu [outfile]
u* = (k,m,p,q) of S1, eps* = em + d (ep-em), d in [0,1]:  u* = (1-d) PM + d PP + e, |e| <= W (per piece).  Tip equations m = q = 0 -> |d-d0| <= dd, |tau-tau0| <= dt.
Result per piece i: |u* - ((1-d0) PM + d0 PP)| <= rad_i.  Scale 2^-150."""
import sys,json; from fractions import Fraction as F
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'S1EX/scripts'); import check
from check import l1,conv,padd
c=json.load(open(T+'S1EX_L/out/cert_trunc.json')); B=150; b=2**B; PM,PP=c['Pm'],c['Pp']; nu=int(sys.argv[1]); LR=60; RR=F(b,2**LR); KD=40   # d0 = D0/2^KD
up=lambda x:-((-F(x).numerator)//F(x).denominator); ev=lambda L,t:sum(x*t**k for k,x in enumerate(L)); der=lambda L:[n*x for n,x in enumerate(L)][1:]
def sub(y,x): return padd(y,[-z for z in x])
def mix(i):
    a,p=PM[i],PP[i]; V=[sub(y,x) for x,y in zip(a,p)]; dM,dP=check.defect(a,3,B),check.defect(p,3,B); d=[max(x,y) for x,y in zip(dM,dP)]
    d[2]+=(l1(V[0])*l1(V[3])+3)//4; d[3]+=(l1(V[0])*l1(V[2])+3)//4
    return d,[max(l1(x),l1(y)) for x,y in zip(a,p)],[l1(v) for v in V]
def rhs(E,W,d,l):
    h=F(1,4*nu); K,M,P,Q=l; AW=[W[1],F(W[2])/4,(Q*W[0]+(K+RR)*W[3])/b,(P*W[0]+(K+RR)*W[2])/b]; dd=[F(d[0]),F(d[1],4),F(d[2],b),F(d[3],b)]
    return [E[j]+h*(AW[j]+dd[j]) for j in range(4)]
def run(E):
    Ws=[]; info=[]
    for i in range(115):
        d,l,v=mix(i); row=[]; info.append((d,l,v))
        for _ in range(nu):
            W=[F(x) for x in E]
            for it in range(60): W=[F(up(y*(1+F(1,2**30)))+1) for y in rhs(E,W,d,l)]
            W=[int(x) for x in W]; r=rhs(E,W,d,l); assert all(r[j]<W[j] for j in range(4)) and 0<min(W) and max(W)<=RR; row.append(W); E=W
        Ws.append(row)
    return Ws,info
if __name__=='__main__':
    em,ep=[F(int(c[k][0]),int(c[k][1])) for k in ('em','ep')]; Y=[F(y,2**200) for y in c['Yq200']]
    E0=[max(up(abs(F(ev(P[0][j],-1))-b*e*Y[j])+c['es'][j]) for P,e in ((PM,em),(PP,ep))) for j in range(3)]+[max(up(abs(F(ev(P[0][3],-1))-b*F(3375,128))+c['es'][3]) for P in (PM,PP))]
    print('E0',E0,'es',c['es']); Ws,info=run(E0); W=Ws[-1][-1]; a,p=PM[114],PP[114]; V=[sub(y,x) for x,y in zip(a,p)]
    # Newton for (d,tau) in Fractions
    d=F(1,2); t=F(c['taum'],2**60)
    for it in range(4):
        P=[padd(x,[d*z for z in v]) for x,v in zip(a,V)]; f=[ev(P[1],t),ev(P[3],t)]; J=[[ev(V[1],t),ev(der(P[1]),t)],[ev(V[3],t),ev(der(P[3]),t)]]; det=J[0][0]*J[1][1]-J[0][1]*J[1][0]
        d-=(f[0]*J[1][1]-J[0][1]*f[1])/det; t-=(J[0][0]*f[1]-J[1][0]*f[0])/det; d=F(round(d*2**80),2**80); t=F(round(t*2**80),2**80)
    D0=F(round(d*2**KD),2**KD); T0=F(round(t*2**80),2**80); P=[padd(x,[D0*z for z in v]) for x,v in zip(a,V)]
    print('d0',float(D0),D0,'tau0',float(T0),'sigtip',float(F(3375,128)-F(229,8)-T0/8)); f=[ev(P[1],T0)/b,ev(P[3],T0)/b]; print('residuals m,q',[float(x) for x in f])
    # slopes over |tau-tau0|<=2^-36 (sigma box 4e-13*8=3.2e-12 plus offset), all d in [0,1]
    rho=F(1,2**36); sl={}
    for j in (1,3):
        lo=[]; 
        for Q in (a,p):
            q=der(Q[j]); q2=l1(der(q)); z=ev(q,T0); lo+=[(z-q2*rho)/b,(z+q2*rho)/b]
        sl[j]=(min(lo),max(lo))
    v1,v3=ev(V[1],T0)/b,ev(V[3],T0)/b; w1,w3=F(W[1],b),F(W[3],b); r=[sl[1][i]/sl[3][k] for i in (0,1) for k in (0,1)]; rl,rh=min(r),max(r)
    # dd (V1 - r V3) = -(e1+f1) + r (e3+f3)
    G=[v1-x*v3 for x in (rl,rh)]; assert G[0]*G[1]>0; dd=(w1+abs(f[0])+max(abs(rl),abs(rh))*(w3+abs(f[1])))/min(map(abs,G)); dt=(abs(v3)*dd+w3+abs(f[1]))/min(map(abs,sl[3]))
    print('slopes',[tuple(map(float,s)) for s in sl.values()],'v1,v3',float(v1),float(v3),'G',float(G[0]),'dd %.3g dt %.3g sig rad %.3g'%(dd,dt,dt/8))
    rad=[[up(Ws[i][-1][j]+dd*info[i][2][j]) for j in range(4)] for i in range(115)]
    for i in (0,20,40,60,73,80,90,100,110,114): print(i,'%.2f'%(26.3671875-(2*i+1)/8),['%.2g'%float(F(x,b)) for x in rad[i]],'rel k %.2g'%float(F(rad[i][0],info[i][1][0])))
    if len(sys.argv)>2: json.dump(dict(nu=nu,LR=LR,E0=E0,Ws=Ws,D0=int(D0*2**KD),KD=KD,T0=int(T0*2**80),dd=[str(dd.numerator),str(dd.denominator)],dt=[str(dt.numerator),str(dt.denominator)],rad=rad),open(sys.argv[2],'w'))
