"""Own recheck of P1's ball norms and of the switch. CERTIFIED (arb): |e|_j; per-cell bounds of the difference P1 centre - base (Taylor models of order KT with explicit remainder) and of Phi,D;
the graph jets e..e'''' by the LINEARISED normal-graph relations derived here plus a factor 1+1e-6 for the quadratic terms [hand: |e|,|e'|,|sigma|<1e-9, k-jets<=1e2]; energies raw.
Modulation: triangle inequality with own traces (farg.py: Gamma0,Gamma2,Gamma2E; gam.py: weights T_j). kappa(x)=-s theta_a(pi-s x), s=(K0/ktip)(2 pi/L)."""
import sys,time; sys.path.insert(0,'.'); from outer import *; import math
up=lambda v:float(arb(v).abs_upper()); t0=time.time()
R=json.load(open(S4+'t3/p1/ckpt/slab_00096.json')); z=np.load(S4+'t3/p1/ckpt/slab_00096.npz'); T=arb(float(R['T'])); TC=arb((982986695892350,-50))
pin=json.load(open(S4+'p2/out/switch_s2.json')); dy=lambda v:arb(int(v[0]))*arb(2)**int(v[1]); u=[arb(0)]+[dy(v) for v in R['xbar']]
G,w,box=np.abs(z['G']),z['w'],z['box']; col=[sum((arb(float(a))*arb(float(b)) for a,b in zip(r,w)),arb(0)) for r in G]; Nc=len(box); assert (box>=0).all() and (w>=0).all()
nb=[]
for j in range(5): nb.append(sum((arb(n+1)**j*(arb(float(box[n]))+(col[n] if n<len(col) else 0)) for n in range(Nc)),arb(0))+T*arb(Nc)**(j-5)/(5-j))
pb=pin.get('raw',pin)['meta']['ball'] if 'meta' in pin['raw'] else None
print('|e|_j own',[up(v) for v in nb],'pinned',pb,'ratio',[up(a)/b for a,b in zip(nb,pb)],flush=True)
L=dy(R['L']); rL=arb(int(R['L'][2]))*arb(2)**int(R['L'][3]); 
while u[-1]==0: u.pop()
N=len(u)-1; kt=2*arb.pi()/L*(-(1+sum((n*u[n]*(-1)**n for n in range(1,N+1)),arb(0)))); lam=K0/kt; s=lam*2*arb.pi()/L; dL=rL/(L-rL); print('ktip',kt,'s',float(s.mid()),'dL',up(dL))
W=Whole(2); B=W.at(TC); KT=26; cells=[]
for e in B.els:
    h=e.h; m=max(1,int(np.ceil(up(h)/.25)))
    for i in range(m): cells.append((e,(i+.5)/m,.5/m))
print(len(cells),'cells, N',N,'base ktip',(K0/B.lam).str(20),flush=True)
xs=[(e.x+e.h*arb(um)) for e,um,r in cells]; Bq=64; Q=N//Bq+1; fa=[arb(1)]
for i in range(1,60): fa.append(fa[-1]*i)
# derivatives theta^(m)(alpha), m=1..KT+4 at the centres
MM=KT+4; TH=[[None]*(MM+1) for _ in xs]; un=u+[arb(0)]*(Q*Bq-N-1)
for lo in range(0,len(xs),200):
    al=[arb.pi()-s*x for x in xs[lo:lo+200]]; P=len(al)
    cr=[[(r*a).cos() for a in al] for r in range(Bq)]; sr=[[(r*a).sin() for a in al] for r in range(Bq)]; cq=[[(q*Bq*a).cos() for a in al] for q in range(Q)]; sq=[[(q*Bq*a).sin() for a in al] for q in range(Q)]
    Cr=arb_mat(cr); Sr=arb_mat(sr)
    for m in range(1,MM+1):
        cm=arb_mat(Q,Bq,[(arb(n)**m*un[n] if n<=N else arb(0)) for n in range(Q*Bq)]); a_=cm*Cr; b_=cm*Sr
        for p in range(P):
            c=sum((cq[q][p]*a_[q,p]-sq[q][p]*b_[q,p] for q in range(Q)),arb(0)) if m%2 else sum((sq[q][p]*a_[q,p]+cq[q][p]*b_[q,p] for q in range(Q)),arb(0))
            TH[lo+p][m]=(c if m%4 in(0,1) else -c)+(1 if m==1 else 0)
print('P1 jets',round(time.time()-t0),'s',flush=True)
hm=max(up(e.h*r) for e,um,r in cells); 
def rem(k): da=s*arb(hm); return s**(k+1)*sum((abs(u[n])*arb(n)**(k+1)*(n*da)**KT for n in range(1,N+1)),arb(0))/fa[KT]
RM=[rem(k) for k in range(4)]; print('Taylor remainders',[up(v) for v in RM])
phi=arb(0); Dc=arb(0); A=BB=V0=V2=arb(0); F=[arb(0)]*4; mx=[0.]*4; SX=arb('2.2490776511'); emax=0; Ftip=0; prs=[]
sqq=lambda v:arb(up(v))*arb(up(v))
st=lambda z:z**4*(35-84*z+70*z*z-20*z**3)
def ramp(zl,zh):
    lo,hi=max(0.,zl),min(1.,zh)
    if hi<=0: return arb(0),arb(0),arb(0)
    if lo>=1: return arb(1),arb(0),arb(0)
    q_=arb(lo).union(arb(hi)); o_=1-q_; return q_*q_*q_*q_*(35-84*q_+70*q_*q_-20*q_*q_*q_),140*q_*q_*q_*o_*o_*o_,420*q_*q_*o_*o_*(1-2*q_)
for (e,um,r),th,x in zip(cells,TH,xs):
    hh=e.h*r; H=hh.abs_upper(); cb=[c/e.h**i for i,c in enumerate(e.ser(um,r,0,12))]; cp=[(-1)*s*th[1+i]*(-s)**i/fa[i] for i in range(KT+3)]
    df=[(cp[i] if i<KT+3 else 0)-(cb[i] if i<12 else 0) for i in range(KT)]
    d=[]
    for k in range(4): d.append(sum((abs(df[i])*(fa[i]/fa[i-k])*H**(i-k) for i in range(k,KT)),arb(0))+RM[k]*2)
    kk=[sum((abs(cb[i])*(fa[i]/fa[i-k])*H**(i-k) for i in range(k,12)),arb(0)) for k in range(5)]
    mx=[max(a,up(b)) for a,b in zip(mx,d)]; xr=arb(up(x+hh)); xl=arb(max(0.,float((x-hh).lower())))
    # ball + length: true kappa^(k) deviates by s^{k+1}|e|_{k+1} and by the scale factor
    dk=[d[k]+s**(k+1)*nb[k+1]*(1+dL)**(k+1)+dL*1.001*((k+1)*(kk[k]+d[k])+xr*(kk[k+1]+(d[k+1] if k<3 else 0))) for k in range(4)]
    I=2*sum((df[i]*hh**(i+1)/(i+1) for i in range(0,KT,2)),arb(0))+2*hh*arb(0,1)*RM[0]; ab=sum((abs(df[i])*H**(i+1)*2/(i+1) for i in range(KT)),arb(0))+2*H*RM[0]
    Ph=nb[0]+abs(phi)+ab+dL*1.001*xr*(kk[0]+d[0]); phi=phi+I; Dc=Dc+2*H*Ph; Dl=(Dc+dL*1.001*xr)*(1+arb('1e-6'))
    q1=1+arb('1e-6'); E0=Dl; sg=Dl; E1=(Ph+kk[0]*sg)*q1; E2=(dk[0]+kk[1]*sg+kk[0]**2*E0)*q1; E3=(dk[1]+kk[2]*sg+3*kk[0]*kk[1]*E0+kk[0]**2*E1)*q1
    E4=(dk[2]+kk[3]*sg+(kk[2]*kk[0]+3*(kk[1]**2+kk[0]*kk[2]))*E0+(kk[0]*kk[1]+3*kk[0]*kk[1]+2*kk[0]*kk[1])*E1+kk[0]**2*E2)*q1
    emax=max(emax,up(E0)); wd=2*H; xl_=float(xl.mid()); xr_=up(xr)
    if xl_<34.25:
        rho=(-((1+xl*xl).log()*arb(2)/3).exp()/4).exp(); c=ramp((29.75+4.4990776511-xr_)/3-1e-12,(34.2490776512-xl_)/3); c=(abs(c[0]),abs(c[1])/3,abs(c[2])/9); 
        lo,hi=(float((XE-xr).lower())/3,up(XE-xl)/3 if xl_<34.249 else 0.); c=ramp(lo,hi); c=(abs(c[0]),abs(c[1])/3,abs(c[2])/9)
        A+=wd*rho*(c[0]*E0)**2; BB+=wd*rho*(c[2]*E0+2*c[1]*E1+c[0]*E2)**2
    if xr_>10.25:
        z_=ramp((xl_-10.25)/6,(xr_-10.25)/6); z_=(abs(z_[0]),abs(z_[1])/6,abs(z_[2])/36); Wt=1/(1+xl*xl)**2*(arb(1)/arb('.8828125')**4 if xl_>200 else 1); V0+=wd*Wt*sqq(z_[0]*E1); V2+=wd*Wt*sqq(z_[2]*E1+2*z_[1]*E2+z_[0]*E3)
    y=xr-SX
    if up(y)>14:
        yl=arb(max(14.,float((xl-SX).lower())))
        et=ramp(math.log(float(yl.lower())/14)/math.log(22/14)-1e-12,math.log(up(y)/14)/math.log(22/14)+1e-12)[0]; et=et.abs_upper()
        for j,E in enumerate((E1,E2,E3,E4)): F[j]+=wd*et**2*(28*arb(1.2831)/(yl*yl) if j==0 else 28*y**(2*j-2))*E**2
print('sup|P1 centre - base|^(k), k=0..3',mx,'phi at far end',up(phi),'max|e| raw',emax); mu=arb('.036'); e5=arb('1e-5')
a,b,v0,v2=[up(v.sqrt()) for v in (A,BB,V0,V2)]; Y=up((A+e5*BB+mu*(V0+3*e5*V2)).sqrt()); r0=pin['raw']; print('raw own A,B,V0,V2,Y',(a,b,v0,v2,Y),'pinned',[r0[k] for k in('A','B','V0','V2','Y_raw')]); print('raw F own',[up(v) for v in F],'pinned',r0['F_raw'],round(time.time()-t0),'s',flush=True)
json.dump(dict(A=a,B=b,V0=v0,V2=v2,F=[up(v) for v in F],nb=[up(v) for v in nb]),open('/home/claude/s1spec/step4_recheck_scratch/sw_raw.json','w'))
