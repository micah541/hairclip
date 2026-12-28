"""(1) exact Arith0 + FullNum on all slabs from printed numbers, Lean formulas (P2/Fixed0.lean, Time4.lean, Slab0.LamNum)
(2) |the + pi| at s = -1, 1 on all slabs, |ln lam jump|, l jump   (3) WtN s1,s2,s3 at (1.61, 2.29, 5.4) on slab 180, s = 1 by interval cells
(4) jumps of th0, th4 (L2 norms) at three joints"""
import json,sys
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,H+'R_GROUPB/scripts'); sys.argv=['x','2']
from fractions import Fraction as F
O=H+'P2CERT/out/'; JL=lambda f:{r['slab']:r for r in map(json.loads,open(O+f))}
c1,c3=JL('c1_run1.jsonl'),JL('c3_run1.jsonl'); C4=json.load(open(O+'c4l.json')); c1w=json.load(open(O+'c1w.json'))['values']; rm={}
bad=[]
for r in C4['rows']:
    i=r['slab']; n={k:F(v) for k,v in {**c1[i]['norms'],**c1[i]['zone']}.items()}; s,s5,p1,y0,y1,q1=map(F,r['Y']); A0=F('1.1e-12'); de=F('3.5e-14'); l0=F(c1[i]['l'][0])
    p=1/p1; t=F(1,100); L0=(1+t)*(2/l0+1/p); L1=(1+t)*p; wl=F('8e-8'); dl=(1+1/t)*wl*(1000*de)**2; K,Kp=F(8),F(10); KK=K*Kp/(Kp-K); kap=F(27,100)
    H0,H1,H2=n['H0']**2,n['H1']**2,n['H2']**2; m=F(r['m']); rmv=F(r['rm']); f=F(str(r['f']))*F(1000001,1000000); q=F(c1w['q'])+2*n['d1']; Cx=F(c1w['Cx']); km=F('1.56')
    G0=n['A1']*s/4+n['A3']/2+n['A4']+n['kz']*n['K3z']/s5; G1=n['A1']+n['A3']/2; G2=n['A1']/(4*s); F0=Kp*n['xk']*Cx*A0/2; cn=km*m+m**2/3; F1=cn*(1+q/2)+rmv/2
    P=KK*2*n['e1']**2+2*G0+n['kz']*(2*n['K3']+n['K3z']*s5)+3*F0+cn*q/2+rmv/2; R=2*G1+3*F1; Qq=2*G2; L=KK*2*n['e2']**2+2*H0*(G0+F0)+2*H1*(G1+F1)+2*H2*G2; s1,s2=F(c3[i]['n1']),F(c3[i]['n2']); t2=s2+f+n['d1']*s1
    RL=R+L*L1+y1; T=dict(P=(P+L*L0+y0+RL*(kap+1/(2*q1)),F(3,50)-F(1,25)),Q=(Qq+RL*q1/2,F(1,20)-F(1,40)),Phi=(s1**2/(4*y1)+t2**2/(4*y0)+L*dl,F('4.12e-26')))
    kF=max((3+2*H1*L1)/2,(3+2*H1*L1)*(F(1,2)+kap)+2*H1*L0,3+H2*L1,2*H2*(L0+L1*(F(1,2)+kap))); dF=max(2*H1*dl,2*H2*dl); g=r['G']
    T['kF']=(kF,F(g['kF'])*F(10000001,10000000)); T['dF']=(dF,F(g['dF'])*F(10000001,10000000))
    if F(c1[i]['sup_k0'])>km or c1[i]['l'][0]<'': bad.append(('km',i))
    for k,(a,b) in T.items():
        if a>b: bad.append((i,k,float(b/a)))
        v=float(b/a); rm[k]=min(rm.get(k,(9e9,0)),(v,i))
print('Arith0/FullNum: bad',bad,'min rooms',rm)
import r2_norms as N
from flint import arb,fmpq,ctx
w0=N.w(N.acb(N.arb('460.29')),7).real; print('w(460.29)<=8e-8',w0<=arb('8e-8'),w0.str(6))
mx=arb(0); mj=arb(0); ml=arb(0); prev=None; pl=None
for i in range(2,181):
    D=N.data(i)
    for s in (-1,1):
        o=N.S(i,s); v=abs(o.the+arb.pi()).upper(); mx=mx.max(v) if not (i==2 and s==-1) else mx; lam=sum((D.gc(r)*arb(s)**r for r in range(9)),arb(0))
        if s==-1 and prev is not None: mj=mj.max(abs(lam-prev).upper()); ml=ml.max((abs(o.l[0]-pl)/pl).upper())
        prev,pl=lam,o.l[0]
print('max |the+pi| at s=+-1:',mx.str(6),' max |ln lam jump|',mj.str(6),' max rel l jump',ml.str(6),flush=True)
o=N.S(180,1); l=o.l[0]; ctx.prec=80
def cells(l,rho_n=4000,xn=64000):
    X1=float((l*N.Q(19,10)).upper()); 
    for k in range(16*64): yield arb((k+.5)/64,1/128),None,min(7,max(p for p in range(8) if N.ND[p]<=k/64))
    x=16.
    while x<1.02*float(l.lower())*.999: y=x*1.005; yield arb((x+y)/2,(y-x)/2*(1+1e-12)),None,7; x=y
    n=6000
    for k in range(n): a=1.018+(1.9-1.018)*k/n; b=a+(1.9-1.018)/n; yield None,arb((a+b)/2,(b-a)/2*(1+1e-9)),7
worst=[0.,0.,0.]; okk=True; lim=[arb('1.61'),arb('2.29'),arb('5.4')]
for x,rho,pc in cells(l):
    if x is None: x=rho*l
    ph=-N.Hw(x) if pc<7 else -arb(2.5)/x
    if pc<7:
        h=[N.Hf(a) for a in N.ND]; a=N.ND[pc]; ph=-(N.f2a(h[pc])+(x-a)*N.f2a((h[pc+1]-h[pc])/(N.ND[pc+1]-a)))
    sg=1+x*x/64
    if rho is None: ze,z1=arb(1),arb(0)
    else:
        t=(rho-N.Q(51,50))/N.Q(22,25); tl,th_=max(0.,float(t.lower())),min(1.,max(0.,float(t.upper()))); tl=min(tl,1.); t=arb((tl+th_)/2,(th_-tl)/2*(1+1e-9)+1e-15); ze=1-t**3*(10-15*t+6*t*t); ze=ze.max(arb(0)); om=1-t; ze=arb.intersection(ze,om**3*(1+3*t+6*t*t)) if ze.overlaps(om**3*(1+3*t+6*t*t)) else ze; z1=-30*t**2*om**2/N.Q(22,25)
    # divide by sqrt(sg): u=ph sqrt(sg), v = x/(32 sqrt sg), sqrt(sg)*z1/l
    rs=sg.sqrt(); A=ph*rs; Bv=x/(32*rs); Cc=(1/rho**2/l**2+arb(1)/64).sqrt()*rho*z1 if rho is not None else arb(0)
    if pc==7: A=-arb(2.5)*(1/x**2+arb(1)/64).sqrt(); Bv=1/(32*(1/x**2+arb(1)/64).sqrt())
    e=[(A+j*Bv)*ze+q*Cc for j,q in ((1,4),(2,6),(3,7))]
    for j in range(2):
        v=abs(e[j]).upper(); worst[j]=max(worst[j],float(v)); okk&=bool(v<=lim[j])
    # s3: e^2 <= s3^2 ze.  With om=1-t, ze=om^3 g, z1=-(30/.88) t^2 om^2: e = om^2 E1
    if rho is not None:
        g=1+3*t+6*t*t; E1=(A+3*Bv)*om*g+7*(1/rho**2/l**2+arb(1)/64).sqrt()*rho*(-30*t*t/N.Q(22,25)); v=(om.abs_upper().sqrt()*abs(E1)/g.sqrt()).upper()     # |e|/sqrt(ze) = om^{1/2}|E1|/sqrt g
    else: v=abs(e[2]).upper()
    worst[2]=max(worst[2],float(v)); okk&=bool(v<=lim[2])
print('WtN s1,s2,s3 slab 180: ok',okk,'worst upper bounds',worst,flush=True); ctx.prec=160
for i in (2,50,179):
    a=N.S(i,1); b=N.S(i+1,-1); lm=a.l[0].max(b.l[0]); 
    def q(x,e,rf,pc,z):
        ka,_=N.ev(a,e,rf,x,[3]); kb,_=N.ev(b,e,rf,x,[3]); return N.w(x,pc)*N.sg(x)**4*(ka[3]-kb[3])**2      # weight without zeta^8 (larger)
    def q0(x,e,rf,pc,z):
        def th(o):
            y=2*N.acb(o.l[0])-x if rf else x; v=o.th[e]((y-o.x[e][0])/o.h[e][0]); return 2*o.the-v if rf else v
        return N.w(x,pc)*(th(a)-th(b))**2
    print('joint',i,'d4<=',N.integ(a,q,arb(0),lm*N.Q(19,10)).sqrt().str(6),'d0<=',N.integ(a,q0,arb(0),lm*N.Q(19,10)).sqrt().str(6),flush=True)
