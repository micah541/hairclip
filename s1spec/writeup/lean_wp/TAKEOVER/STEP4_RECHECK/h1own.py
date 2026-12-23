"""FLOAT (non-interval, high precision) recheck of H1 at exact labels of slab 180 and of the shells: own S1 (arb Taylor steps, 300 bit, shooting on (k0,D)),
own base march (outer.py), own graph over S1. Definitions used from step 3: psi3^, h2^ (c4fun) and the weights/adjoints g_j=chi f_j (midpoints of the IBP boxes, as quadrature nodes)."""
import sys;sys.path.insert(0,'.');exec(open('garding.py').read().split("\nif __name__")[0])
_n='/home/claude/s1spec/step3nl/'; sys.path[:0]=[_n+'agent_mod/ibp',_n+'agent_int/v3',_n+'agent_mod',_n+'agent_int',_n,'/home/claude/s1spec/step3']; sys.dont_write_bytecode=True
from flint import acb
ctx.prec=300
def S1(k0,D,X,h0=.125,keep=True):   # (p,q,k,m,th,Z) table of Taylor polys
    p,q_,k,m,th,Z=-D,arb(0),k0,arb(0),-arb.pi()/2,acb(-D); x=0.; tab=[]; n=30
    while x<X-1e-12:
        h=h0; ctx.cap=n; a=[[v] for v in (p,q_,k,m)]
        for j in range(n-1):
            kq=sum((a[2][i]*a[1][j-i] for i in range(j+1)),arb(0)); kp=sum((a[2][i]*a[0][j-i] for i in range(j+1)),arb(0))
            for L,v in zip(a,(-kq,kp+(1 if j==0 else 0),a[3][j],a[0][j]/4)): L.append((v/(j+1)).mid())
        P=[arb_poly(L) for L in a]; T=arb_poly([th]+[a[2][i]/(i+1) for i in range(n-1)])
        ts=arb_series(T.coeffs(),n); co,si=arb_poly(ts.cos().coeffs()),arb_poly(ts.sin().coeffs())
        if keep: tab.append((P,T,co.integral(),si.integral(),Z))
        H=arb(h); p,q_,k,m=[Q(H).mid() for Q in P]; th=T(H).mid(); Z=acb((Z.real+co.integral()(H)).mid(),(Z.imag+si.integral()(H)).mid()); x+=h
    return (p,q_,k,m,th,Z),tab
K0_=arb('1.5398206378720'); D_=arb('2.500806276619835')
for X in (20.,40.,60.,80.):   # two growing modes killed
    for it in range(4):
        F=lambda a,b:(lambda s:(s[3]+2*s[2]/X,s[0]-24*s[2]/X**2))(S1(a,b,X,.125,False)[0]); e=arb(2)**-150; f=F(K0_,D_); fa,fb=F(K0_+e,D_),F(K0_,D_+e); J=[[(fa[i]-f[i])/e,(fb[i]-f[i])/e] for i in (0,1)]; dt=J[0][0]*J[1][1]-J[0][1]*J[1][0]; da=(f[0]*J[1][1]-f[1]*J[0][1])/dt; db=(J[0][0]*f[1]-J[1][0]*f[0])/dt; K0_=(K0_-da).mid(); D_=(D_-db).mid()
    print('S1 X',X,K0_.str(18),D_.str(18),'last step',float(da),flush=True)
_,TAB=S1(K0_,D_,64.,.125); s_=S1(K0_,D_,78.,.125,False)[0]; Theta=s_[4]+(s_[2]*78+0)   # int k ~ p/s: k~p/s^2 -> k*s
print('S1 theta(78)+tail ~ Theta',float(Theta),'(pinned 1.8617364190148)')
import c4fun as C4, ibp_boxes as IB
ctx.prec=160
def s1at(x): i=min(int(x/.125),len(TAB)-1); P,T,cI,sI,Z=TAB[i]; t=arb(x)-arb(i*.125); return [Q(t).mid() for Q in P],T(t).mid(),acb((Z.real+cI(t)).mid(),(Z.imag+sI(t)).mid())
GL=[arb.legendre_p_root(24,k,weight=True) for k in range(24)]
class Base:
    def __init__(s,t,xmax=75.):
        B=Whole(180).at(arb(t)); s.E=[]; th=-arb.pi()/2; G=acb(-DS1)
        for E in B.els:
            if float(E.x.mid())>xmax: break
            c=[z.mid() for z in E.ser(0.,0.,0,12)]; P=arb_poly(c); h=E.h.mid(); T=(P.integral()*h+th); s.E.append((E.x.mid(),h,P,T,G)); G=s.G(len(s.E)-1,arb(1)); th=T(arb(1)).mid()
        s.xs=[float(e[0]) for e in s.E]
    def G(s,i,u):
        x,h,P,T,G=s.E[i]; m=max(1,int(np.ceil(float(h)*float(u)/.5))); r=acb(0)
        for j in range(m):
            for z,w in GL: a=T((j+(1+z)/2)*u/m); r+=acb(a.cos(),a.sin())*w
        r=G+r*u*h/(2*m); return acb(r.real.mid(),r.imag.mid())
    def at(s,x):
        i=max(0,int(np.searchsorted(s.xs,float(x.mid()),side='right'))-1); X,h,P,T,G=s.E[i]; u=((x-X)/h).mid(); return s.G(i,u),T(u).mid(),P(u).mid(),(P.derivative()(u)/h).mid()
def ujet(B,x,xc,lam,s0):
    (p,q_,k,m),th,Z=s1at(x); rot=acb(th.cos(),-th.sin()); s=s0
    for _ in range(6):
        G,t,kb,kb1=B.at(s); w=((G-xc)/lam-Z)*rot; d=t-th; ds=w.real*lam/d.cos(); s=(s-ds).mid()
        if abs(float(ds.mid()))<1e-30: break
    u=w.imag; a=1-k*u; u1=a*d.tan(); J2=a*a+u1*u1; J=J2.sqrt(); K=lam*kb; ap=-m*u-k*u1; u2=(K*J2*J+u1*(ap-k*u1))/a-k*a
    K1=lam*lam*kb1*J; JJ=a*ap+u1*u2; app=-p/4*u-2*m*u1-k*u2; N=K*J2*J+u1*(ap-k*u1); N1=K1*J2*J+3*K*J*JJ+u2*(ap-k*u1)+u1*(app-m*u1-k*u2); u3=(N1-N*ap/a)/a-m*a-k*ap
    return [z.mid() for z in (u,u1,u2,u3)],s,(k,q_,d)
def nodes(): return [(float(b['X'].mid()),float(b['w'].mid()),[float(b['g'][j][0].mid()) for j in (1,2,3)]) for b in IB.boxes()]
if __name__=='__main__':
    ND=sorted(nodes()); print(len(ND),'nodes, x max',ND[-1][0]); STP=float(XE.mid())  # chi=S((XE-x)/3)
    sig=-(float(XE.mid())-32)
    for t in [float(v) for v in sys.argv[1:]]:
        t0=time.time(); tk=t if (t*16)%2 else min(.9375,max(-.9375,t+1/16)); h=json.load(open(S4+'p2/out/t9_h1_p%s_coh_s180.json'%tk)); B=Base(t); al=arb((h['alpha'][0]+h['alpha'][1])/2); xc=arb((h['xc'][0]+h['xc'][1])/2); lam=arb((h['lam'][0]+h['lam'][1])/2)
        for it in range(1 if tk==t else 2):
            G=np.zeros(3); M=np.zeros((3,3)); s=arb(0)
            for x,w,g in ND:
                u,s,(k,q_,d)=ujet(B,x,xc,lam,arb(x)); ps=C4.PSI.jets_any(arb(x),x,5); hh=C4.H2.jets_any(arb(x),x,5); W0=float((u[0]-al*ps[0]-al*al*hh[0]).mid()); G+=w*W0*np.array(g)
                (p,_,_,_),th,Z=s1at(x); mo=[float((-(th.sin()*-1)*0+th.sin()/lam+d.tan()*th.cos()/lam*0).mid()),float((-p).mid()),float(-(ps[0]+2*al*hh[0]).mid())]; M+=w*np.outer(mo,g)
            dp=-np.linalg.solve(M.T,G); print('t',t,'G',G,'Newton step (xc,lnlam,alpha)',dp,'pinned box half-widths',[(h[q][1]-h[q][0])/2 for q in('xc','lam','alpha')],flush=True)
            if it==0 and tk!=t: xc,lam,al=[z.mid() for z in (xc+dp[0],lam*arb(dp[1]).exp(),al+dp[2])]
        xc2,lam2,al2=xc+dp[0],lam*arb(dp[1]).exp(),al+dp[2]; A=BB=V0=V2=0.; Sh=[0.]*3; dx=1/32
        for i in range(int(60/dx)):
            x=(i+.5)*dx; u,s,_=ujet(B,x,xc2,lam2,arb(x)); ps=C4.PSI.jets_any(arb(x),x,5); hh=C4.H2.jets_any(arb(x),x,5); w=[float((u[j]-al2*ps[j]-al2*al2*hh[j]).mid()) for j in range(4)]
            def Sm(z,o=0): z=min(1.,max(0.,z)); return [z**4*(35-84*z+70*z*z-20*z**3),140*z**3*(1-z)**3,420*z*z*(1-z)**2*(1-2*z)]
            c=Sm((STP-x)/3); c=[c[0],-c[1]/3,c[2]/9]; r=np.exp(-(1+x*x)**(2/3)/4); A+=dx*r*(c[0]*w[0])**2; BB+=dx*r*(c[2]*w[0]+2*c[1]*w[1]+c[0]*w[2])**2
            if x>10.25: a_,b_=Sm((x-10.25)/6),Sm((60-x)/3); z0=a_[0]*b_[0]; z1=a_[1]/6*b_[0]-a_[0]*b_[1]/3; z2=a_[2]/36*b_[0]-2*a_[1]*b_[1]/18+a_[0]*b_[2]/9; Wt=(1+x*x)**-2.; V0+=dx*Wt*(z0*w[1])**2; V2+=dx*Wt*(z2*w[1]+2*z1*w[2]+z0*w[3])**2
            y=x+sig*-1*-1 if 0 else x-(float(XE.mid())-32)
            if 14<=y<=60: 
                for j,z in enumerate((w[1],y*w[2],y*w[2]+y*y*w[3])): Sh[j]+=dx*28/y**2*z*z
        L=(A+1e-5*BB+.08*(V0+3e-5*V2))**.5; q=h['Lambda']; print('  A %.4e (%.4e) B %.4e (%.4e) V0 %.4e (%.4e) V2 %.4e (%.4e) sqrtLam %.4e (pinned total %.4e)'%(A**.5,q['A'],BB**.5,q['B'],V0**.5,q['V0'],V2**.5,q['V2'],L,q['sqrtLam_total'])); print('  shells w\' ',Sh,'pinned [8.01e-11,1.335e-10,2.936e-10]',round(time.time()-t0),'s',flush=True)
