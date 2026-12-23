"""Recheck of T7 (C4) function sups per slab: G22,G12,G02 (E2), strip sB,sA,sA0,d0..3, ramp a_f,b_f,c0..3, mu1,mu2,Hardy.
Own derivation: for L=-d^4+c2 d^2+c1 d+c0, weight om:  <Lv,v> <= -1/2|v''|^2 - int om mu v^2, mu=-A^2/2-om''''/(2om)+(om c1)'/(2om)-c0, A=2om''/om-c2.
Range bounds: 3rd-order Taylor in x at the cell midpoint + interval remainder; tau by a ball split in NS parts; far weight flattened (T8's Phi) with the psi_tau/2 term."""
import sys,json,time,os; sys.path.insert(0,'.')
from outer import *
from flint import arb_series
S4c=S4
def der(s,k,cap):
    c=s.coeffs(); c=c+[arb(0)]*(cap-len(c)); return arb_series([c[i+k]*(factorial(i+k)//factorial(i)) for i in range(cap-k)],cap-k)
tr=lambda s,n:arb_series(s.coeffs()[:n],n)
up=lambda a:(lambda v:v if v==v else float('inf'))(float(a.upper())); lo=lambda a:(lambda v:v if v==v else -float('inf'))(float(a.lower()))   # nan never passes silently
SM=arb_poly([0,0,0,0,35,-84,70,-20])
NN=3; CAP=NN+1+4
class Cell:
    """series at mid and at ball; .f(name)->range"""
    def __init__(s,el,B,ua,ub,w=None):
        x0,h=el.x,el.h; um=(ua+ub)/2; rr=(ub-ua)/2*(1+1e-10)+1e-15; s.um=arb(um); s.r=arb(rr); s.S=[]; s.B=B; s.w=w; s.h=h; s.x0=x0
        for ball in (0,1):
            ctx.cap=CAP; k_=el.ser(um,rr,ball,CAP)
            dq=arb_series(el.ser(um,rr,ball,CAP),CAP).derivative(); dq=(dq*dq).integral()*(1/h); Qc=(dq.coeffs()+[arb(0)]*CAP)[:CAP]; Qc[0]=el.Qat(um)
            if ball: Qc[0]=Qc[0]+Qc[1]*arb(0,1)*s.r
            z=arb(0,1)*s.r if ball else arb(0); ih=1/h; S={}
            # work in u; d/dx = ih d/du
            S['k']=arb_series(k_,CAP); S['Q']=arb_series(Qc,CAP); S['x']=arb_series([x0+h*(s.um+z),h],CAP); S['ih']=ih; s.S.append(S)
    def d(s,S,f,k): return der(f,k,CAP)*S['ih']**k if k else f
    def rng(s,fn):
        o=[]
        for S in s.S: ctx.cap=CAP; o.append(tr(fn(S),NN+1).coeffs()+[arb(0)]*(NN+1))
        c,b=o; r=s.r; z=arb(0,1)*r; return c[0]+c[1]*z+c[2]*arb(.5,.5)*r*r+b[3]*z*r*r
def jets(C,S):
    k=[C.d(S,S['k'],m) for m in range(5)]; T=lambda f:tr(f,NN+1); k=[T(f) for f in k]; Q=T(S['Q']); x=T(S['x']); c=C.B.c
    if C.w: k=[f+arb(0,C.w['k'][m]) if m<4 else f for m,f in enumerate(k)]; Q=Q+arb(0,C.w['Q'])
    ctx.cap=NN+1; k0,k1,k2,k3,k4=k
    J=dict(k=k,Q=Q,x=x,b2=-k0*k0,b2p=-2*k0*k1,b2pp=-2*(k1*k1+k0*k2),b1=Q-6*k0*k1-c*x,b1p=-5*k1*k1-6*k0*k2-c,b1pp=-16*k1*k2-6*k0*k3,b0=c-3*k1*k1-4*k0*k2,b0p=-10*k1*k2-4*k0*k3,b0pp=-10*k2*k2-14*k1*k3-4*k0*k4)
    J['c1v']=J['b1']-2*k0*k1; J['c1vp']=J['b1p']+J['b2pp']; J['c0v']=-8*k1*k1-10*k0*k2; J['c0vp']=-26*k1*k2-10*k0*k3; J['c1vpp']=-4*k1*k2*0+J['b1pp']-6*k1*k2-2*k0*k3
    return J
def wj(C,S,F):   # om^(m)/om, m=0..4 for om=F(x)
    ctx.cap=CAP; w=F(S['x']); i=tr(1/w,NN+1); d=[tr(C.d(S,w,m),NN+1) for m in range(5)]; ctx.cap=NN+1; return [i*z for z in d],d
RHO=lambda x:(-(((x*x+1).log()*(arb(2)/3)).exp())/4).exp(); WW=lambda x:1/((x*x+1)*(x*x+1)); PS=[arb(21)/4,-arb(49)/8,arb(15)/8]
def mu(w,c2,c1,c1p,c0): A=2*w[2]-c2; return -A*A/2-w[4]/2+(c1p+c1*w[1])/2-c0
PG=arb_poly([0,1,0,0,0,0,-PS[0]/6,-PS[1]/7,-PS[2]/8])
def flat(ell):
    def F(x):
        u=2*x*(1/ell)-1; c=u.coeffs(); u0=(c[0] if c else arb(0)).mid(); sh=PG(arb_poly([u0,1])); d=u-u0; v=u*0      # re-expanded at the midpoint
        for z in sh.coeffs()[::-1]: v=v*d+z
        return (v+1)*(ell/2)
    return F
def cellsof(B,a,b,hx):
    for e,E_ in enumerate(B.els):
        x0,h=E_.x,E_.h
        A=max(a,float(x0.mid())); Z=min(b,float((x0+h).mid()))
        if Z-A<1e-9: continue
        hm=float(h.mid()); m=max(1,int(np.ceil((Z-A)/hx(A)))); u0=(A-float(x0.mid()))/hm; u1=(Z-float(x0.mid()))/hm
        if A==a: u0-=2e-15*0
        for i in range(m): yield e,u0+(u1-u0)*i/m-1e-12*(i==0 and e>0),u0+(u1-u0)*(i+1)/m+1e-12*(i==m-1)
XEf=float(XE.mid()); X1f=float(X1.mid())
def slab(sl,NS,w,far=True):
    W=Whole(sl); R=dict(G22=0.,G12=0.,G02=0.,sB=0.,sA=0.,IA=0.,a_f=0.,b_f=0.,mu1=9.,mu2=9.,hardy=0.,**{'d%d'%i:0. for i in range(4)},**{'c%d'%i:0. for i in range(4)}); mr=[]; mx=lambda k,v:R.__setitem__(k,max(R[k],up(v)))
    for j in range(NS):
        B=W.at(arb((2*j+1)/NS-1,1/NS*(1+1e-12))); IA=sA=arb(0)
        for e,ua,ub in cellsof(B,0.,34.25,lambda x:.004 if x==0 else .02 if x<2 else .1):
            C=Cell(B.els[e],B,ua,ub)
            def f22(S): w_,_=wj(C,S,RHO); J=jets(C,S); return -mu(w_,J['b2'],2*J['b2p']+J['b1'],2*J['b2pp']+J['b1p'],J['b2pp']+2*J['b1p']+J['b0'])
            mx('G22',C.rng(f22)); mx('G12',abs(C.rng(lambda S:(lambda J:J['b1pp']+2*J['b0p'])(jets(C,S))))); mx('G02',abs(C.rng(lambda S:jets(C,S)['b0pp'])))
        def AB(C,S,F,cut,J,c1,c2,c2p,ratio):
            _,o=wj(C,S,F); ctx.cap=CAP; z=cut(S['x']); zz=[C.d(S,z,m) for m in range(5)]; w0=F(S['x']); n=NN+1
            def g(jj,k): ctx.cap=CAP-jj; return tr(der(tr(w0*z,CAP-jj)*zz[jj],k,CAP-jj)*S['ih']**k if k else tr(w0*z,CAP-jj)*zz[jj],n)
            g1,g1p,g1ppp,g2,g2pp,g3p,g4=g(1,0),g(1,1),g(1,3),g(2,0),g(2,2),g(3,1),g(4,0); ctx.cap=n; rr=tr(ratio(tr(S['x'],n)),n)
            return (-2*g1ppp+3*g2pp-2*g3p+g4-c1*g1+c2p*g1+c2*g1p-c2*g2)*rr,(6*g1p-6*g2)*rr,[tr(z,n) for z in zz]
        one=lambda x:x*0+1
        chi=lambda x:SM(arb_poly([0,1])).__class__ and sum((x_*c for x_,c in ()),arb(0))
        def poly(P,s): 
            v=s*0
            for c in P.coeffs()[::-1]: v=v*s+c
            return v
        chi=lambda x:poly(SM,(XE-x)/3); zet=lambda x:poly(SM,(x-arb('10.25'))/6)
        for e,ua,ub in cellsof(B,X1f,XEf,lambda x:.02):
            C=Cell(B.els[e],B,ua,ub); J=[jets(C,S) for S in C.S]; Jm=lambda S:J[C.S.index(S)] if 0 else jets(C,S)
            iw=lambda x:(x*x+1)*(x*x+1)
            mx('sB',C.rng(lambda S:(lambda J:AB(C,S,RHO,chi,J,J['b1'],J['b2'],J['b2p'],iw)[1])(jets(C,S))))
            A=max(0.,up(C.rng(lambda S:(lambda J:AB(C,S,RHO,chi,J,J['b1'],J['b2'],J['b2p'],one)[0])(jets(C,S))))); hx=(B.els[e].h*2*C.r); xr=B.els[e].x+B.els[e].h*(C.um+C.r); P=lambda t:t+2*t**3/3+t**5/5
            IA+=hx*A; sA+=hx*A*(P(xr)-P(arb('16.25')))
            def cf(i):
                def f(S):
                    J=jets(C,S); ctx.cap=CAP; z=chi(S['x']); zz=[tr(C.d(S,z,m),NN+1) for m in range(5)]; ctx.cap=NN+1; x=tr(S['x'],NN+1); s=(RHO(x)*iw(x)).sqrt()
                    return [-zz[4]+J['b2']*zz[2]+J['b1']*zz[1],-4*zz[3]+2*J['b2']*zz[1],-6*zz[2],-4*zz[1]][i]*s
                return f
            for i in range(4): mx('d%d'%i,abs(C.rng(cf(i))))
        R['IA']=max(R['IA'],up(IA)); R['sA']=max(R['sA'],2*up(sA))
        for e,ua,ub in cellsof(B,10.25,16.25,lambda x:.007):
            C=Cell(B.els[e],B,ua,ub); irho=lambda x:1/RHO(x)
            for i,k in ((0,'a_f'),(1,'b_f')): mx(k,C.rng(lambda S:(lambda J:AB(C,S,WW,zet,J,J['c1v'],J['b2'],J['b2p'],irho)[i])(jets(C,S))))
            def cz(i):
                def f(S):
                    J=jets(C,S); ctx.cap=CAP; z=zet(S['x']); zz=[tr(C.d(S,z,m),NN+1) for m in range(5)]; ctx.cap=NN+1; x=tr(S['x'],NN+1); s=(WW(x)/RHO(x)).sqrt()
                    return [zz[4]-J['b2']*zz[2]-J['c1v']*zz[1],4*zz[3]-2*J['b2']*zz[1],6*zz[2],4*zz[1]][i]*s
                return f
            for i in range(4): mx('c%d'%i,abs(C.rng(cz(i))))
        # Garding mu1, mu2 on [10.25, ell]
        L=float(B.ell.upper()); half=float((B.ell/2).lower()); halfu=float((B.ell/2).upper())
        for e,ua,ub in cellsof(B,10.25,L,lambda x:max(.1,x*.03)*(.2 if x<11 or 15.9<x<17 else 1)):
            x0,h=B.els[e].x,B.els[e].h; xl,xh=lo(x0+h*ua),up(x0+h*ub); wd=w if xh>=w['xc'] else None; C=Cell(B.els[e],B,ua,ub,wd); v1=[];v2=[]
            for br in (0,1):
                if br==0 and xl>halfu or br==1 and xh<half: continue
                F=WW if br==0 else (lambda x:WW(flat(B.ell)(x)))
                def m12(i):
                    def f(S):
                        J=jets(C,S); c=B.c; ctx.cap=CAP; X=flat(B.ell)(S['x']) if br else S['x']; Xp=C.d(S,X,1); ctx.cap=CAP-1; X,x=tr(X,CAP-1),tr(S['x'],CAP-1); I=1/(X*X+1); ps=4*X*Xp*I
                        rs=[ps*0+1]
                        for m in range(4): cp=CAP-2-m; ctx.cap=cp; rs.append(der(rs[-1],1,cp+1)*S['ih']-tr(ps,cp)*tr(rs[-1],cp))
                        n=NN+1; rs=[tr(z,n) for z in rs]; ctx.cap=n; X,Xp,x,I=[tr(z,n) for z in (X,Xp,x,I)]; k0,k1=J['k'][:2]
                        q_=J['Q']-8*k0*k1; c1p,c0=J['c1vp'],J['c0v']
                        if i: q_=q_+2*J['b2p']; c0=c0+2*c1p+J['b2pp']; c1p=c1p+2*J['b2pp']
                        A=2*rs[2]-J['b2']; return -A*A/2-rs[4]/2+(c1p+4*c*(1-I)+4*X*I*(-q_*Xp+(B.dlnl-c)*(X-x*Xp)))/2-c0
                    return f
                v1.append(lo(C.rng(m12(0)))); v2.append(lo(C.rng(m12(1))))
            mr.append((xl,xh,min(v1))); R['mu2']=min(R['mu2'],min(v2))
            if xh>16.25: x=arb((xl+xh)/2,(xh-xl)/2); b=C.rng(lambda S:(lambda J:-10*J['k'][1]*J['k'][2]-4*J['k'][0]*J['k'][3])(jets(C,S))); R['hardy']=max(R['hardy'],up(abs(x*b))*2/(2*max(2*xl*xl/(1+xl*xl) if xh<half else .5,.5)+1))
    R['mu1']=min(m[2] for m in mr); R['mu1at']=min(mr,key=lambda m:m[2])[:2]; bad=[m for m in mr if m[2]-R['hardy']<.15]; a=0.
    for xl,xh,m in bad:
        assert xh<=lo(X1); x=arb((xl+xh)/2,(xh-xl)/2); z=min(1.,max(0.,(xh-10.25)/6)); z=z**4*(35-84*z+70*z*z-20*z**3); a=max(a,up(WW(x)/RHO(x))*(.15-m+R['hardy'])*z*z*1.0000001)
    R['a_mu']=a; R['bad_hi']=max([m[1] for m in bad]+[0]); R['sA0']=up(2*arb(R['IA'])/RHO(arb('16.25'))); return R
def cmp(sl,R):
    d=json.load(open(S4+'t7/constants.json'))['slabs'][str(sl)]; P={**{k:d['E2'][k] for k in('G22','G12','G02')},**{k:d['strip'][k] for k in('sB','sA','sA0','IA','d0','d1','d2','d3')},**{k:d['ramp'][k] for k in('b_f','c0','c1','c2','c3')},'a_f':d['ramp']['a_f_without_split'],'hardy':d['E_I']['hardy']}
    o={k:R[k]/P[k]-1 for k in P}; o['mu2']=1-R['mu2']/d['E_I']['mu2']; o['mu1raw-h']=1-(R['mu1']-R['hardy'])/d['E_I']['mu1_raw']; o['a_f+a_mu']=(R['a_f']+R['a_mu'])/d['ramp']['a_f']-1; return o
if __name__=='__main__':
    ws=json.load(open(S4+'t7/se_widths.json'))
    print({k:str(v)[:200] for k,v in ws.items()})
