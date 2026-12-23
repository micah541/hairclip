"""THE GATE. Exact Int/Fraction replay of the checks the Lean lemmas consume. python3 -I check.py cert.json
Reads only the certificate; nothing from gen.py's float work."""
import sys,json,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
RAD=10  # clamp radius 2^-10
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
der=lambda a:[n*x for n,x in enumerate(a)][1:]
l1=lambda a:sum(map(abs,a))
def defect(pc,rho,B):
    """l1 norms of dP/dtau + r f(P), as Ints: scales 2^-(B+rho), 2^-(B+rho+2), 2^-(2B+rho), 2^-(2B+rho)"""
    K,M,P,Q=pc; s=2**rho; b=2**B
    dk=padd([s*x for x in der(K)],M); dm=padd([4*s*x for x in der(M)],P)
    dp=padd([s*b*x for x in der(P)],[-x for x in conv(K,Q)]); dq=padd(padd([s*b*x for x in der(Q)],conv(K,P)),[b*b])
    return [l1(dk),l1(dm),l1(dp),l1(dq)]
def rhs(E,W,d,l,rho,B,nu):
    """E + h A W + (2/nu) defect  (units 2^-B)"""
    b=2**B; h=F(2,nu*2**rho); R=F(b,2**RAD); K,M,P,Q=l
    AW=[W[1],F(W[2])/4,F(Q*W[0]+(K+R)*W[3])/b,F(P*W[0]+(K+R)*W[2])/b]
    dd=[F(d[0],2**rho),F(d[1],4*2**rho),F(d[2],b*2**rho),F(d[3],b*2**rho)]
    return [E[j]+h*AW[j]+F(2,nu)*dd[j] for j in range(4)]
def main(fn):
    t0=time.time(); c=json.load(open(fn)); rho,B,nu,N,n=c['rho'],c['B'],c['nu'],c['N'],c['npc']; b=2**B; ok=True; fr=lambda k:F(int(c[k][0]),int(c[k][1])); em,ep=fr('em'),fr('ep')
    import tailgate
    mu=F(c['mu'])
    z=fr('zeta'); vr=fr('varrho'); zz=tailgate.zeta(ep,N,mu); assert z>=zz[0] and vr>=zz[1]
    I,L,H=tailgate.ineq(ep,N,zz[2],z,vr,mu); assert all(x<=1 for x in I) and max(L)<1; print('tail: lhs/rhs',[round(float(x),4) for x in I],'Lipschitz',[round(float(x),4) for x in L],'zeta/eps %.3g'%float(z/ep))
    A=tailgate.ans(N); s0=3*mu**4; S=4*mu**3; sc=[F(1),mu,4*mu*mu]; Y=[sc[j]*sum(a[j]/s0**k for k,a in enumerate(A)) for j in range(3)]
    ev=lambda L,t:sum(x*t**k for k,x in enumerate(L))
    for nm,pcs,Es,Ws,e_,wide in (('-','Pm','Em','Wm',em,0),('wide','Pm','Ew','Ww',em,1),('+','Pp','Ep','Wp',ep,0)):
        pcs,E,Ws=c[pcs],c[Es],c[Ws]; tight=F(0); mx=0; dmax=0
        st=[F(ev(x,-1),b) for x in pcs[0]]
        need=[abs(st[j]-e_*Y[j])+2*z*sc[j]+(abs(Y[j])*(ep-em) if wide else 0) for j in range(3)]+[abs(st[3]-S)+vr]
        assert all(F(E[j],b)>=need[j] for j in range(4))
        for i in range(n):
            pc=pcs[i]; d=defect(pc,rho,B); l=[l1(x) for x in pc]
            if i: assert all(ev(pc[j],-1)==ev(pcs[i-1][j],1) for j in range(4))
            for W in Ws[i]:
                rr=rhs(E,W,d,l,rho,B,nu); assert all(rr[j]<W[j] for j in range(4)); assert all(w*2**RAD<=b for w in W); E=W; mx=max(mx,max(W))
        pc=pcs[-1]; d=[float(F(x)/b) for x in E]
        kp=conv(pc[0],pc[2]); kk,pp=l1(pc[0]),l1(pc[2]); wk,wp=E[0],E[2]
        # 1+kp <= -cc on the last piece (tube of the last substeps; use sup of W over the piece = last W, W increasing)
        assert all(Ws[-1][0][j]<=E[j] for j in range(4))
        cc=-(1+F(kp[0]+l1(kp[1:]),b*b)+F(kk*wp+pp*wk+wk*wp,b*b)); assert cc>0
        mp=F(pp+wp,4*b)                                                         # |m'| bound
        tau=F(c['taup' if nm=='+' else 'taum'],2**60); q0,m0,k_,p_=[ev(pc[j],tau)/b for j in (3,1,0,2)]
        ds=(abs(q0)+F(E[3],b))/cc; em_=F(E[1],b)+mp*ds
        cen=S-(2*n-1)*F(1,2**rho); xs=cen-tau/2**rho
        ql,qr=F(ev(pc[3],-1)+E[3],b),F(ev(pc[3],1)-E[3],b); assert ql<0<qr and abs(tau)+ds*2**rho<1
        print(nm,'final W',['%.3g'%x for x in d],'slope c %.3f'%float(cc),'|s-s*|<= %.3g'%float(ds),'m(s)=%.4g +- %.3g'%(float(m0),float(em_)))
        if not wide:
            sg=1 if nm=='+' else -1; res=(m0,em_); 
            if nm=='-': sm=m0>0; assert abs(m0)>em_
            else: assert abs(m0)>em_ and (m0>0)!=sm
            print('   sign certified, ratio %.3g'%float(abs(m0)/em_))
        else:
            dk=F(E[0],b)+(l1(pc[1])+E[1])*F(1,b)*ds; dD=F(E[2],b)+F(kk+E[0],b)*F(l1(pc[3])+E[3],b)*ds
            lo,hi=-(xs+ds),-(xs-ds); print('   k0 = %.18f +- %.3g   p0 = %.18f +- %.3g  -sigma_tip in [%.18f,%.18f]'%(float(k_),float(dk),float(p_),float(dD),float(lo),float(hi)))
            tl,th=F(22490776505754,10**13),F(22490776515195,10**13); assert tl<=lo and hi<=th; print('   TipEncl margins %.4g %.4g (enclosure width %.3g)'%(float(lo-tl),float(th-hi),float(hi-lo)))
            assert k_-dk>=F('1.5398') and -p_+dD<=F('2.5009')
            # turning up to sigma=8: sum of exact integrals of K over [xs,8] minus tube
            tot=F(0); err=F(0); r=F(1,2**rho)
            for i in range(n):
                a,bb=S-2*(i+1)*r,S-2*i*r
                lo_,hi_=max(a,xs),min(bb,F(8))
                if lo_>=hi_: continue
                ce=S-(2*i+1)*r; t1,t2=(ce-hi_)/r,(ce-lo_)/r; pr=[F(0)]+[F(x,k+1) for k,x in enumerate(pcs[i][0])]
                tot+=r*(ev(pr,t2)-ev(pr,t1))/b; err+=(hi_-lo_)*F(max(w[0] for w in Ws[i]),b)
            err+=2*ds*F(l1(pcs[-1][0])+E[0],b); print('   turning >= %.12f (need 3.4321)'%float(tot-err)); assert tot-err>=F('3.4321')
    print('ALL CHECKS PASS',round(time.time()-t0,1),'s; file',os.path.getsize(fn))
if __name__=='__main__': main(sys.argv[1])
