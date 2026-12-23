"""gam_j = (sum_i int T_j (d^{j+1} g_i^s)^2)^(1/2) of Lemma F (exact ramp, flattened Y), and the same integrals for p, n, cp+bn, V~s separately (switch)."""
from math import comb
import sys;sys.path.insert(0,'.'); src=open('garding.py').read().split("if __name__")[0].replace("CAP=NN+1+4","CAP=NN+1+5").replace("NN=3;","NN=6;"); exec(src)
SX_=arb('2.2490776515')
def poly(P,s):
    v=s*0
    for c in P.coeffs()[::-1]: v=v*s+c
    return v
def gam(sl,t,W_):
    B=W_.at(t); th=-arb.pi()/2; gr=-DS1; gi=arb(0); GG={}; G2=[arb(0)]*3; GE=[arb(0)]*3; nr=[arb(0)]*3; L=float(B.ell.mid()); half=float((B.ell/2).lower()); halfu=float((B.ell/2).upper()); F=flat(B.ell); cut=[14+float(SX_.mid()),22+float(SX_.mid())]; LNR=(arb(22)/14).log()
    for e,E in enumerate(B.els):
        x0,h=E.x,E.h; xm,hm=float(x0.mid()),float(h.mid()); us=[0.]+[(c-xm)/hm for c in cut if e<40 and 1e-9<(c-xm)/hm<1-1e-9]+[1.]; seg=[]
        # exact theta poly on the element (time-Taylor): theta(u)=th_e+h*int kappa
        P=sum((p*sum((E.M[i,m]*E.sp[m] for m in range(MT+1)),arb(0)) for i,p in enumerate(PHL+PHR+E.PB)),arb_poly([0])) if 0 else None
        for a,b in zip(us,us[1:]):
            m=max(1,int(np.ceil((b-a)*hm/(.04 if xm<34.3 else .04*xm)))); seg+=[(a+(b-a)*i/m,a+(b-a)*(i+1)/m) for i in range(m)]
        for ua,ub in seg:
            C=Cell(E,B,ua,ub); r=C.r; out=[]; KA=[pad(S['k'].coeffs(),CAP) for S in C.S]
            Ik=lambda n,z:sum((KA[0][k]*z**(k+1)/(k+1) for k in range(n)),arb(0))
            rem=lambda c,n:c*arb(0,1)*r**(n+1)/(n+1)
            tm=th+h*(-Ik(CAP-1,-r)+rem(KA[1][CAP-1],CAP-1)); ctx.cap=CAP+1
            def TT(S,ball):
                z=arb(0,1)*r if ball else arb(0); k=arb_series(pad(S['k'].coeffs(),CAP),CAP+1); return k.integral()*h+tm+(z*h*KA[1][0] if ball else 0)
            T0,T1=TT(C.S[0],0),TT(C.S[1],1); cs=[(T.cos(),T.sin()) for T in (T0,T1)]
            I=lambda j,z:h*(sum((cs[0][j].coeffs()[k]*z**(k+1)/(k+1) for k in range(CAP-1)),arb(0)))
            rm=lambda j:h*rem(cs[1][j].coeffs()[CAP-1],CAP-1)
            gmr,gmi=gr-I(0,-r)+rm(0),gi-I(1,-r)+rm(1)
            S6=[]
            for b_,S in enumerate(C.S):
                ctx.cap=CAP; z=arb(0,1)*r*h if b_ else arb(0); co,si=[tr(v,CAP) for v in cs[b_]]; Gr=tr(cs[b_][0].integral(),CAP)*h+gmr+z; Gi=tr(cs[b_][1].integral(),CAP)*h+gmi+z
                p=Gi*co-Gr*si; q_=Gr*co+Gi*si; n=-si; k=S['k']; ih=S['ih']
                ks=[C.d(S,k,m) for m in range(5)]; ctx.cap=NN+1; ks=[tr(v,NN+1) for v in ks]; P=[tr(p,NN+1)]; Q=[tr(q_,NN+1)]; N=[tr(n,NN+1)]; T=[tr(co,NN+1)]
                for m in range(4):
                    f=lambda A:sum((comb(m,l)*ks[l]*A[m-l] for l in range(m+1)),arb(0)); p_,q__,n_,t_=-f(Q),(1 if m==0 else 0)+f(P),-f(T),f(N); P.append(p_);Q.append(q__);N.append(n_);T.append(t_)
                S6.append((P,N,[B.c*x+B.b*y_ for x,y_ in zip(P,N)]))
            def INT(fn):
                o=[]
                for b_,S in enumerate(C.S): ctx.cap=NN+1; o.append(pad(fn(S,S6[b_]).coeffs(),NN+1))
                c,b=o; return 2*r*h*(sum((c[k]*r**k/(k+1) for k in range(0,NN,2)),arb(0))+b[NN]*arb(0,1)*r**NN/(NN+1))
            xm_=float((x0+h*C.um).mid()); xl=xm_-float((r*h).upper()); xh=xm_+float((r*h).upper()); ym=xm_-float(SX_.mid()); yl=B.ell-SX_
            if ym>14:
                def wt(S,j):
                    ctx.cap=NN+1; y=tr(S['x'],NN+1)-SX_; hf=float((yl/2).mid())
                    Ys=[y] if xh-float(SX_.mid())<hf*.99999 else [flat(yl)(y)] if xl-float(SX_.mid())>hf*1.00001 else None
                    if Ys is None: z=flat(yl)(y); Ys=[z+(y-z)*arb(.5,.5)]
                    Y=Ys[0]; w=28*(Y*Y*Y*Y if j==3 else Y*Y if j==2 else Y*0+1 if j==1 else 1/(Y*Y))
                    if ym<22: u=(y*(arb(1)/14)).log()*(1/LNR); e=poly(SM,u); w=w*e*e
                    return w
                for j in range(4):
                    for i in range(3): GG[j,i]=GG.get((j,i),arb(0))+INT(lambda S,g:wt(S,j)*g[i][j+1]*g[i][j+1])
            ik=lambda z:h*Ik(CAP-1,z)+h*rem(KA[1][CAP-1],CAP-1)
            th=tm+ik(r); gr=gmr+I(0,r)+rm(0); gi=gmi+I(1,r)+rm(1)
    return GG
if __name__=='__main__':
    PC={r['slab']:r for r in json.load(open(S4+'p2/t8se/constants/constants_b1.json'))['per_slab']}
    for a in sys.argv[1:]:
        sl,k=map(int,a.split(',')); t0=time.time(); W_=Whole(sl); R=[0.]*4; n=PC[sl]['norms']; nr=[arb(n['Np']),arb(n['Nn']),arb(n['nV'])]
        for i in range(k): g=gam(sl,arb((2*i+1)/k-1,1/k*(1+1e-12)),W_); R=[max(R[j],up(sum((g[j,i]/nr[i]**2 for i in range(3)),arb(0)).sqrt())) for j in range(4)]
        print(sl,k,round(time.time()-t0,1),'gam',R,'rel to pinned',[float('%.2g'%(R[j]/PC[sl]['lev'][str(j)]['gam']-1)) for j in range(4)],flush=True)
