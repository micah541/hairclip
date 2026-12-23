"""Recheck of the modulation Gram traces Gamma0, Gamma2 (W, flattened weight, [10.25,ell]) and Gamma2E (rho, [0,X_E]); own whole-curve march of theta, Gamma on tc balls."""
import sys;sys.path.insert(0,'.'); src=open('garding.py').read().split("if __name__")[0].replace("CAP=NN+1+4","CAP=NN+1+5").replace("NN=3;","NN=6;"); exec(src)
def poly(P,s):
    v=s*0
    for c in P.coeffs()[::-1]: v=v*s+c
    return v
def one(sl,t,W_):
    B=W_.at(t); th=-arb.pi()/2; gr=-DS1; gi=arb(0); G0=[arb(0)]*3; G2=[arb(0)]*3; GE=[arb(0)]*3; nr=[arb(0)]*3; L=float(B.ell.mid()); half=float((B.ell/2).lower()); halfu=float((B.ell/2).upper()); F=flat(B.ell); cut=[10.25,16.25,X1f,XEf]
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
                # derivatives through Frenet (no differentiation of balls beyond kappa)
                ks=[C.d(S,k,m) for m in range(6)]; ctx.cap=NN+1; ks=[tr(v,NN+1) for v in ks]; p,q_,n,t1=[tr(v,NN+1) for v in (p,q_,n,co)]; k0,k1,k2,k3,k4,k5=ks
                p1=-k0*q_; q1=1+k0*p; p2=-k1*q_-k0*q1; q2=k1*p+k0*p1; p3=-k2*q_-2*k1*q1-k0*q2; n1=-k0*t1; s1_=k0*n; n2=-k1*t1-k0*s1_; s2_=k1*n+k0*n1; n3=-k2*t1-2*k1*s1_-k0*s2_
                V=[-k2+B.c*p+B.b*n,-k3+B.c*p1+B.b*n1,-k4+B.c*p2+B.b*n2,-k5+B.c*p3+B.b*n3]; S6.append(([p,p1,p2,p3],[n,n1,n2,n3],V))
            def INT(fn):
                o=[]
                for b_,S in enumerate(C.S): ctx.cap=NN+1; o.append(pad(fn(S,S6[b_]).coeffs(),NN+1))
                c,b=o; return 2*r*h*(sum((c[k]*r**k/(k+1) for k in range(0,NN,2)),arb(0))+b[NN]*arb(0,1)*r**NN/(NN+1))
            xm_=float((x0+h*C.um).mid()); xl=xm_-float((r*h).upper()); xh=xm_+float((r*h).upper())
            def cj(S,f,k):   # jets 0..2 of cutoff
                ctx.cap=CAP; z=f(S['x']); return [tr(C.d(S,z,m),NN+1) for m in range(3)]
            if xm_<XEf:
                chi=(lambda x:poly(SM,(XE-x)/3)) if xm_>X1f else (lambda x:x*0+1); J=[cj(S,chi,0) for S in C.S]; R_=[tr(RHO(S['x']),NN+1) for S in C.S]
                for i in range(3):
                    nr[i]+=INT(lambda S,g:R_[C.S.index(S) if 0 else (S is C.S[1])]*J[S is C.S[1]][0]*J[S is C.S[1]][0]*g[i][0]*g[i][0])
                    def f(S,g): j=J[S is C.S[1]]; v=j[2]*g[i][0]+2*j[1]*g[i][1]+j[0]*g[i][2]; return R_[S is C.S[1]]*v*v
                    GE[i]+=INT(f)
            if xm_>10.25:
                zt=(lambda x:poly(SM,(x-arb('10.25'))/6)) if xm_<16.25 else (lambda x:x*0+1); J=[cj(S,zt,0) for S in C.S]
                def wt(S):
                    x=tr(S['x'],NN+1); ctx.cap=NN+1
                    if xm_<L*.45: return WW(x)
                    return WW(F(x)) if xl>halfu else WW(x)+(WW(F(x))-WW(x))*arb(.5,.5) if xh>=half else WW(x)
                w=[wt(S) for S in C.S]
                for i in range(3):
                    G0[i]+=INT(lambda S,g:w[S is C.S[1]]*(J[S is C.S[1]][0]*g[i][1])*(J[S is C.S[1]][0]*g[i][1]))
                    def f(S,g): j=J[S is C.S[1]]; v=j[2]*g[i][1]+2*j[1]*g[i][2]+j[0]*g[i][3]; return w[S is C.S[1]]*v*v
                    G2[i]+=INT(f)
            ik=lambda z:h*Ik(CAP-1,z)+h*rem(KA[1][CAP-1],CAP-1)
            th=tm+ik(r); gr=gmr+I(0,r)+rm(0); gi=gmi+I(1,r)+rm(1)
    d=lambda G:[float((G[i]/nr[i]).upper()) for i in range(3)]; return dict(G0=d(G0),G2=d(G2),GE=d(GE),n=[float(x.sqrt().lower()) for x in nr],end=(th,gr,gi))
if __name__=='__main__':
    for a in sys.argv[1:]:
        sl,k=map(int,a.split(',')); t0=time.time(); W_=Whole(sl); R=None
        for i in range(k):
            r=one(sl,arb((2*i+1)/k-1,1/k*(1+1e-12)),W_); r.pop('end') if k>1 else print(r['end']); R=r if R is None else {q:[(min if q=='n' else max)(x,y) for x,y in zip(R[q],r[q])] for q in r}
        P=json.load(open(S4+'t7/constants.json'))['slabs'][str(sl)]['farg']; s=lambda v:sum(v)**.5
        print(sl,k,round(time.time()-t0,1),'trG0 %.5g (pinned %.5g) trG2 %.5g (%.5g) trGE %.5g (%.5g)'%(s(R['G0']),P['sqrt_lmax_G0'],s(R['G2']),P['sqrt_lmax_G2'],s(R['GE']),P['sqrt_lmax_G2E']),'diagG0',[float('%.4g'%v**.5) for v in R['G0']],'n',R['n'],P['norm_chi_g_min'],flush=True)
