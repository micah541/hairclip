"""M-4: every solution of the profile equation that (i) starts in the step-1 box of (D,k0) and (ii) has a conical end (k,m,p -> 0) starts in the tiny box of prof.pkl
(radius 1.4e-103), for which all rows of this checker are proved.  So the step-1 curve S1, which step 4 uses, is covered.
Lemma (hand). y=(k, m/a, p/(4a^2)), a=(q/4)^{1/3}: y'=a C y+d diag(0,-1,-2) y, C=[[0,1,0],[0,0,1],[-1,0,0]] (orthogonal; -1 on u0=(1,-1,1)/sqrt3, symmetric part 1/2 on u0^perp),
 d=a'/a=(1+kp)/(3q). y=u u0+v, v _|_ u0. As |diag| <= 2:  (|v|^2)' >= a|v|^2-4d|v||y|,  (u^2)' <= -2a u^2+4d|u||y|.
 If |v|=e|u| then (|v|^2-e^2u^2)' >= e u^2(3a e-4d(1+e)sqrt(1+e^2)) > 0 under (C1); if |v|>=e|u| then (|v|^2)' >= |v|^2(a-4d sqrt(1+1/e^2)) > 0 under (C2), bounded below by a constant.
 So a solution outside the cone |v|<=e|u| at some x1 stays outside and |v| -> oo: a decaying solution is in the cone for every x>=x1. (C1),(C2) are monotone in q (a grows, d falls).
 Used for sigma>=8 with |kp|<=1e-3, q>=7.9999 there [step-1 theorem, s1_proof.tex Prop. 2 and (d): |p|<=1.01e-3, |k|<=1.26e-4*...]; |kp|<=1e-3 needs only |k|<=0.9.
Computation: interval Newton for (y1+y2, y2+y3) = small (cone) at X, a the value at the solution; box after box."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.argv=sys.argv[:1]
import prof,time
from prof import *
import chk; from chk import Rep,Fr,Q,SCR as SC_
PT=arb('1.01')/1000     # step-1 theorem (tail bounds, s1_proof.tex (d)): |p|<=PT for sigma>=8
def cone(q,k,e):
    """a, bound of |y1+y2|, |y2+y3| in the cone (|v1+v2|<=sqrt2|v|<=sqrt2 e|u|, |u|<=sqrt3|k|/(1-sqrt2 e)), conditions (C1),(C2)"""
    a=(q/4).root(3); d=arb('1.001')/(3*q); s2=arb(2).sqrt(); c1=3*a*e-4*d*(1+e)*(1+e*e).sqrt(); c2=a-4*d*(1+1/(e*e)).sqrt(); assert bool(s2*e<1)
    k=abs(k); k=k.upper(); t=(PT/(4*a*a)).upper(); k=arb(t if bool(t<k) else k)      # |u|/sqrt3 <= |y_i|+sqrt(2/3)e|u| for i=1 (k) and i=3 (p/(4a^2))
    return a,(s2*e*arb(3).sqrt()*k/(1-s2*e)).upper(),bool(c1>0) and bool(c2>0),(float(c1.lower()),float(c2.lower()))
def tube(K0,P0,X,N):
    """enclosure of (u,V) at X over the box: at every step u is intersected with its mean-value form u(centre)+V(box)(z-centre)"""
    kc,pc=arb(K0.mid()),arb(P0.mid()); D_=[K0-kc,P0-pc]; uc=[kc,arb(0),pc,arb(0)]; u=[K0,arb(0),P0,arb(0)]; V=[[arb(1),arb(0),arb(0),arb(0)],[arb(0),arb(0),arb(1),arb(0)]]
    for i in range(int(X/H)):
        _,u,V=step(u,V,H,N); _,uc,_=step(uc,[],H,N); u=[a.intersection(b+V[0][j]*D_[0]+V[1][j]*D_[1]) for j,(a,b) in enumerate(zip(u,uc))]
    return uc,u,V
def newton(K0,P0,X,e,NTv):
    kc,pc=arb(K0.mid()),arb(P0.mid()); u,U,V=tube(K0,P0,X,NTv)
    a,g,ok,c=cone(U[3],U[0],e)       # a: the (fixed, unknown) value for the solution in question
    J=[[V[j][0]+V[j][1]/a for j in (0,1)],[V[j][1]/a+V[j][2]/(4*a*a) for j in (0,1)]]
    # preconditioned: z-c in -(YJ)^{-1} Y F ; YJ=I-C, |C|<1
    M=[[arb(z.mid()) for z in w] for w in J]; d=M[0][0]*M[1][1]-M[0][1]*M[1][0]; Y=[[M[1][1]/d,-M[0][1]/d],[-M[1][0]/d,M[0][0]/d]]
    c_=[sum((abs((1 if i==j else 0)-Y[i][0]*J[0][j]-Y[i][1]*J[1][j]) for j in (0,1)),arb(0)) for i in (0,1)]; C=arb(max(float(z.upper()) for z in c_))*(1+arb('1e-12'))
    if not bool(C<1): return None,ok,float(C),c
    B=[K0,P0]
    for it in range(60):         # the same integration, the cone bound re-evaluated with |k(X)| over the current box (mean value form about the centre)
        kX=U[0].intersection(u[0]+V[0][0]*(B[0]-kc)+V[1][0]*(B[1]-pc)); g=cone(U[3],kX,e)[1]; G=arb(0,g)
        F=[u[0]+u[1]/a-G,u[1]/a+u[2]/(4*a*a)-G]; YF=[Y[i][0]*F[0]+Y[i][1]*F[1] for i in (0,1)]
        E=C/(1-C)*arb(0).max(abs(YF[0])).max(abs(YF[1])); E=arb(0,E.upper())          # z-c=-YF+C-part, |z-c|<=|YF|/(1-C) (max norm)
        n=[kc-YF[0]+E,pc-YF[1]+E]
        if not(B[0].overlaps(n[0]) and B[1].overlaps(n[1])): return n,ok,float(C),c        # no solution in the box
        r=B[0].rad(); B=[B[0].intersection(n[0]),B[1].intersection(n[1])]
        if bool(arb(B[0].rad())>arb(r)*0.9): break
    return B,ok,float(C),c
if __name__=='__main__':
    ctx.prec=400; R=Rep('s1link'); d=pickle.load(open(SC_+'prof.pkl','rb')); T=[arb(*d['k0']),arb(*d['p0'])]
    lo=lambda a,b:arb(a).union(arb(b)); K0,P0=lo('1.539789','1.539858'),-lo('2.500798','2.500813'); print('step-1 box',K0.str(8),P0.str(8))
    assert K0.contains(T[0]) and P0.contains(T[1])
    hist=[]
    # first pass: 8 x 2 sub-boxes, each reduced (or excluded) by one Newton step at X=13; then the hull of what is left
    kl,kh,pl,ph=arb('1.539789'),arb('1.539858'),arb('-2.500813'),arb('-2.500798'); L=[]; n1,n2=8,2
    for i in range(n1):
        for j in range(n2):
            a=(kl+(kh-kl)*i/n1).union(kl+(kh-kl)*(i+1)/n1); b=(pl+(ph-pl)*j/n2).union(pl+(ph-pl)*(j+1)/n2); N,ok,C,c=newton(a,b,fmpq(13),arb('0.1'),40)
            if N is None or not ok: R.row('S1 link: first pass',None,None,None,status='UNDECIDED',note='sub-box %d,%d |C|=%g'%(i,j,C)); sys.exit(1)
            if a.overlaps(N[0]) and b.overlaps(N[1]): L.append((a.intersection(N[0]),b.intersection(N[1]))); print('kept',i,j,'|C|',C,float(L[-1][0].rad()),float(L[-1][1].rad()),flush=True)
    K0,P0=L[0]
    for a,b in L[1:]: K0,P0=K0.union(a),P0.union(b)
    hist.append(('13 (%d sub-boxes, %d kept)'%(n1*n2,len(L)),'0.1',C,float(K0.rad()),float(P0.rad()))); print('after first pass',float(K0.rad()),float(P0.rad()),flush=True)
    X=13; st=4; rep=0
    while True:
        e='0.1' if X<20 else '0.05' if X<30 else '0.03'
        if X==80: ctx.prec=1000
        N,ok,C,c=newton(K0,P0,fmpq(X),arb(e),40 if X<=30 else 60 if X<80 else NT); r0=float(K0.rad())
        print('X',X,'cone conditions',ok,'(%.3f,%.3f)'%c,'|C| %.3g'%C,'radius',None if N is None else '%.3g'%float(N[0].rad()),round(time.time()-R.t),flush=True)
        if ok and N is not None:
            assert K0.overlaps(N[0]) and P0.overlaps(N[1]); K0,P0=K0.intersection(N[0]),P0.intersection(N[1]); hist.append((X,e,'%.2g'%C,'%.2g'%float(K0.rad()),'%.2g'%float(P0.rad())))
            if T[0].contains(K0) and T[1].contains(P0): break
            if (float(K0.rad())<r0/4 or X>=80) and rep<(1 if X<80 else 6): rep+=1; continue
            if X>=80: break
            last=X; X=min(80,X+st); rep=0
        else:
            st=(X-last)//2; X=last+st
            if not ok or st<1: break
    ok=T[0].contains(K0) and T[1].contains(P0)
    R.row('S1 link: decaying solutions of the step-1 box lie in the prof.pkl box',None,None,None,status='PASS' if ok else 'UNDECIDED',note='final radii %.3g %.3g, prof.pkl %.3g; chain (X,e,|I-YJ|,rad k0,rad p0): %s'%(float(K0.rad()),float(P0.rad()),float(T[0].rad()),hist))
