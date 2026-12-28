"""INDEP_CHECK base layer: S1 profile, own rigorous Taylor integration and own existence proof (Krawczyk at a far point).

System (from Shrinker.lean definitions; x = arclength from the tip, T(0) = -i, nu = iT, k = <Gamma'', nu>):
   k' = m,  m' = p/4,  p' = -k q,  q' = 1 + k p          (k_ss = <Gamma,nu>/4)
   k(0)=k0, m(0)=0, p(0)=Dval, q(0)=0
Shooting: unknown (k0,p0). At X=XF the decaying solution has m/k = r, p/k = s with (r,s) in the explicit cone
   r in -(q/4)^{1/3} [1-e,1+e], s in 4 r^2-ish box; we use a coarse cone, its error is damped by the growth of the unstable modes.
Outputs Taylor pieces (order NT, step h) with rigorous remainder balls.
"""
import sys,os,time,pickle,json
from flint import arb,ctx,arb_mat,fmpq
PREC=1000 if len(sys.argv)<2 else int(sys.argv[1]); ctx.prec=PREC     # argv: PREC NT outfile digits
H=fmpq(1,16)
def conv(a,b,n):
    s=arb(0)
    for i in range(n+1): s=s+a[i]*b[n-i]
    return s
def dot(a,b,n):
    return (arb_mat(1,n+1,a[:n+1])*arb_mat(n+1,1,b[n::-1] if n+1<=len(b) else None))[0,0]
def conv(a,b,n): return dot(a,b,n)
def taylor(k0,m0,p0,q0,N):
    k,m,p,q=[k0],[m0],[p0],[q0]
    for n in range(N):
        kq=conv(k,q,n); kp=conv(k,p,n)
        k.append(m[n]/(n+1)); m.append(p[n]/(4*(n+1))); p.append(-kq/(n+1)); q.append((kp+(1 if n==0 else 0))/(n+1))
    return k,m,p,q
def vtaylor(base,v,N):
    k,m,p,q=base; a,b,c,d=[v[0]],[v[1]],[v[2]],[v[3]]
    for n in range(N):
        t1=conv(k,d,n)+conv(q,a,n); t2=conv(k,c,n)+conv(p,a,n)
        a.append(b[n]/(n+1)); b.append(c[n]/(4*(n+1))); c.append(-t1/(n+1)); d.append(t2/(n+1))
    return a,b,c,d
def hor(c,t):
    s=arb(0)
    for x in reversed(c): s=s*t+x
    return s
def apriori(u0,f,h):
    """box U with u0+[0,h] f(U) inside U"""
    I=arb(h)/2; I=arb((I).mid(), I.mid())   # [0,h]
    U=[x+I*y for x,y in zip(u0,f(u0))]
    for it in range(60):
        V=[x+I*y for x,y in zip(u0,f(U))]
        if all(U[i].contains(V[i]) for i in range(len(U))): return U
        U=[arb(v.mid(), v.rad()*arb('1.2')+u.rad()*arb('0.1')+arb('1e-400')) for v,u in zip(V,U)]
    raise RuntimeError('apriori')
def fb(u): k,m,p,q=u; return [m,p/4,-k*q,1+k*p]
def step(u0,V,h,N):
    """one rigorous step; V list of variational columns. returns coeffs with last coefficient = enclosure over U (remainder)"""
    U=apriori(u0,fb,h)
    base=taylor(*u0,N); rb=taylor(*U,N+1)
    coef=[list(b)+[r[N+1]] for b,r in zip(base,rb)]
    ha=arb(h); u1=[hor(c,ha) for c in coef]
    V1=[]
    for v in V:
        def fv(w): k,m,p,q=U; a,b,c,d=w; return [b,c/4,-(k*d+q*a),k*c+p*a]
        W=apriori(v,fv,h); vb=vtaylor(base,v,N); vr=vtaylor(rb,W,N+1)
        V1.append([hor(list(x)+[y[N+1]],ha) for x,y in zip(vb,vr)])
    return coef,u1,V1
def shoot(k0,p0,X,N,keep=None,var=True,log=False):
    u=[k0,arb(0),p0,arb(0)]; V=[[arb(1),arb(0),arb(0),arb(0)],[arb(0),arb(0),arb(1),arb(0)]] if var else []
    n=int(X/H)
    for i in range(n):
        c,u,V=step(u,V,H,N)
        if keep is not None: keep.append(c)
        if log and i%160==0: print(i*float(H),[float(z) for z in u],float(u[0].rad()) ,flush=True)
    return u,V
OUT='/home/claude/s1spec/indep_check_scratch/'
NT=100 if len(sys.argv)<3 else int(sys.argv[2])
PK='prof.pkl' if len(sys.argv)<4 else sys.argv[3]; DG=110 if len(sys.argv)<5 else int(sys.argv[4])
def FJ(k0,p0,X,e=None):
    u,V=shoot(k0,p0,X,NT); k,m,p,q=u; a=(q/4).root(3)
    r=-a; s=4*a*a
    if e is not None: r=r*arb(1,e); s=s*arb(1,e)      # disc |(rho,varsigma)|<=e is inside this box
    F=[m-r*k,p-s*k]
    # derivative of F in (k0,p0), with r,s frozen for interval use (r,s are "for some r,s in the box"), q-derivative kept for the Newton point run
    J=[]
    for i in (0,1):
        row=[]
        for v in V:
            dk,dm,dp,dq=v
            if e is None:
                da=dq/(12*a*a); row.append(dm-r*dk+da*k if i==0 else dp-s*dk-8*a*da*k)
            else: row.append(dm-r*dk if i==0 else dp-s*dk)
        J.append(row)
    return F,J,u
def main():
    t0=time.time(); k0,p0=arb('1.53982063787'),arb('-2.50080627662')
    for X in (8,8,14,20,28,40,60,80,80):
        F,J,u=FJ(arb(k0.mid()),arb(p0.mid()),X); d=J[0][0]*J[1][1]-J[0][1]*J[1][0]
        dk=(F[0]*J[1][1]-J[0][1]*F[1])/d; dp=(J[0][0]*F[1]-J[1][0]*F[0])/d
        k0=arb((k0-dk).mid()); p0=arb((p0-dp).mid()); print(X,float(dk),float(dp),float(u[0]),round(time.time()-t0,1),flush=True)
    # Krawczyk: for every (r,s) in the cone box there is exactly one zero of F(.;r,s) in the box around (k0,p0)
    e=arb('0.03'); X=80
    F,J,u=FJ(k0,p0,X,e); q=u[3]; a=(q/4).root(3)
    # outward-pointing test of the disc rho^2+vs^2 = e^2 for x>=X (a'/a = (1+kp)/(3q) <= 1.001/(3q)):
    al=(arb(1.001)/(3*q)); ok=bool(a*e*e-a*(e**3)*3-al*(e+2*e)*(1+e)*1>0)
    d=J[0][0]*J[1][1]-J[0][1]*J[1][0]; Y=[[J[1][1]/d,-J[0][1]/d],[-J[1][0]/d,J[0][0]/d]]; Y=[[arb(z.mid()) for z in r] for r in Y]
    n0=max(float(abs(Y[i][0]*F[0]+Y[i][1]*F[1]).upper()) for i in (0,1)); rad=arb(4*n0)
    K0=arb(k0.mid(),rad); P0=arb(p0.mid(),rad)
    F2,J2,u2=FJ(K0,P0,X,e); C=[[(1 if i==j else 0)-(Y[i][0]*J2[0][j]+Y[i][1]*J2[1][j]) for j in (0,1)] for i in (0,1)]
    kr=[abs(Y[i][0]*F[0]+Y[i][1]*F[1])+ (abs(C[i][0])+abs(C[i][1]))*rad for i in (0,1)]
    good=all(bool(z<rad) for z in kr)
    print('cone outward',ok,'krawczyk',good,[float(z) for z in kr],float(rad),'contraction',[[float(abs(z).upper()) for z in r] for r in C],flush=True)
    assert ok and good
    keep=[]; ctx.prec=PREC; u,_=shoot(K0,P0,X,NT,keep=keep,var=False)
    ctx.prec=300 if DG==110 else 600
    pk=[[[ (x.mid().str(DG,radius=False),float(x.rad().upper())*(1+1e-10)+1e-300+float(abs(x).upper())*10.0**(1-DG)*(1+1e-9)) for x in c] for c in cs] for cs in keep]
    pickle.dump(dict(k0=(K0.mid().str(DG+20,radius=False),float(rad)),p0=(P0.mid().str(DG+20,radius=False),float(rad)),H=(1,16),X=X,NT=NT,pieces=pk),open(OUT+PK,'wb'))
    print('k0',K0.str(60),'p0',P0.str(60),'end',[z.str(8) for z in u],round(time.time()-t0,1),flush=True)
if __name__=='__main__': main()
