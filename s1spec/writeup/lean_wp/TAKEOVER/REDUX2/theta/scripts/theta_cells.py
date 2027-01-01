"""CERTIFIED stage (python-flint arb, 200 bits, outward): the cell inequalities of `ThetaCert S D` (Lean, Hairclip/ThetaL/Cert.lean).

Statement certified, for n = 0..N-1, every x in [n/2,(n+1)/2] with 0 <= x <= xChi1:   Nmat(n,x) is positive semidefinite, where
  W(n,x) = symmetric 5x5, entries (1-t)Y[n]+t Y[n+1]+t(1-t) sum_j C[n][.][j] t^j, t = 2x-n, integers of out/table.json over 2^30
  Nmat = W' + A^T W + W A + Q - (9/8) sigma sigma^T   (A,Q,sigma: LOG.md, part B).
Method: on each sub-cell [u,v] every entry of the congruent matrix E^T Nmat E - delta I (E = diag(1,1,T^-1): change of the z-basis, exact
doubles; congruence by an invertible matrix does not change the sign) is enclosed by its Taylor polynomial at the midpoint, order 6, with the 6th
coefficient on the ball (base.tm); then an interval Cholesky factorisation (f3.pd). Bisection up to depth 6. delta>0 is the reported margin.
Profile, rho, chi, f_1,f_2,f_3: the INDEP_CHECK library (read only), the same balls as its NumSpectral rows.
usage: python3 -I theta_cells.py [tag] [neg]     neg: negative test (omega raised to 0.06: must fail)"""
import sys,os,json,hashlib,time,resource
HERE='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/REDUX2/theta'; I='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/scripts'; sys.dont_write_bytecode=True; sys.path.insert(0,I)
import f3; from f3 import *
ctx.prec=200
tag=sys.argv[1] if len(sys.argv)>1 else 'run'; NEG='neg' in sys.argv[2:]
J=json.load(open(HERE+'/out/table.json')); N=J['N']; assert J['Hinv']==2
TH=1-1/Q(C2.thFM); OM=Q(C2.thOmega); 
if NEG: OM=Q(Fr(6,100))
Rc=1/Q(C2.thFM); ij=[(i,j) for i in range(5) for j in range(i+1)]
YY=[[Q(Fr(z,2**J['P'])) for z in r] for r in J['Y']]; CC=[[[Q(Fr(z,2**J['P'])) for z in q] for q in r] for r in J['C']]; Y=YY; C_=CC
assert len(Y)==N+1 and len(C_)==N and all(len(r)==15 for r in Y+C_)
assert bool(xChi1<=Q(Fr(N,2))); assert bool(Y[0][0]>0)
DEL=Q(Fr(1,2000)); ddphi=D_(dphi); f3n=lambda x:chi(x)*AD(x)/rho(x)*SC
Tm=arb_mat([[Q(Fr(float(z))) for z in r] for r in J['T']]); Ti=Tm.inv()          # z_g = T z_f, z_f = Ti z_g (Ti: balls containing the exact inverse)
def cof(x):
    K,M,P_,Q_=k(x),m(x),p(x),q(x); h=dphi(x); r=(-phi(x)/2).exp()
    return h,(h*h-ddphi(x)+K*K)/2,(5*K*M+Q_/4)/2,arb(1)/4-3*M*M-K*P_,[r*f1(x),r*f2(x),r*f3n(x)]
def Nent(n,x):
    """the 15 entries of Nmat(n,x), literal formula of the Lean definition"""
    t=x*2-n; W=[[None]*5 for _ in range(5)]; dW=[[None]*5 for _ in range(5)]
    for e,(i,j) in enumerate(ij):
        c=C_[n][e]; s=x*0; ds=x*0; tp=x*0+1
        for l in range(len(c)-1,-1,-1): ds=ds*t+s; s=s*t+c[l]
        W[i][j]=W[j][i]=Y[n][e]*(1-t)+Y[n+1][e]*t+t*(1-t)*s
        dW[i][j]=dW[j][i]=2*(Y[n+1][e]-Y[n][e]+(1-2*t)*s+t*(1-t)*ds)
    h,Sa,l1,c0,g=cof(x); s=[W[1][i]+(Sa if i==0 else -h if i==1 else 0) for i in range(5)]
    A={(0,0):-h/2,(1,1):-h/2,(0,1):1,(2,0):g[0],(3,0):g[1],(4,0):g[2]}; o=[]
    for i,j in ij:
        v=dW[i][j]-s[i]*s[j]/Rc
        for l in range(5):
            if (l,i) in A: v=v+A[l,i]*W[l][j]
            if (l,j) in A: v=v+W[i][l]*A[l,j]
        if (i,j)==(0,0): v=v-c0-OM
        if (i,j)==(1,0): v=v+l1
        o.append(v)
    return o
def cong(o):
    g=lambda i,j:o[ij.index((max(i,j),min(i,j)))]; r=[]
    for i,j in ij:
        if i<2: v=g(i,j)
        elif j<2: v=sum((Ti[a,i-2]*g(a+2,j) for a in range(3)),0*o[0])
        else: v=sum((Ti[a,i-2]*Ti[b,j-2]*g(a+2,b+2) for a in range(3) for b in range(3)),0*o[0])
        r.append(v)
    return r
st=dict(boxes=0,maxdep=0,bad=0); piv=[None]*5
def pivots(X):
    """interval LDL pivots (Schur complements); all lower bounds > 0 iff the factorisation certifies X>0"""
    A=[[(X[i][j]+X[j][i])/2 for j in range(5)] for i in range(5)]; out=[]
    for l in range(5):
        if not bool(A[l][l]>0): return None
        out.append(A[l][l].lower())
        for i in range(l+1,5):
            for j in range(l+1,5): A[i][j]=A[i][j]-A[i][l]*A[l][j]/A[l][l]
    return out
def test(n,u,v,dep):
    E=tm(lambda x:cong(Nent(n,x)),u,v,6); X=[[E[ij.index((max(i,j),min(i,j)))]-(DEL if i==j else 0) for j in range(5)] for i in range(5)]
    st['maxdep']=max(st['maxdep'],dep); pv=pivots(X)
    if pv and pd(arb_mat(X)):
        st['boxes']+=1
        for l in range(5): piv[l]=pv[l] if piv[l] is None or bool(pv[l]<piv[l]) else piv[l]
        return True
    if dep>=6:
        st['bad']+=1
        if st['bad']<4: print('not certified',n,float(u),float(v),[[z.str(4) for z in r] for r in X],flush=True)
        return False
    c=arb(((u+v)/2).mid()); return test(n,u,c,dep+1) and test(n,c,v,dep+1)
def selftest():
    """identity l + d/dx(s^T W s) = Rc (c+sigma.s/Rc)^2 + s^T Nmat s, evaluated in arb with v an explicit function (v, v', v'' and z_i as series)"""
    w=arb(0)
    for x0 in ('0.3','2.7','9.1','20.2','30.9','33.3'):
        x=ser(arb(x0),8); n=int(float(x0)*2); v=(x*Q(Fr(1,3))).sin()+x*x/50; d1,d2=v.derivative(),v.derivative().derivative(); r=(-phi(x)/2).exp(); fs=[f1(x),f2(x),f3n(x)]
        zz=[(rho(x)*v*f).integral()+arb('0.7')*(i+1) for i,f in enumerate(fs)]; s=[r*v,r*d1]+zz; c=r*d2; h,Sa,l1,c0,g=cof(x)
        t=x*2-n; W=lambda e:Y[n][e]*(1-t)+Y[n+1][e]*t+t*(1-t)*sum((z*pw(t,j) if j else z*(t*0+1) for j,z in enumerate(C_[n][e])),t*0)
        G=lambda i,j:ij.index((max(i,j),min(i,j))); F=sum((s[i]*s[j]*W(G(i,j)) for i in range(5) for j in range(5)),t*0); Nn=Nent(n,x)
        l=rho(x)*(Rc*d2*d2-2*h*d1*d2+(h*h-ddphi(x)+k(x)*k(x))*v*d2+(5*k(x)*m(x)+q(x)/4)*v*d1-(c0+OM)*v*v)
        sg=[W(G(1,i))+(Sa if i==0 else -h if i==1 else 0) for i in range(5)]; q_=c+sum((sg[i]*s[i] for i in range(5)),t*0)/Rc
        e=(l+F.derivative()-Rc*q_*q_-sum((s[i]*s[j]*Nn[G(i,j)] for i in range(5) for j in range(5)),t*0))[0]; assert e.contains(0) and abs(float(e))<1e-12 and float(e.rad())<1e-12,(x0,e); w=w.max(abs(e).upper())
    print('identity self-test: |residual| <=',w.str(3),flush=True)
selftest(); t0=time.time(); cl=grid(0,xChi0,1/32)+grid(xChi0,xChi1,1/32); assert cl[0][0].contains(0) and all(u[1] is v[0] or bool((u[1]-v[0]).contains(0)) for u,v in zip(cl,cl[1:])); ok=True; per=[]
for a,b in cl:
    mid=float(((a+b)/2).mid()); n=int(mid*2); eps=arb(10)**-30
    assert (b is cl[-1][1] or bool(b<=Q(Fr(n+1,2))+eps)) and bool(a>=Q(Fr(n,2))-eps); ok=test(n,a,b,0) and ok
    if st['bad']>3: break
print('cells',len(cl),st,'ok',ok,round(time.time()-t0,1),'s',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MB',flush=True)
if NEG: print('NEGATIVE TEST', 'as expected: not certified' if not ok else 'UNEXPECTED PASS'); sys.exit()
sha=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
inp=[HERE+'/out/table.json',os.path.abspath(__file__)]+[I+'/'+z for z in ('f3.py','bx.py','base.py','eit2.py','chk.py','leanx.py','ad.py')]+[SCR+z for z in ('prof_A.pkl','adj_A.pkl')]
json.dump(dict(args=dict(argv=[os.path.basename(sys.argv[0])]+sys.argv[2:],prec=200,inputs={z:sha(z) for z in inp if os.path.exists(z)}),status='PASS' if ok else 'FAIL',cells=N,subcells=st['boxes'],max_bisection=st['maxdep'],
  margin_delta='1/2000: Nmat - delta*(a^2+b^2+|T z|^2) is also positive definite on every cell',ldl_pivots_min_after_margin=[z.str(6) for z in piv],Waa0=Y[0][0].str(15),xChi1=xChi1.str(20),last_node=str(Fr(N,2))),open(HERE+'/out/theta_cells_%s.json'%tag,'w'),indent=1)
