"""(a) t9chart.true_Q vs own evaluation of D_t^j F_t at random jets (exact mode), and |Q^t-Q^b| <= sum (|l|+r)|eta| in symbolic mode.
(b) own float recomputation of the hand-off windows E_0..E_3 at slab 180, tc = 1-1/1024, from the store (fitted knots) with the certified frame midpoint."""
import sys; sys.dont_write_bytecode=True
exec(open('r6_resid.py').read().split("for sl in map")[0]); sys.path.insert(0,S+'p2'); import t9chart as TC,random,math,json
random.seed(3); ctx.prec=600; hh=arb(10)**-30; f=math.factorial
R=lambda s:arb(random.uniform(-s,s)); w=0; viol=0; tight=0
def Qtrue(y0,ph,k,ratio,eta,n=4):
    """series in u; own code: positions by integration, D = (Yt/Yt') d/du"""
    L=6; kj=[k[i]*y0**(i+1)/f(i) for i in range(4)]+[arb(0)]*4; P=[ph]+[kj[i]/(i+1) for i in range(L)]
    def sc(p):
        c,s=[p[0].cos()],[p[0].sin()]
        for m in range(1,L):
            c.append(-sum((i*p[i]*s[m-i] for i in range(1,m+1)),arb(0))/m); s.append(sum((i*p[i]*c[m-i] for i in range(1,m+1)),arb(0))/m)
        return c,s
    ml=lambda a,b:[sum((a[i]*b[m-i] for i in range(m+1)),arb(0)) for m in range(min(len(a),len(b)))]
    C,Sn=sc(P); e=[eta[i]/f(i) for i in range(5)]+[arb(0)]*3; Y=[ratio]+[C[i]/(i+1) for i in range(L-1)]; Z=[arb(0)]+[Sn[i]/(i+1) for i in range(L-1)]
    Yt=[a-b for a,b in zip(Y,ml(e,Sn))]; Zt=[a+b for a,b in zip(Z,ml(e,C))]; d=lambda a:[a[i]*i for i in range(1,len(a))]
    def dv(a,b):
        o=[]
        for m in range(min(len(a),len(b))): o.append((a[m]-sum((o[i]*b[m-i] for i in range(m)),arb(0)))/b[0])
        return o
    F=dv(d(Zt),d(Yt)); r=dv(Yt[:-1],d(Yt)); out=[F[0]]
    for j in range(3): F=ml(r,d(F)); out.append(F[0])
    return out
for t in range(40):
    y0=arb(random.uniform(14,300)); ph=R(.3); k=[R(.3)/y0**(i+1) for i in range(4)]; ratio=1+R(.05); bx=[1e-3,1e-3,1e-2,1e-1,.5]; eta=[R(b) for b in bx]
    p,kh,Sb,Cb,Yb=TC.base_series(y0,ph,k,ratio); own=Qtrue(y0,ph,k,ratio,eta); q,_,_=TC.true_Q(kh,Sb,Cb,Yb,eta)
    b0=Qtrue(y0,ph,k,ratio,[arb(0)]*5); qb=TC.base_Q(Sb,Cb,Yb)
    w=max([w]+[float(abs(x-y.c).mid()) for x,y in zip(own,q)]+[float(abs(x-y[0]).mid()) for x,y in zip(b0,qb)])
    for i in range(4): TC.BOX[i]=arb(bx[i])
    qs,_,_=TC.true_Q(kh,Sb,Cb,Yb)
    for j in range(4):
        d=own[j]-b0[j]; ln=sum((v*eta[i] for i,v in qs[j].l.items()),arb(0)); r=sum((v*abs(eta[i]) for i,v in qs[j].r.items()),arb(0)); q_=float((abs(d-ln)/r).mid()); tight=max(tight,q_); viol+=q_>1
print('(a) max |own - t9chart| %.1e; remainder violations %d/160, max used fraction %.3f'%(w,viol,tight))
ctx.prec=160; B=SlabBase(180,poldir=S+'t1/polished_v2'); B.mesh.xtip=np.load('xtip_fit.npy'); B._mesh_tms(); B._scalars(); C=Cur(B,arb(1-1/1024)); ift=json.load(open(S+'p2/out/t9_ift.json')); W_=json.load(open(S+'p2/out/t9_win.json'))
al,xc,lam,Th=[sum(ift[q])/2 for q in ('alpha','xc','lam','Theta')]; gx=np.linspace(50,392,1400); D=[]
for x in gx:
    X=arb(float(x)); e=C.loc(X); h=C.k[e+1]-C.k[e]; s=(X-C.k[e])*2/h-1; p=C.p[e]; k=[]
    for j in range(4): k.append(arb((p(s)*(2/h)**j).mid())); p=p.derivative()
    th,_=C.theta(e,X); y=((C.W(X)-arb(xc))/arb(lam)*(-I*arb(Th)).exp()).real; y=arb(y.mid()); D.append([float(y.mid())]+[float(v.mid()) for v in Qtrue(y*arb(lam),arb((th-arb(Th)).mid()),k,arb(1),[arb(0)]*5)])
D=np.array(D); y=D[:,0]; q=1.0246; z=[D[:,j+1]-q**j*1.3056*al*y**q for j in range(4)]
m=(y>=253)&(y<=379.5); print('(b) windows at y=253, own:',['%.3e'%np.trapezoid(28/y[m]**2*zz[m]**2,y[m]) for zz in z],'script (arb upper)',['%.3e'%v for v in W_['windows_max']])
m=(y>60)&(y<150); print('    alpha fitted from f/(1.3056 y^1.0246) on [60,150]: %.4e, certified'%np.mean(D[m,1]/(1.3056*y[m]**q)),ift['alpha'])
