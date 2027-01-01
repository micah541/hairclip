"""500-bit float check (non-rigorous) of CfTab.coef (140 literals) and of the tiny strip literals M_STRIP_00, C3S_*: literal Lean formulas, central differences h=1e-15."""
import sys; W=sys.argv[1]; NP=int(sys.argv[2]) if len(sys.argv)>2 else 15; sys.argv=['x','none']; exec(open('e0t.py').read())
from flint import arb,ctx; ctx.prec=500
mid=lambda a:arb(arb(a).mid()); A=lambda v:arb(float(v)); H=arb(10)**-15
class R_:  # names used inside the lambdas
    pass
def q2(s): return re.sub(r'(?<![\w.])(\d+) ?/ ?(\d+)',r'(arb(\1)/\2)',s)
t=rd('E02S/E0TDefs.lean'); FN={}
for m in re.finditer(r'def (TcC\d|cdrF) \(([^:]*?) : ℝ\) : ℝ :=\n  (.*)\n',t):
    FN[m[1]]=eval('lambda %s: %s'%(','.join(m[2].split()),q2(re.sub(r'\((-?[\d./ ]+) : ℝ\)',r'(\1)',m[3])).replace('^','**').replace('Real.sqrt','(lambda z:arb(z).sqrt())')))
def pt(x,strip):
    C=Ctx(np.array([float(x)]),strip); g=lambda v:A(np.atleast_1d(v)[0])
    return dict(a=(g(C.f1),g(C.f2),g(C.k),g(C.m),g(C.p)),q=g(C.q),X=tuple(g(z) for z in C.X),P=[g(z) for z in C.P],H=[g(z) for z in C.H])
def Tc(c,U,W_): a=(*c['a'],*c['X'],*U); return mid(FN['TcC0'](*a)*W_[0]+FN['TcC1'](*a)*W_[1]+FN['TcC2'](*a)*W_[2])
ST={0:{0:1},1:{-1:Fr(-1,2),1:Fr(1,2)},2:{-1:1,0:-2,1:1},3:{-2:Fr(-1,2),-1:1,1:-1,2:Fr(1,2)},4:{-2:1,-1:-4,0:6,1:-4,2:1}}
rat=lambda z:arb(Fr(z).numerator)/Fr(z).denominator
if W=='cf':
    LIT={}
    for a in re.findall(r'\| (\d), (\d), (\d), (\d) => (\S+)',rd('Redux2/CfTable.lean')): LIT[tuple(map(int,a[:4]))]=float(a[4])
    lo=[0,1,2,4,8,12,16.25]; hi=[1,2,4,8,12,16.25,xC0]; worst={}
    for Q in range(7):
        for x in np.linspace(lo[Q],hi[Q],NP):
            c=pt(x,False)
            for al in(-1e-3,0.,1e-3):
                U=[mid(c['P'][j]*A(al)+c['H'][j]*A(al)**2) for j in range(3)]; D0=None
                for y in((0,0),(.01,.01),(.01,-.01),(-.01,.01),(-.01,-.01)):
                    G={}
                    for i in range(-2,3):
                        for j in range(-2,3):
                            h0,h1_=rat(Fr(y[0]).limit_denominator(1000))+i*H,rat(Fr(y[1]).limit_denominator(1000))+j*H; f=[Tc(c,[U[0]+h0,U[1]+h1_,U[2]+h],[h0,h1_,h]) for h in(0,1,-1)]; G[i,j]=(f[0],(f[1]-f[2])/2,(f[1]+f[2])/2-f[0])
                    D={}
                    for l in range(3):
                        for i in range(5):
                            for j in range(5-i): D[l,i,j]=sum((rat(ST[i][a]*ST[j][b])*G[a,b][l] for a in ST[i] for b in ST[j]),arb(0))/H**(i+j)
                    if y==(0,0): D0=D
                    for l in range(3):
                        for i in range(4):
                            for j in range(4-i):
                                if i+j+l<3: continue
                                v=abs(D0[l,i,j])
                                if i+j==3: v=v+(abs(D[l,i+1,j])+abs(D[l,i,j+1]))/400
                                elif y!=(0,0): continue
                                v=float(v)/fa(i)/fa(j); K=(Q,i,j,l); 
                                if v>worst.get(K,(0,))[0]: worst[K]=(v,x,al,y)
    r=sorted(((v[0]/LIT.get(K,0) if LIT.get(K,0) else (9e9 if v[0]>0 else 0)),K,v) for K,v in worst.items()); print('literals',len(LIT),'evaluated',len(worst),'max ratio',r[-1],'violations',[z for z in r if z[0]>1]); print('missing',[K for K in LIT if K not in worst])
    for z in r[-8:]: print(z)
else:
    import itertools; w={}
    def up(n,v): w[n]=max(w.get(n,0),float(abs(v)))
    for x in np.linspace(xC0,xC1,61):
        c=pt(x,True); u=lambda b,j:c['P'][j]*b+c['H'][j]*b*b
        def t00(b): U=[u(b,j) for j in range(3)]; return (Tc(c,[U[0]+H,U[1],U[2]],[1,0,0])-Tc(c,[U[0]-H,U[1],U[2]],[1,0,0]))/(2*H)
        cd=lambda b:FN['cdrF'](c['a'][0],c['a'][2],c['a'][3],c['a'][4],c['q'],c['X'][0],c['X'][1],u(b,0),u(b,1))
        for b in(-2.5e-4,0.,2.5e-4):
            b=A(b); K=arb(10)**-12
            for s in(1,-1): up('M_STRIP_00',(t00(b+K)+s*cd(b+K)-t00(b-K)-s*cd(b-K))/(2*K))
            U=[u(b,j) for j in range(3)]
            for y in itertools.product((-.02,0,.02),repeat=3):
                y=[rat(Fr(z).limit_denominator(100)) for z in y]; f=lambda h:Tc(c,[U[j]+y[j]+h[j]*H for j in range(3)],[y[j]+h[j]*H for j in range(3)])
                for idx in((2,0,1),(2,1,0),(3,0,0)):
                    v=sum((rat(ST[idx[0]][a]*ST[idx[1]][b_]*ST[idx[2]][d])*f((a,b_,d)) for a in ST[idx[0]] for b_ in ST[idx[1]] for d in ST[idx[2]]),arb(0))/H**3; up('C3S_%d%d%d'%idx,v/fa(idx[0]))
    for n,v in w.items():
        if n=='C3S_300': v/=1
        rep(n,v,lc[n])
