"""float samples of ThetaPiv (pivots) and of HdTab hd_A0, hd_B0, hd_EA1 (inf over fine grids). usage thhd.py th|hd"""
import sys; W=sys.argv[1]; exec(open('nl0own.py').read())
if W=='th':
    D=rd('ThetaL/Table.lean'); g=lambda n:ast.literal_eval(re.search(r'def %s : List \(List ℤ\) := (\[.*?\])\s*(?=\n\n|\ndef|\n/--|\nend)'%n,D,re.S)[1]); tY=sum([g('thY%d'%i) for i in range(10)],[]); tC=[g('thC%d'%i) for i in range(69)]
    Yv=lambda n,e:(tY[n][e] if n<len(tY) and e<len(tY[n]) else 0)/2**30; Cv=lambda n,e:[(tC[n][e][j] if e<len(tC[n]) and j<len(tC[n][e]) else 0)/2**30 for j in range(5)]
    eI=lambda i,j:max(i,j)*(max(i,j)+1)//2+min(i,j); best=[9e9]*5; where=[None]*5
    def w_(n,e,x): t=2*x-n; c=Cv(n,e); return (1-t)*Yv(n,e)+t*Yv(n+1,e)+t*(1-t)*np.polyval(c[::-1],t)
    def dw_(n,e,x): t=2*x-n; c=np.poly1d(Cv(n,e)[::-1]); return 2*(Yv(n+1,e)-Yv(n,e)+(1-2*t)*c(t)+t*(1-t)*c.deriv()(t))
    xe=float(X1_)
    for n in range(69):
        for t in np.linspace(0,1,13):
            x=(n+t)/2
            if x>xe: 
                if n==68 and t>0: x=min(x,xe)
                else: continue
            X_=arb(x); k,m,p,qq=[float(z[0]) for z in prof(X_,1)]; f=[float(z[0]) for z in fs(X_,1)]; Wm=np.array([[w_(n,eI(i,j),x) for j in range(5)] for i in range(5)]); dW=np.array([[dw_(n,eI(i,j),x) for j in range(5)] for i in range(5)])
            r=float(rhos(X_,1)[0])**.5; d1=float(dphi(x)); d2=float(((1+x*x)**(-1/3)-2/3*x*x*(1+x*x)**(-4/3))/3)
            A=np.zeros((5,5)); A[0,0]=A[1,1]=-d1/2; A[0,1]=1; A[2,0],A[3,0],A[4,0]=[r*z for z in f]
            Q=np.zeros((5,5)); Q[0,0]=-(.25-3*m*m-k*p+.03125); Q[0,1]=Q[1,0]=(5*k*m+qq/4)/2
            s=np.array([Wm[1,0]+(d1**2-d2+k*k)/2,Wm[1,1]-d1,Wm[1,2],Wm[1,3],Wm[1,4]]); N=dW+A.T@Wm+Wm@A+Q-1.125*np.outer(s,s); N=(N+N.T)/2; eig0=np.linalg.eigvalsh(N)[0]
            for e in range(5):
                v=N[e,e]; 
                if v<best[e]: best[e]=v; where[e]=x
                N=N-np.outer(N[:,e],N[e])/N[e,e]
            if eig0<globals().get('mev',9e9): mev=eig0;mx=x
    print('min pivots',best,'at',where,'min eigenvalue',mev,'at',mx)
else:
    E=rd('EIS/Defs.lean'); go=rd('GraphOpDefs.lean'); CC={}
    for m in re.finditer(r'def (c\d\d\d) \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n  (.*)\n',go): CC[m[1]]=compile(re.sub(r'(?<![\w.])(\d+) ?/ ?(\d+)',r'(arb(\1)/\2)',m[2]).replace('^','**'),m[1],'eval')
    def F(k,m,p,q_,U0,U1,a2,a3,a4,quar=True):
        al=1-k*U0; Ji=1/(al*al+U1*U1).sqrt(); c=lambda n:eval(CC[n],dict(arb=arb,Ji=Ji,al=al,k=k,m=m,p=p,q=q_,u0=U0,u1=U1))
        r=c('c000')+c('c100')*a2+c('c010')*a3+c('c001')*a4+c('c110')*a2*a3+c('c200')*a2*a2+c('c300')*a2*a2*a2
        return r+(p+U0-U1*q_/al)/4 if quar else r
    h=arb(10)**-25; 
    def dn(f,a,i): b=list(a); b[i]=b[i]+h; c=list(a); c[i]=c[i]-h; return (f(*b)-f(*c))/(2*h)
    
    def Dt(f,k,m,p,q_,U0,U1,a2,a3,a4,a5):
        A=(k,m,p,q_,U0,U1,a2,a3,a4); V=(m,p/4,-k*q_,1+k*p,U1,a2,a3,a4,a5); up=[x+h*v for x,v in zip(A,V)]; dnn=[x-h*v for x,v in zip(A,V)]; return (f(*up)-f(*dnn))/(2*h)   # directional derivative = Dtot
    K2=arb(10)**-20
    def HD(k,m,p,q_,tt,U0,U1,a):
        A0=dn(F,(k,m,p,q_,U0,U1,a[2],a[3],a[4]),4)-(arb(1)/4-3*m*m-k*p)
        G=lambda t:Dt(F,k,m,p,q_,t,U1,a[2],a[3],a[4],a[5]); B0=(G(U0+K2)-G(U0-K2))/(2*K2)-(-(arb(5)/2)*m*p+k*k*q_)
        ct,st=tt.cos(),tt.sin()
        EA=lambda e:(a[1]+e*a[2])*(q_+e*(1+k*p))*(k+e*m)/((1-(k+e*m)*(U0+e*U1))*(1-(k+e*m)*(a[0]+e*a[1]))); EB=lambda e:(a[1]+e*a[2])*(k+e*m)*(ct-e*k*st)/((1-(k+e*m)*(U0+e*U1))*(1-(k+e*m)*(a[0]+e*a[1])))
        x,y=(EA(h)-EA(-h))/(2*h),(EB(h)-EB(-h))/(2*h); return A0,B0,(x*x+y*y).sqrt()
    Y,Wy=gl(16.25,57.,40,(*BR,26.)); O=[]
    for x in Y:
        X_=arb(x); k,m,p,qq=[z[0] for z in prof(X_,1)]; P=[arb(float(psi3(x,d)[0])) for d in range(6)]; H=[arb(float(h2(x,d)[0])) for d in range(6)]; th_=thser(X_,1)[0]; mx=[0.]*3; o0=arb(1)/50 if x<26 else arb(1)/2
        for al in(-2.5e-4,0.,2.5e-4):
            a=[P[j]*arb(al)+H[j]*arb(al)**2 for j in range(6)]
            for s0 in(-1,0,1):
                for s1 in(-1,0,1):
                    U0,U1=a[0]+o0*s0,a[1]+arb(s1)/50; v=HD(k,m,p,qq,th_,U0,U1,a); mx=[max(u,abs(float(z))) for u,z in zip(mx,v)]
        O.append(mx)
    O=np.array(O); ww=wW(Y)*Wy; gx=np.linspace(16.25,57,200001); iW=1/wW(gx); Ph=np.concatenate([[0],np.cumsum((iW[1:]+iW[:-1])/2*np.diff(gx))]); ph=np.interp(Y,gx,Ph)
    lit=rd('EIS/Const.lean')
    for i,n in enumerate(('A0','B0','EA1')):
        for c,v in(('h'+n,(ww*O[:,i]**2).sum()**.5),('H'+n,(ww*ph*O[:,i]**2).sum()**.5)):
            l=float(re.search(r'  %s := (\S+)'%c,lit)[1]); print(c,v,l,'ratio-1 %+.2e'%(v/l-1),'***' if v>l else '')

    c=(ww*ph*O[:,2]**2); c1=ww*O[:,2]**2
    for a,b in ((16.25,17),(17,18),(18,20),(20,23),(23,26),(26,28),(28,30),(30,35),(35,40),(40,50),(50,57)):
        m=(Y>=a)&(Y<b); j=np.argmax(m); print(a,b,'H^2 part %.4e h^2 part %.4e EA1(first) %.3e x=%.4f'%(c[m].sum(),c1[m].sum(),O[j,2],Y[j]))
    print('total',c.sum(),c1.sum())
