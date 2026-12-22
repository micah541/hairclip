"""(a) HJWCertN and constant-padding experiment on chk5's evaluator; (b) NumNl0 Lam integrals (own derivation of Lam from GraphOp F); (c) FluxShellNum c-tables, ShellProfNum."""
import sys
if sys.argv[1]=='a':
    exec(open('chk5.py').read().split("if __name__=='__main__':")[0])
    rng=np.random.default_rng(2); th,de=1/20,1/5
    base=totS
    def Hneg(a,x):
        base(a,x); g=G; N=g['N']; H=g['R0p']()+eps*g['R2p']()+mu*(g['I0']()+epI*g['I2']()); V=mu*(CE.MU1*x[3]**2+.5*x[4]**2+epI*(.5*x[5]**2+CE.MU2*x[4]**2)); return H,g['neg0']()+eps*g['neg2']()+V,V
    def run(name,f,aup,L,U):
        global totS
        totS=f; r=worst(aup,L*(1-1e-15),L,0,rng,60000,25); print(name,'max/hi %.10g lit %.10g'%(r[0],U),'OK' if r[0]<=U else 'FAIL',flush=True)
    hp=lambda a,x:(lambda H,N,V:H-(1-de)*(N-th*V))(*Hneg(a,x))
    run('HJW marchBox',hp,1.6000000000000001e-4,2.8180157518940013e-15,1.387143031e-2); run('HJW anchorBox (lit max(r1,0)=0)',hp,3.6845925283608938e-5,2.8356286606946663e-15,0.)
    q2=256.**2
    for nm,aup,L in (('march',1.6000000000000001e-4,2.8180157518940013e-15),('anchor',3.6845925283608938e-5,2.8356286606946663e-15)):
        def f(a,x):  # force eps D4^2+mu epI V4^2 = q2 L
            y=x.copy(); s=np.sqrt(q2*L/(eps*x[2]**2+mu*epI*x[5]**2)); y[2]*=s;y[5]*=s; return Hneg(a,y)[0]
        run('HJW radial '+nm,f,aup,L,(1-de)*(1-th)/2*q2)
    totS=base; F0=(1-1e-12)*mu*(1.64e-20+epI*8e-20); T=open(B+'Cells/Table.lean').read(); part=T[T.index('def alpha1 : ℚ := 1.5e-4'):T.index('def alpha1 : ℚ := 1.25e-4')]; q={m[1]:float(m[2]) for m in re.finditer(r'def (\w+) : ℚ := (-?[0-9.e+-]+)',part)}
    s0=(dict(CE.__dict__),dict(C.__dict__)); low={'MU1','MU2','thOmega','AG_MIN'}
    for pad in (1e-6,1e-5,1e-4,1e-3):
        for o,s in ((CE,s0[0]),(C,s0[1])):
            for k,v in s.items(): setattr(o,k,v*(1-pad) if k in low else (v if k=='thFM' else v*(1+pad)))
        o=[]
        for i in (0,1,5,9): r=worst(q['c%d_aup'%i],q['c%d_lo'%i],q['c%d_hi'%i],F0,rng,30000,20); o.append((q['c%d_U'%i]-r[0]))
        r=worst(q['an_astar'],q['an_lo'],q['an_hi'],0,rng,30000,20); print('PAD all constants by %g: U - max on cells 0,1,5,9, anchor:'%pad,['%.2e'%z for z in o],'%.2e'%(q['an_Us']-r[0]),flush=True)
elif sys.argv[1]=='b':
    exec(open('chk4.py').read().rsplit("if __name__==",1)[0])
    from flint import arb_mat
    sc=arb('-2.5389116054863997e-25'); f3n=lambda x,n:f3(x,n)*sc
    m00,m01,m11,r0,r1=ipr(f1),ipr(f1,f2),ipr(f2),ipr(g0,f1),ipr(g0,f2); f3o=lambda x:cf(f3n(x,1),0); g33=ipr(g0,f3o)
    H=arb_mat([[m00,m01,r0],[m01,m11,r1],[ipr(f1,f3o),ipr(f2,f3o),g33]]).inv()
    h=arb(2)**-70
    def Lam(i,a,x,N=6):
        n=5; ctx.cap=20
        pr=prof(x,n); ps=u0(a,x,n+4); d=[ps]
        for _ in range(4): d.append(D(d[-1]))
        t=lambda s:S_([cf(s,j) for j in range(n)],n); d=[t(z) for z in d]; k,m,p,q,th=pr; z0=[t(arb_series([0],n))]*5
        f=[chi(x,n)*p,-chi(x,n)*th.sin(),f3n(x,n)]; Ps=rho(x,n)*sum((H[i,j]*f[j] for j in range(3)),S_([0],n)); tot=arb(0)
        for l in range(5):
            def dF(U):
                up=[U[j]+(h if j==l else 0) for j in range(5)]; um=[U[j]-(h if j==l else 0) for j in range(5)]
                return (Fgr(k,m,p,q,*up)-Fgr(k,m,p,q,*um))/(2*h)
            tot+=(-1)**l*dj((dF(d)-dF(z0))*Ps,l)
        return tot
    core=[b for b in HB if float(b)<float(XC0)+1e-9]; st=[XC0,XC0+1,XC0+2,XC1]
    for al in ('5e-4','-5e-4','1e-5'):
        a=arb(al); V=[lambda x,i=i:Lam(i,a,x) for i in range(3)]
        for i in range(3): rec('mI%d al=%s'%(i,al),quad(lambda x:V[i](x)**2/rho(x,1)[0],core,6).sqrt()/abs(a),M['mI%d'%i]); rec('sl%d al=%s'%(i,al),quad(lambda x:abs(V[i](x)),st,8)/abs(a),M['sl%d'%i])
        rec('offab al=%s'%al,abs(quad(lambda x:V[0](x)*V[1](x)/rho(x,1)[0],core,6))/a**2,M['offab'])
else:
    exec(open('chk4.py').read().rsplit("if __name__==",1)[0])
    names=['c','d010','d100','d200','d110','d300']; C9={n:coef9(n) for n in names}; T_=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Flux3/ShellNum.lean').read(); tl={m[1]:Fraction(m[2]) for m in re.finditer(r'def (\w+) : ℝ := (-?[0-9][0-9.e+-]*)\s',T_)}
    import itertools
    AL=arb(Q(1,4000))
    for n in names:
        for suf,g in (('',atB),('_a',atBa),('_b',atBb)):
            best=arb(0)
            for x in [57,57.5,58,58.5,59,59.5,60]:
                for s,t,r in itertools.product((-1,1),(-1,0,1),(-1,0,1)):
                    v,aa,th=vec(arb(x),s*AL,arb(t)/2,arb(r)/50); z=abs(g(C9[n],v,aa)); best=z if z>best else best
            rec('FSL t_'+n+suf,best,tl['t_'+n+suf])
    rec('FSL omW2',quad(lambda x:W0(x),[57,58,59,60]),tl['omW2']); 
    for j in range(1,5): go('FSL z%d'%j,lambda x:abs(dj(zeta(x,6),j)),57,60,tl['z%d'%j])
    c=-STIP; pe=arb(Q(5123,5000)); cu=arb(Q(816,625)); dl=[8.31165e-10,2.84762e-9,1.0725e-8,4.26808e-8,1.7588e-7]; PI=[2.82572e-15,4.40497e-19,5.3376e-22]
    dl=['8.31165e-10','2.84762e-9','1.0725e-8','4.26808e-8','1.7588e-7']; PI=['2.82572e-15','4.40497e-19','5.3376e-22']
    for s in (1,-1):
        a=s*AL
        def dd(y,n=5):
            S1=psi3(y+c,n+1);S2=h2(y+c,n+1); return a*(D(S1)-cu*rpow(S_([y,1],n),pe,n))+a*a*D(S2)
        def th(y,k):
            z=dd(y); d=[dj(z,i) for i in range(5)]; co={0:[1],1:[0,1],2:[0,1,1],3:[0,1,3,1],4:[0,1,7,6,1]}[k]; return sum(u*y**i*d[i] for i,u in enumerate(co))
        sg=[57-c,58-c,59-c,60-c]
        for k in range(5): rec('SPN dD%d s%d'%(k,s),quad(lambda y:th(y,k)**2/y,sg,10),Fraction(dl[k]))
        Pj=lambda x,j:a*dj(psi3(x,j+2),j+1)+a*a*dj(h2(x,j+2),j+1)
        for i in range(3): rec('SPN P%d s%d'%(i+2,s),quad(lambda x:Pj(x,i+2)**2/(x-c),[57,58,59,60],10),Fraction(PI[i]))
        rec('SPN P2sq s%d'%s,quad(lambda x:Pj(x,2)**4/(x-c),[57,58,59,60],10),Fraction('1.49258e-28'))
if sys.argv[1]!='a': print('TOTAL',len(res),'FAIL',[n for n,v in res.items() if v[2]<0]); json.dump(res,open('../out_chk6_%s.json'%sys.argv[1],'w'),indent=1)
