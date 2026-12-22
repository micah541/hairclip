"""NumEIW, NumEIT integrals, NumE0T, NumModFF, GS2*, Arm*, TipS, DProf: sampled sups / float quadrature against Lean literals. T_c polynomials are parsed from the Lean text (E0TDefs.lean)."""
exec(open('chk2.py').read().split("if __name__=='__main__':")[0])
import random
random.seed(5)
Q=fmpq; q4=lambda s: arb(Q(*fr(s)))
IR0,IR1,OR0,OR1=q4('10.25'),q4('16.25'),arb(57),arb(60)
TX=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/E02S/E0TDefs.lean').read()
def leanfun(name):
    m=re.search(r'def '+name+r' \(([^:]*) : ℝ\) : ℝ :=\s*(.*?)\n\n',TX,re.S); a=m[1].split(); b=m[2].replace('\n',' ')
    b=re.sub(r'\((-?\d+(?: / \d+)?) : ℝ\)',lambda z:'Rr("%s")'%z[1].replace(' ',''),b).replace('Real.sqrt','sq').replace('^','**')
    return eval('lambda '+','.join(a)+': '+b,{'Rr':lambda s:arb(Q(*fr(s))),'sq':sq})
TC=[leanfun('TcC%d'%i) for i in range(3)]; CDR=leanfun('cdrF'); CO={n:leanfun(n) for n in ('comA','comB','comCoef0','comCoef1','comCoef2','comCoef3')}
def go(name,f,a,b,lit,sense='up',n=81,brk=()):
    s=(lambda x:f(x)) if sense=='up' else (lambda x:-f(x)); v=supx(s,a,b,n,brk); rec(name,v if sense=='up' else -v,lit,sense)
def pv(x): return [z[0] for z in prof(x,1)]
sqwr=lambda x: (phi(x,1)[0]-psi0(x)).exp().sqrt()
zj=lambda x,j: dj(zeta(x,6),j)
_ph={}
def PhiHs(x): # int_{16.25}^x 1/W
    x=arb(x); b=[IR1]+[arb(z) for z in range(17,60) if z<x]+[x]; 
    if x<IR1: return -quad(lambda t:1/W0(t),[x,IR1],24)
    return quad(lambda t:1/W0(t),b,16)
def EIW():
    def mu(x,lv):
        k,m,p,q,th=pv(x); d=dpsi(x,5); P1,P2,P3,P4=[dj(d,i) for i in range(4)]
        a2,a2p,a2pp=-k**2,-2*k*m,-(2*m**2+k*p/2)
        if lv==1: a1,a1p,a0=-(7*k*m+q/4),-(7*m**2+2*k*p+arb(1)/4),-8*m**2-arb(5)/2*k*p
        else: a1,a1p,a0=-11*k*m-q/4,-11*m**2-3*k*p-arb(1)/4,-24*m**2-7*k*p-arb(1)/2
        h=P1**2-P2;hp=2*P1*P2-P3;hpp=2*P2**2+2*P1*P3-P4;A_=2*h-a2;Ap=2*hp-a2p;App=2*hpp-a2pp
        rr=lambda f,f1,f2:f2-2*P1*f1+h*f
        V=a0-(a1p-P1*a1)/2+rr(a2,a2p,a2pp)/2-rr(h,hp,hpp)/2
        return -A_**2/2-rr(A_,Ap,App)/2-V
    bk=[30.25,34.25,38.25,57,16.25]
    go('MU1',lambda x:mu(x,1),IR0,OR1,L['MU1'],'down',201,bk); go('MU2',lambda x:mu(x,2),IR0,OR1,L['MU2'],'down',201,bk)
    def e1(x): k,m,p,q,th=pv(x); return abs(-arb(37)/2*m*p+7*k**2*q)
    def e0(x): k,m,p,q,th=pv(x); return abs(-arb(13)/8*p**2+arb(23)/2*k*m*q+arb(5)/2*k**2+arb(5)/2*k**3*p)
    go('E1',e1,IR0,OR1,L['E1']);go('E0',e0,IR0,OR1,L['E0'])
    dp=lambda x:dpsi(x,1)[0]
    go('PSI1',dp,IR0,OR1,L['PSI1'],n=161,brk=bk); go('PSI2',lambda x:abs(dpsi(x,2)[0]**2-dpsi(x,2)[1]),IR0,OR1,L['PSI2'],n=161,brk=bk)
    kap=lambda x:abs(zj(x,1))+dp(x)*zj(x,0)
    go('KAP_IR',kap,IR0,IR1,L['KAP_IR']);go('KAP_Z1',kap,IR1,OR0,L['KAP_Z1'],n=161,brk=bk);go('KAP',kap,IR0,OR1,L['KAP'],n=161,brk=bk)
    go('RWR',sqwr,IR0,IR1,L['RWR']); rec('KWIR',1/W0(IR1),L['KWIR'])
    def AB(x):
        k,m,p,q,th=pv(x); w=W(x,6);z=zeta(x,6); z1,z2,z3,z4=[S_([cf(s,i) for i in range(5)],5) if s.prec>5 else s for s in (D(z),D(D(z)),D(D(D(z))),D(D(D(D(z)))))]
        def d(s,j): return dj(s,j)
        ctx.cap=20
        K=prof(x,3)[0]; cc=7*k*m+q/4; w0=w[0]
        Az=-2*d(w*z*z1,3)+3*d(w*z*z2,2)-2*d(w*z*z3,1)+w0*z[0]*cf(z4,0)-d(w*K**2*z*z1,1)+w0*z[0]*(k**2*cf(z2,0)+cc*cf(z1,0)); Bz=6*d(w*z*z1,1)-6*w0*z[0]*cf(z2,0); r=rho(x,1)[0]
        return Az/r,Bz/r
    go('AF',lambda x:AB(x)[0],IR0,IR1,L['AF']);go('BF',lambda x:AB(x)[1],IR0,IR1,L['BF'])
    def cc_(x,j):
        k,m,p,q,th=pv(x); return abs([zj(x,4)+k**2*zj(x,2)+(7*k*m+q/4)*zj(x,1),4*zj(x,3)+2*k**2*zj(x,1),6*zj(x,2),4*zj(x,1)][j])*sqwr(x)
    for i,j in enumerate((3,2,1,0)): go('CF%d'%i,lambda x:cc_(x,j),IR0,IR1,L['CF%d'%i])
    for n,c in ((4,(4,6,4,1)),(3,(3,3,1))):
        for i,b in enumerate(c,1): go('k%d_%d'%(n,i),lambda x:b*abs(zj(x,i))*sqwr(x),IR0,IR1,L['k%d_%d'%(n,i)])
    go('Z2i',lambda x:abs(zj(x,2)),IR0,IR1,L['Z2i'])
    def T(x,c): k,m,p,q,th=pv(x); d=dp(x); return ((d*q/2+c*(1+k*p)/2-1)**2+(d/2+c*abs(k)/2)**2).sqrt()
    go('T0',lambda x:T(x,1),IR0,OR1,L['T0'],n=161,brk=bk);go('T2',lambda x:T(x,5),IR0,OR1,L['T2'],n=161,brk=bk)
    go('TC0',lambda x:(pv(x)[3]**2+1).sqrt()*zj(x,0)*abs(zj(x,1))*sqwr(x)**2,IR0,IR1,L['TC0']);go('TC2',lambda x:(pv(x)[3]**2+1).sqrt()*abs(zj(x,1))*sqwr(x),IR0,IR1,L['TC2'])
    def Q2(x): k,m,p,q,th=pv(x); return ((m*p-k**2*q)**2+(-m*th.sin()-k**2*th.cos())**2).sqrt()
    go('Q2B',Q2,IR0,OR1,L['Q2B'])
    ph=PhiHs(q4('34.25')); rec('PHI34',ph,L['PHI34']);rec('PHI34_c4',ph,L['PHI34_c4']); rec('KW',1/W0(q4('34.25')),L['KW'])
    rec('PSI1W',arb(res['PSI1'][0]),L['PSI1W']); go('C1W',lambda x:(dpsi(x,2)[0]**2-dpsi(x,2)[1])/2,IR0,OR1,L['C1W'],n=161,brk=bk)
    go('c1',lambda x:(dphi(x,2)[0]**2-dphi(x,2)[1])/2,0,q4('34.25'),L['c1']);go('PHX',lambda x:dphi(x,1)[0],0,q4('34.25'),L['PHX'])
    for n,x in (('K12',12),('KREG01',1),('KREG12',2),('KREG24',4),('KREG48',8),('KREG812',12)): rec(n,phi(x,1)[0].exp(),L[n])
BI=[10.25]+[b for b in BRK if 10.25<b<16.25]+[16.25]+[b for b in BRK if 16.25<b<60]+[60.]
BI=ref(sorted(set(BI)),3)
def wn(f): return quad(lambda x:W0(x)*f(x)**2,BI,16).sqrt()
def PhiFs(x,a,n): # series order n of Phi_F
    s=u0(a,x,n+4); 
    d=[s]
    for _ in range(4): d.append(D(d[-1]))
    t=lambda s:S_([cf(s,i) for i in range(n)],n); k,m,p,q,th=[t(z) for z in prof(x,n+4)]
    return Fgr(k,m,p,q,*[t(z) for z in d])-LAMT*(a*t(psi3(x,n+4))+2*a*a*t(h2(x,n+4)))
def EIT():
    z=lambda x:zeta(x,1)[0]
    c0x=lambda x:(lambda k,m,p,q,th:-arb(5)/2*m*p+k**2*q)(*pv(x))
    rec('C0P',wn(lambda x:z(x)*c0x(x)),L['C0P']); rec('NP3',wn(lambda x:z(x)*psi3(x,2)[1]),L['NP3']);rec('NH2',wn(lambda x:z(x)*h2(x,2)[1]),L['NH2'])
    rec('NP12',(wn(lambda x:z(x)*pv(x)[1+0]*0+z(x)*(-pv(x)[0]*pv(x)[3]))**2+wn(lambda x:z(x)*pv(x)[4].cos()*pv(x)[0])**2).sqrt(),L['NP12'])
    x34=q4('34.25'); 
    hb=quad(lambda x:W0(x)*c0x(x)**2*(PhiHs(x)-PhiHs(x34)),[x34,36,38.25,42,48,57],10).sqrt(); rec('C0Hb',hb,L['C0Hb'])
    for al in ('1e-3','-1e-3','1e-5'):
        a=arb(al)
        def ab(x,w):
            s=u0(a,x,4); s1=D(s); k,m,p,q,th=prof(x,3); t=lambda z:S_([cf(z,i) for i in range(3)],3); s=t(s)
            f=(-s+s1*q/(1-k*s)) if w==0 else (s1*th.cos()/(1-k*s)); return z(x)*f[1]
        rec('NAB al=%s'%al,(wn(lambda x:ab(x,0))**2+wn(lambda x:ab(x,1))**2).sqrt()/abs(a),L['NAB'])
    for al in ('2.5e-4','-2.5e-4','1e-4','1e-6'):
        a=arb(al); aa=abs(a); po=lambda c:sum(arb(Q(L[n].numerator,L[n].denominator))*aa**(i+1) for i,n in enumerate(c))
        f=ipr(lambda x:chi(x,1)[0]*PhiFs(x,a,1)[0]).sqrt(); r=po(('FN0','FN1','C3')); rec('FN ratio al=%s'%al,f/r,Fraction(1))
        f=wn(lambda x:PhiFs(x,a,1)[0]); r=po(('FNW0','FNW1','FNW2')); rec('FNW ratio al=%s'%al,f/r,Fraction(1))
        f=wn(lambda x:z(x)*cf(PhiFs(x,a,2),1)); r=po(('FNWd0','FNWd1','FNWd2')); rec('FNWd ratio al=%s'%al,f/r,Fraction(1))
def E0T():
    def Cs(X_,x,U):  # C_j at jets U
        k,m,p,q,th=pv(x); dp=dphi(x,2); return [T(dp[0],dp[1],k,m,p,*X_,*U) for T in TC]
    def grad(X_,x,U):
        k,m,p,q,th=pv(x); dp=dphi(x,2); g=[]
        for i in range(3):
            UU=[S_([U[j],1 if i==j else 0],2) for j in range(3)]; g.append([cf(T(dp[0],dp[1],k,m,p,*X_,*UU),1) for T in TC])
        return g
    def ac(X_,x,a):
        j=u0(a,x,3); U=[dj(j,i) for i in range(3)]; A_=grad(X_,x,U);B=grad(X_,x,[arb(0)]*3); return [[A_[i][k]-B[i][k] for k in range(3)] for i in range(3)]
    core=(arb(1),arb(0),arb(0)); cx=lambda x:(lambda s:(s[0],s[1],2*s[2]))(chi(x,3)**2)
    def rows(x,a,X_):
        c=ac(X_,x,a); g00,g01,g11=c[0][0],c[0][1]+c[1][0],c[1][1]
        return abs((g00+g11)/2)+(((g00-g11)/2)**2+g01**2/4).sqrt(),abs(c[0][2]+c[2][0]),abs(c[1][2]+c[2][1]),abs(c[2][2]),abs(g00),abs(g01),abs(g11)
    for i,n in enumerate(('ALIN_sq','ALIN_AB','ALIN_W1B','ALIN_BB')):
        for s in (1,-1):
            a=arb(s)/1000; go(n+' s%d'%s,lambda x:rows(x,a,core)[i]/abs(a),0,XC0,C2[n],n=121)
    cd=lambda x,a,X_:(lambda k,m,p,q,th,j:abs(CDR(dphi(x,1)[0],k,m,p,q,X_[0],X_[1],j[0],j[1])))(*pv(x),u0(a,x,2))
    for s in (1,-1):
        a=arb(s)/4000; go('C_DR_CORE s%d'%s,lambda x:cd(x,a,core)/abs(a),0,XC0,C2['C_DR_CORE'],n=121)
        go('M_STRIP_00 s%d'%s,lambda x:(rows(x,a,cx(x))[4]+cd(x,a,cx(x)))/abs(a),XC0,XC1,C2['M_STRIP_00'],n=41)
        for n,i in (('01',5),('02',1),('11',6),('12',2),('22',3)): go('M_STRIP_%s s%d'%(n,s),lambda x:rows(x,a,cx(x))[i]/abs(a),XC0,XC1,C2['M_STRIP_'+n],n=41)
        def dr(x):
            k,m,p,q,th=pv(x); j=u0(a,x,2); ag=1-abs(k)*(abs(j[0])+arb(1)/50); q,k=abs(q),abs(k); u1=abs(j[1])
            return -ag,q*k/(4*ag**2),q*u1*k**2/(4*ag**3),q/ag,q*u1*k/ag**2,u1*k/ag**2
        for i,n in enumerate(('AG_MIN','CD1','CD0','CA1','CA0','CB0')):
            if i==0: go(n+' s%d'%s,lambda x:-dr(x)[0],0,XC1,C2[n],'down',161)
            else: go(n+' s%d'%s,lambda x:dr(x)[i],0,XC1,C2[n],n=161)
    # cubic remainder: random sampling, ratio to 1/2 sum C
    lo=[0,1,2,4,8,12,16.25]; hi=[1,2,4,8,12,16.25,float(XC0)]
    def R3(x,a,h,X_):
        j=u0(a,x,3); U=[dj(j,i) for i in range(3)]; V=lambda UU:sum(c*z for c,z in zip(Cs(X_,x,UU),h)); g=grad(X_,x,U)
        return V([u+z for u,z in zip(U,h)])-V(U)-sum(h[i]*g[i][k]*h[k] for i in range(3) for k in range(3))
    for r in range(7):
        ks=[k for k in C2 if k.startswith('CF%d_'%r)]; best=0
        for t in range(700):
            x=arb(random.choice([lo[r],hi[r],random.uniform(lo[r],hi[r])])); a=arb(random.choice([-1,1,0,random.uniform(-1,1)]))/1000
            h=[arb(random.choice([-1,1,random.uniform(-1,1),0]))/100,arb(random.choice([-1,1,random.uniform(-1,1),0]))/100,arb(random.choice([1,-1])*10**random.uniform(-4,2))]
            s=sum(arb(Q(C2[k].numerator,C2[k].denominator))*abs(h[0])**int(k[4])*abs(h[1])**int(k[5])*abs(h[2])**int(k[6]) for k in ks)/2
            if s==0: continue
            best=max(best,float(abs(R3(x,a,h,core))/s))
        rec('CF region %d worst ratio (700 random)'%r,arb(best),Fraction(1))
    best=0; ks=[k for k in C2 if k.startswith('C3S_')]
    for t in range(500):
        x=XC0+random.random()*3; a=arb(random.choice([-1,1]))/4000; h=[arb(random.choice([-1,1,random.uniform(-1,1),0]))/50 for _ in range(3)]
        s=sum(arb(Q(C2[k].numerator,C2[k].denominator))*abs(h[0])**int(k[4])*abs(h[1])**int(k[5])*abs(h[2])**int(k[6]) for k in ks)
        if s!=0: best=max(best,float(abs(R3(x.mid(),a,h,cx(x.mid())))/s))
    rec('C3S worst ratio',arb(best),Fraction(1))
    st=[XC0,XC0+1,XC0+2,XC1]
    rec('IR',quad(lambda x:rho(x,1)[0],st),C2['IR']); rec('IRW',quad(lambda x:rho(x,1)[0]**2/W0(x),st).sqrt(),C2['IRW']); go('RW',lambda x:1/sqwr(x)**2,XC0,XC1,C2['RW'],n=31);go('SRW',lambda x:1/sqwr(x),XC0,XC1,C2['SRW'],n=31)
    def com(n,x):
        c=chi(x,6); P_=dphi(x,5); k,m,p,q,th=pv(x); return CO[n](*[dj(c,i) for i in range(5)],*[dj(P_,i) for i in range(4)],k,m,p,q)
    pos=lambda v:v if v>0 else arb(0)
    rt=lambda x:1/sqwr(x)
    go('SB',lambda x:pos(com('comB',x))*rt(x)**2,XC0,XC1,C2['SB'],n=61)
    sf=ref(st,8); rec('IA',quad(lambda x:pos(com('comA',x))*rho(x,1)[0],sf,10),C2['IA']); rec('SA',2*quad(lambda x:pos(com('comA',x))*rho(x,1)[0]*PhiHs(x),sf,6),C2['SA'])
    for i,j in ((0,3),(1,2),(2,1),(3,0)): go('DS%d'%i,lambda x:abs(com('comCoef%d'%j,x))*rt(x),XC0,XC1,C2['DS%d'%i],n=61)
def FF():
    sc=arb('-2.5389116054863997e-25'); F0=[dj(Wser(0,4)*phi(0,4).exp(),j)*sc for j in range(4)]
    AGL=arb('0.983055791092600994574013384408317506313323974609375')
    ag=lambda x:(lambda k:abs(k)*(abs(psi3(x,1)[0])/1000+abs(h2(x,1)[0])/10**6+arb(1)/100))(pv(x)[0])
    go('agC',ag,0,XC0,Fraction(1)-Fraction('0.983055791092600994574013384408317506313323974609375'),n=161)
    go('agS',lambda x:ag(x)+abs(pv(x)[0])/100,XC0,XC1,Fraction(1)-Fraction('0.983055791092600994574013384408317506313323974609375'),n=31)
    fJ=[f1,f2,lambda x:cf(f3(x,1),0)*sc]
    ds=lambda x:(lambda a,b:(abs(a[0])+abs(b[0])/1000,abs(a[1])+abs(b[1])/1000))(psi3(x,2),h2(x,2))
    # |f| has kinks: fine subdivision
    fb=ref(HB,3); st=[XC0,XC0+1,XC0+2,XC1]; h0=[b for b in HB if float(b)<float(XC0)+1e-9]
    ii=lambda g,b:quad(lambda x:rho(x,1)[0]*g(x),b,12)
    fn=['comCoef%d'%i for i in range(4)]
    for j in range(3):
        f=fJ[j]
        rec('e1_%d'%j,ii(lambda x:abs(f(x))*(lambda d:d[0]+abs(pv(x)[3])*d[1]/AGL)(ds(x)),fb),M['e1_%d'%j])
        rec('e2_%d'%j,ii(lambda x:abs(f(x))*abs(pv(x)[4].cos())*ds(x)[1]/AGL,fb),M['e2_%d'%j])
        rec('Pq1_%d'%j,ii(lambda x:(pv(x)[3]*f(x)/AGL)**2,h0).sqrt(),M['Pq1_%d'%j]); rec('Pc1_%d'%j,ii(lambda x:(pv(x)[4].cos()*f(x)/AGL)**2,h0).sqrt(),M['Pc1_%d'%j])
        rec('ISq_%d'%j,ii(lambda x:abs(pv(x)[3]*f(x))/AGL,st),M['ISq_%d'%j]);rec('ISc_%d'%j,ii(lambda x:abs(pv(x)[4].cos()*f(x))/AGL,st),M['ISc_%d'%j])
        def com(i,x):
            c=chi(x,6); k,m,p,q,th=pv(x); return CO[fn[i]](*[dj(c,l) for l in range(5)],*([arb(0)]*4),k,m,p,q)
        for i in range(4): rec('kap%d_%d'%(j,i),ii(lambda x:abs(f(x)*com(i,x)),ref(st,4)),M['kap%d_%d'%(j,i)])
def PROF():
    g=lambda x:abs(pv(x)[0])*(arb('1e-4')+arb('2.5e-4')*abs(psi3(x,1)[0])+arb('6.25e-8')*abs(h2(x,1)[0]))
    go('GS2Cells',g,0,8,Fraction('5.40e-4'),n=129)
    k_=lambda x:abs(pv(x)[0]); f=lambda F,j:(lambda x:abs(dj(F(x,j+1),j)))
    x16=q4('16.25')
    for n,fn,a,b,l in (('GS2 k 8-16',k_,8,x16,'5e-3'),('GS2 psi3 8-16',f(psi3,0),8,x16,'140'),('GS2 h2 8-16',f(h2,0),8,x16,'430'),('GS2 k 16-60',k_,x16,60,'1e-4'),('GS2 psi3 16-60',f(psi3,0),x16,60,'2400'),('GS2 h2 16-60',f(h2,0),x16,60,'32100'),("GS2 psi3'",f(psi3,1),0,60,'83.4'),("GS2 h2'",f(h2,1),0,60,'1700')): go(n,fn,a,b,Fraction(l),n=161)
    # curve: T=e^{i theta}, S1(x)= q T-component..; p=<S1,nu>?, q=<S1,T> with S1=q T + p nu
    x0=8-STIP; th0=pv(0)[4]; rec('TipS turning',abs(pv(x0)[4]-th0),Fraction('3.4321'),'down'); rec('TipS X0',x0,Fraction('10.2491')); rec('TipS k0',pv(0)[0],Fraction('1.5398'),'down'); rec('TipS D',abs(pv(0)[2]),Fraction('2.5009'))
    thi=pv(64)[4]; print('theta_inf-theta(60)',float(thi-pv(60)[4]))
    ray=lambda x:(lambda k,m,p,q,th:(q*(th-thi).cos()-p*(th-thi).sin(),q*(th-thi).sin()+p*(th-thi).cos()))(*pv(x))
    rec('ArmEnd Y(60)',ray(60)[0],Fraction(57),'down'); rec('ArmEnd H(T60)',abs((pv(60)[4]-thi).sin()),Fraction('0.1'))
    go('ArmRamp Y [0,15]',lambda x:ray(x)[0],0,15,Fraction('13.25')); go('ArmRamp Y(T) [15,60]',lambda x:(pv(x)[4]-thi).cos(),15,60,Fraction('0.99'),'down'); go('ArmRamp H(T)',lambda x:abs((pv(x)[4]-thi).sin()),15,60,Fraction('0.1'))
    yS=arb('2.2490776515')
    for n,fn,l in (('ArmCore k',lambda x:abs(pv(x)[0]),'1e-6'),("ArmCore k'",lambda x:abs(pv(x)[1]),'1e-6'),('ArmCore H(T)',lambda x:abs((pv(x)[4]-thi).sin()),'1e-6'),('ArmCore Y-(x-yS)',lambda x:abs(ray(x)[0]-(x-yS)),'1e-3')): go(n,fn,28,60,Fraction(l))
    print('axis check: H at 60 (should ->0)',float(ray(60)[1]))
    SC_=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/SA/Consts.lean').read(); dl=lambda n:Fraction(re.search(r'def '+n+r' : ℝ := (\S+)',SC_)[1])
    pe=arb(Q(5123,5000)); cu=arb(Q(816,625)); ws=arb(Q(1,524288))
    def dser(a,c,y,n=5): # y-series
        s=S_([cf(psi3(y+c,n+1),i) for i in range(n+1)],n+1); t=S_([cf(h2(y+c,n+1),i) for i in range(n+1)],n+1); Y=S_([y,1],n); return a*(D(s)-cu*rpow(Y,pe,n))+a*a*D(t)
    def Dk(s,y,k):
        d=[dj(s,i) for i in range(4)]; return [d[0],y*d[1],y*d[1]+y*y*d[2],y*d[1]+3*y*y*d[2]+y**3*d[3]][k]
    for nm,c in (('yS',yS),('tip',-STIP)):
        for s in (1,-1):
            a=arb(s)*q4('1.5e-4')
            for k in range(4):
                go('dRamp%d %s s%d'%(k,nm,s),lambda y:abs(Dk(dser(a,c,y),y,k)),14-ws,28+ws,dl('dR%d'%k)); go('dCore%d %s s%d'%(k,nm,s),lambda y:abs(Dk(dser(a,c,y),y,k)),28,60,dl('dC%d'%k))
                bb=ref(sorted([14-ws,28+ws]+[arb(b)-c for b in BRK if 14.01<float(arb(b)-c)<27.99],key=float),2)
                rec('dWram%d %s s%d'%(k,nm,s),quad(lambda y:W0(y+c)*dj(dser(a,c,y),k)**2,bb,16),dl('dW%d'%k)+dl('dWs%d'%k))
if __name__=='__main__':
    for z in sys.argv[1:]:
        globals()[z](); 
    f=[n for n,v in res.items() if v[2]<0]; print('TOTAL',len(res),'FAIL',f)
    json.dump(res,open(HERE+'/../out_chk4_%s.json'%'_'.join(sys.argv[1:]),'w'),indent=1)
