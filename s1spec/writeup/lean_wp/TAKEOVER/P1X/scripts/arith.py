"""[cert] the scalar fields of structure Arith (P1X/Step.lean) for one time piece: search (find) and test (arith_ok)."""
from core2 import arb,ub,np
from cert import ub
EPSQ=arb(2)**-10; D1=arb(1)+arb(2)**-30
FN=('mu','r0','r3','L','Lam','A0','A1','Q0','Q1')
def cc(T,V):
    p=arb.pi(); return [(V[0]+T[0])*T[4]+6*T[1]*T[3]+4*T[2]**2,6*V[0]*T[3]+6*(V[1]+T[1])*T[2]+2*p*(V[1]+T[1])*T[3],4*V[0]*(V[2]+T[2])+6*V[1]**2,6*V[0]*V[1]+p*V[1]**2,V[0]**2]
def arith_ok(N,h):
    """N: dict of doubles, T, s lists; h: exact arb length b-a.  Returns list of failed field names"""
    for v in [N[k] for k in FN]+list(N['T'])+list(N['s']):
        if not np.isfinite(v): return ['non-finite']
    a={k:arb(N[k]) for k in FN}; T=[arb(x) for x in N['T']]; s=[arb(x) for x in N['s']]; p=arb.pi(); e=EPSQ; bad=[]
    def t(n,c):
        if not c: bad.append(n)
    t('ab',h>=0); t('mu0',N['mu']>=0); t('r00',N['r0']>=0); t('L0',N['L']>0); t('Lam0',N['Lam']>0); t('A00',N['A0']>=0); t('Q00',N['Q1']>0); t('s0',all(x>=0 for x in N['s'])); t('T',all(x>=0 for x in N['T']))
    t('small',p*(T[0]*s[0])+s[0]**2/2<=e/2)
    t('growth',((a['mu']+((T[0]+s[1])*s[1]+2*T[1]*s[0])**2/(2*e))*h).exp()*(a['A0']+a['r0']*h)<a['A1'])
    t('box',all(2*a['Lam']**(2*j+1)*a['A1']**2<=s[j]**2 for j in range(5))); t('QLam',a['Q1']<=a['Lam']**5*a['A1']); t('Q01',N['Q0']<N['Q1'])
    t('QL',a['L']**5*a['A1']<a['Q1']); t('Qr',2*a['r3']<a['L']**2*a['Q1'])
    C=cc(T,[T[j]+s[j+1] for j in range(4)]); t('int',sum((c*a['L']**(j+1) for j,c in enumerate(C)),arb(0))<=a['L']**7/4); return bad
def find(A0,Q0,T,mu,h,r0,r3,s_hint=None):
    N=dict(mu=float(mu),r0=float(r0),r3=float(r3),A0=float(A0),Q0=float(Q0),T=[float(x) for x in T]); p=arb.pi(); Ta=[arb(x) for x in N['T']]; s=[arb(x) for x in s_hint] if s_hint else [arb(0)]*5; m=D1
    for it in range(40):
        c=(Ta[0]+s[1])*s[1]+2*Ta[1]*s[0]
        if not (p*Ta[0]*s[0]+s[0]**2/2<EPSQ/2): raise ArithmeticError('field small fails: error too large')
        A=arb(ub(((arb(N['mu'])+c*c/(2*EPSQ))*h).exp()*(arb(N['A0'])+arb(N['r0'])*h)*m)); C=cc(Ta,[Ta[j]+s[j+1] for j in range(4)]); L=arb(1)
        g=lambda L: sum((x*L**(j+1) for j,x in enumerate(C)),arb(0))<L**7/4
        while not g(L): L*=1.3
        lo=L/1.3
        for _ in range(8):
            mm=arb(float((lo+L).mid())/2)
            if g(mm): L=mm
            else: lo=mm
        L=arb(ub(L)); Qc=[ub(arb(N['Q0'])*m),ub(L**5*A*m),ub(2*arb(N['r3'])/L**2*m)]; Q=arb(max(Qc)); lam=arb(ub((Q/A).root(5)*m)); S_=[ub((2*lam**(2*j+1)).sqrt()*A*m) for j in range(5)]
        if it and all(arb(S_[j])<=s[j] for j in range(5)):
            N.update(L=ub(L),Lam=ub(lam),A1=ub(A),Q1=ub(Q),s=[ub(x) for x in s],why=int(np.argmax(Qc))); 
            bad=arith_ok(N,h)
            if bad: raise ArithmeticError('Arith fields fail: '+','.join(bad))
            return N
        s=[arb(ub(arb(x)*(1.0001 if it<25 else 2))) for x in S_]
    raise ArithmeticError('field box does not close')
