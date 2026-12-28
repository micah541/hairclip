"""Own evaluator and checker of `PosD` (P2W5/Pos.lean) from the stored strings.  thP, gP as exact polynomials (balls only for exp(i c0)); jc against lb.Base on every element met by J k (Lean: el e at x_e inclusive; x<0: element 0)."""
from s1 import *
from flint import arb_series
from math import comb,factorial,perm
up=lambda v:abs(v).upper()
def P(s):
    if '/2^' in s: a,b=s.split('/2^'); return Fr(int(a),2**int(b))
    return Fr(s)
A_=lambda q:q if isinstance(q,arb) else arb(q.numerator)/q.denominator
def comp(p,s):
    N=s.prec; c=p(arb_poly([s[0],1])).coeffs()[:N]; z=arb_series([arb(0)]+[s[i] for i in range(1,N)],N); r=arb_series([c[-1]] if c else [0],N)
    for v in reversed(c[:-1]): r=r*z+v
    return r
class Chain:
    def __init__(S,F,B,jm,le0,used,pre='P.'):
        def le(nm,a,b,c=None,strict=False): (a,b)=(A_(a),A_(b)) if isinstance(a,arb) or isinstance(b,arb) else (a,b); le0(nm,a,b,c,strict)
        g=lambda k:(used.add(pre+k),P(F[pre+k]))[1]; S.N=int(g('N')); S.n=int(g('n')); S.c=[]; NN=S.N; mx={}
        for k in range(NN+1):
            z={a:g('%d.%s'%(k,a)) for a in ('x','m','h','r','Rr','tau','eg','Gx','Gy')}; z['c']=[g('%d.c.%d'%(k,i)) for i in range(12)]; z['eps']=[g('%d.eps.%d'%(k,j)) for j in range(jm+1)]; used.add(pre+'%d.e'%k); S.c.append(z)
        S.xe=g('%d.x'%(NN+1)); S.jm=jm
        for k,z in enumerate(S.c): z['x1']=S.c[k+1]['x'] if k<NN else S.xe
        le('P.x0',abs(S.c[0]['x']),Fr(0)); le('P.start',(A_(S.c[0]['Gx'])**2+A_(S.c[0]['Gy'])**2).sqrt(),S.c[0]['r'])
        for k,z in enumerate(S.c):
            m,h,c=z['m'],z['h'],z['c']; lo,hi=m-h,m+h; z['lo'],z['hi']=lo,hi
            le('P.h0',Fr(0),h,k,True); le('P.h0',z['x'],z['x1'],k); le('P.h0',lo,z['x'],k); le('P.h0',z['x1'],hi,k)
            ca=[A_(v) for v in c]; E=[acb(1)]
            for n in range(S.n-1): E.append(acb(0,1)/(n+1)*sum((E[n-i]*(ca[i+1]*(i+1)) for i in range(min(n,10)+1)),acb(0)))
            u=acb(ca[0].cos(),ca[0].sin())*A_(h); q=[acb(0)]+[u*e/(i+1) for i,e in enumerate(E)]; z['Qr'],z['Qi']=arb_poly([v.real for v in q]),arb_poly([v.imag for v in q]); z['th']=arb_poly(ca); z['mA'],z['hA']=A_(m),A_(h)
            t0=(A_(z['x'])-z['mA'])/z['hA']; z['cst']=(A_(z['Gx'])-z['Qr'](t0),A_(z['Gy'])-z['Qi'](t0))
            R=A_(z['Rr']); le('P.rem2',Fr(2),z['Rr'],k); le('P.rem',2*sum((abs(ca[i])*R**i for i in range(1,12)),arb(0)).exp()/R**S.n,z['tau'],k)
            # jc : whole J, every element met
            sup=[arb(0)]*(jm+1); e0=max(i for i in range(B.n+1) if i==0 or not B.x[i]>A_(lo)); e1=max(i for i in range(B.n+1) if i==0 or not B.x[i]>A_(hi)); assert A_(hi)<=B.l
            for e in range(e0,e1+1):
                a=A_(lo) if e==0 else B.x[e].max(A_(lo)); b=B.x[e+1].min(A_(hi)); 
                if not a<=b: a=b=(B.x[e] if not A_(lo)>B.x[e] else A_(lo))
                y=(a+b)/2; s=((b-a)/2).upper(); he=B.h[e]; pb=B.I[e](arb_poly([(y-B.x[e])/he,1/he]))*he+(B.th0[e]-arb.pi()/2); pt=z['th'](arb_poly([(y-z['mA'])/z['hA'],1/z['hA']])); d=(pb-pt).coeffs()
                for j in range(jm+1): sup[j]=sup[j].max(sum((up(d[i])*perm(i,j)*s**(i-j) for i in range(j,len(d))),arb(0)).upper())
            for j in range(jm+1): le('P.jc%d'%j,sup[j],z['eps'][j],k)
            z['nel']=e1-e0+1; lam=z['eps'][0]+z['tau']; le('P.eg',z['r']+lam*2*h,z['eg'],k)
        for k in range(NN):
            z=S.c[k]; g1=S.g(k,A_(z['x1'])); n=S.c[k+1]; le('P.step',((g1.real-A_(n['Gx']))**2+(g1.imag-A_(n['Gy']))**2).sqrt()+A_(z['r']+(z['eps'][0]+z['tau'])*(z['x1']-z['x'])),n['r'],k)
    def g(S,k,x): z=S.c[k]; t=(x-z['mA'])/z['hA']; return acb(z['cst'][0]+z['Qr'](t),z['cst'][1]+z['Qi'](t))
    def gs(S,k,x): z=S.c[k]; t=(x-z['mA'])/z['hA']; return comp(z['Qr'],t)+z['cst'][0],comp(z['Qi'],t)+z['cst'][1]
    def thp(S,k,j):
        z=S.c[k]; p=z['th']
        for _ in range(j): p=p.derivative()
        return p*(1/z['hA']**j)
    def ths(S,k,x,j=0): z=S.c[k]; return comp(S.thp(k,j),(x-z['mA'])/z['hA'])
    def tha(S,k,x,j=0): z=S.c[k]; return S.thp(k,j)((x-z['mA'])/z['hA'])
    def supth(S,k,j,a,b,NP=16):
        r=arb(0); hw=(up(b-a)/(2*NP)*Q(1000001,1000000)).upper(); p=S.thp(k,j); z=S.c[k]
        for i in range(NP): y=a+(b-a)*Q(2*i+1,2*NP); r=r.max(sum((up(v)*hw**q for q,v in enumerate(p(arb_poly([(y-z['mA'])/z['hA'],1/z['hA']])).coeffs())),arb(0)).upper())
        return r
    def inJ(S,k,a,b): z=S.c[k]; return bool(A_(z['lo'])<=a) and bool(b<=A_(z['hi']))
