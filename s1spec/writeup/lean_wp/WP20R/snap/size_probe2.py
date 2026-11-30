"""WP20R probe: N2 identity Fcore(Ji=1/S) = -(1/al) D(D(kap)/S), S = J symbol with D(S) = (al al' + U1 U2)/S."""
import re, time, sympy as sp
t0=time.time()
src=open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/GraphOpDefs.lean').read()
k,m,p,q=sp.symbols('k m p q'); U0,U1,U2,U3,U4=sp.symbols('U0 U1 U2 U3 U4'); Ji,alS=sp.symbols('Ji al'); S=sp.symbols('S',positive=True)
coef={}
for key in ['000','100','010','001','110','200','300']:
    mt=re.search(r'def c'+key+r' \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n',src,re.S)
    coef[key]=sp.sympify(mt.group(1).replace('^','**').replace('\n',' '),locals={'Ji':Ji,'al':alS,'k':k,'m':m,'p':p,'q':q,'u0':U0,'u1':U1})
al=1-k*U0
E=al**2+U1**2
rules={p:-k*q,q:1+k*p,k:m,m:p/4,U0:U1,U1:U2,U2:U3,U3:U4}
def D(e):
    r=sum(sp.diff(e,v)*rr for v,rr in rules.items())
    return r+sp.diff(e,S)*sp.expand(sp.diff(E,U0)*U1+sp.diff(E,U1)*U2+sp.diff(E,k)*m)/(2*S)
kap=(al*U2+k*E+U1*(m*U0+k*U1))/S**3
Fst=-(1/al)*D(D(kap)/S)
Fc=sum(coef[key]*U2**int(key[0])*U3**int(key[1])*U4**int(key[2]) for key in coef).subs({Ji:1/S,alS:al})
d=sp.together(Fst-Fc); n,dd=sp.fraction(d); n=sp.expand(n)
P=sp.Poly(n,S)
print('num terms',len(sp.Add.make_args(n)),'deg S',P.degree(), 'den', sp.factor(dd), f'{time.time()-t0:.0f}s')
rr=0
for (ee,),cf in P.terms(): rr+=cf*sp.expand(E)**(ee//2)*S**(ee%2)
print('residual zero', sp.expand(rr)==0)
