"""NumE02T ND1-8, NF1-7 and NumGard e1R,e0R (C^4 slow functions, corners of the box + interior); Fa/Fb fields of QHair."""
import sys,itertools; sys.argv=['x','NONE']
exec(open('chk4.py').read().rsplit("if __name__==",1)[0])
t_=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/E02S/Const.lean').read(); lit={m[1]:Fraction(m[2]) for m in re.finditer(r'  (N[DF]\d|R\d+) := (\S+)',t_)}
nm=['c','d010','d100','A0','A1','d200','d110','d300']; K={n:coef9(n) for n in nm if n[0]!='A'}
eta=lambda x:1e-4 if x<=8 else 1e-3 if x<=16.25 else .02
def ev(n,v,a): return abs(A0(v,a)) if n=='A0' else abs(A1(v,a)) if n=='A1' else abs(atB(K[n],v,a))
import numpy as np
def run(xs,mp):
    best={k:arb(0) for k in set(mp.values())}
    for x in xs:
        for s,u,w in itertools.product((-1,1),(-1,0,1),(-1,0,1)):
            et=Fraction(str(eta(x))); v,a,th=vec(arb(x),arb(Q(s,4000)),arb(Q(u*et.numerator,et.denominator)),arb(Q(w*et.numerator,et.denominator)))
            for n,k in mp.items():
                z=ev(n,v,a); best[k]=z if z>best[k] else best[k]
    for k in sorted(best): rec(k,best[k],lit[k])
run([float(x) for x in np.r_[np.linspace(0,8,161),np.linspace(8.0001,12,81)]],{n:'ND%d'%i for n,i in zip(['c','d010','d100','A0','A1','d200','d110','d300'],range(1,9))})
run([float(x) for x in np.r_[np.linspace(12,16.25,86),np.linspace(16.2501,34.249,181)]],{'c':'NF1','d010':'NF2','d100':'NF3','d200':'NF4','d110':'NF5','d300':'NF6','A0':'NF7','A1':'NF7'})
def e10(x):
    k,m,p,q,th=pv(arb(x)); return abs(3.5*k**2*q-9*m*p),abs(k**3*p+k**2+4.5*k*m*q-arb(5)/8*p**2)
g=[e10(x) for x in np.linspace(0,34.249,3000)]; rec('R163',max((z[0] for z in g),key=float),lit['R163']); rec('R107',max((z[1] for z in g),key=float),lit['R107'])
print('TOTAL',len(res),'FAIL',[n for n,v in res.items() if v[2]<0]); json.dump(res,open('../out_chk9.json','w'),indent=1)
