"""CERTIFIED (arb, interval subdivision) own recheck of Lemma 4a's n4,n3*,n2*,m23 and of A~+ : F=-(J/a) kappa_ss of the normal graph over a curve of curvature k(x), derived here by sympy from Gamma=g+e n.
usage: python3 -I tipjets.py slab nballs"""
import sys; sys.path.insert(0,'.'); from outer import *; import sympy as sp, time
x=sp.symbols('x'); E=sp.symbols('e0:5'); K=sp.symbols('k0:4')
def D(f): return sum(sp.diff(f,E[i])*E[i+1] for i in range(4))+sum(sp.diff(f,K[i])*K[i+1] for i in range(3))
a=1-K[0]*E[0]; J=sp.sqrt(a**2+E[1]**2); ka=(a*(E[2]+K[0]*a)-E[1]*(D(a)-K[0]*E[1]))/J**3; Fg=-(J/a)*D(D(ka)/J)/J
P=sp.Poly(sp.expand(sp.together(Fg*a**2*J**12).subs(sp.sqrt(a**2+E[1]**2),sp.Symbol('Js',positive=True))) if 0 else Fg.subs({}),E[2],E[3],E[4]) if 0 else None
def cf(i2,i3,i4):
    f=Fg
    for v,i in ((E[4],i4),(E[3],i3),(E[2],i2)):
        f=sp.diff(f,v,i)/sp.factorial(i) if i else f
        f=f.subs(v,0)
    return f
A4=cf(0,0,1); A30=cf(0,1,0); A31=cf(1,1,0); A20=cf(0,0,0); A21=cf(1,0,0); A22=cf(2,0,0); A23=cf(3,0,0)
assert sp.simplify(sp.diff(Fg,E[4])+1/J**4)==0 and sp.simplify(sp.diff(Fg,E[2],4))==0
gr=lambda f:[sp.diff(f,v) for v in E[:2]]
L=dict(n4=gr(A4),n30=gr(A30),A31=[A31],n20=[sp.diff(A20,u,v) for u in E[:2] for v in E[:2]],n21=gr(A21),m2=[A22],m23=[A23])
if __name__=='__main__':
  if 1:
    print('structure: A4=-1/J^4, F cubic in e2: ok',flush=True)
    from sympy.printing.pycode import PythonCodePrinter
    class Pr(PythonCodePrinter):
        def _print_Pow(s,ex,rational=False):
            b,q_=ex.base,ex.exp; n=abs(int(2*q_)); u='('+s._print(b)+')'; o='*'.join([u]*(n//2)+(['sq('+s._print(b)+')'] if n%2 else [])); return '('+o+')' if q_>0 else '(1/('+o+'))'
    fl={k:[sp.lambdify(list(E[:2])+list(K),f,modules=[{'sq':lambda v:arb(v).sqrt()},'math'],printer=Pr,cse=True) for f in v] for k,v in L.items()}
    nb=int(sys.argv[3]); PIN=json.load(open(S4+'t7/constants.json'))['slabs']; allok=True
  for sl in (range(int(sys.argv[1]),int(sys.argv[2])+1) if __name__=='__main__' else []):
    W=Whole(sl); mx={}; b=arb(0,1e-5); t0=time.time(); up=lambda v:float(arb(v).upper()) if v.is_finite() else float('inf')
    for q_ in range(nb):
        B=W.at(arb(-1+(2*q_+1)/nb,1/nb))
        for e_ in B.els:
            if float(e_.x.lower())>34.25: break
            m=max(4,int(float(e_.h.upper())/.03)+1); hh=e_.h
            for i in range(m):
                c=e_.ser((i+.5)/m,.5/m,1,4); k=[c[0],c[1]/hh,2*c[2]/hh**2,6*c[3]/hh**3]
                for n,fs in fl.items():
                    v=[abs(f(b,b,*k)) for f in fs]
                    if n in('n4','n30','n21'): r=up((v[0]**2+v[1]**2).sqrt()); r2=max(up(z) for z in v)
                    elif n=='n20': r=up(max(v,key=up)); r2=r/2; r=up((sum((z*z for z in v),arb(0))).sqrt())/2
                    else: r=r2=up(v[0])
                    if n=='n21': r,r2=r/2,r2/2
                    o=mx.get(n,(0,0,0)); mx[n]=(max(r,o[0]),max(r2,o[1]),o[2] if o[0]>=r else float(e_.x.mid()))
    p=PIN[str(sl)]['nonlinear']['tip']; o=dict(n4=mx['n4'][1],n3_0=mx['n30'][1],m3=mx['A31'][1],n2_0=mx['n20'][1],n21=2*mx['n21'][1],m2=mx['m2'][1],m23=mx['m23'][1]); r={k:o[k]/p[k]-1 for k in o}; ok=all(v<=0 for v in r.values()); allok&=ok; print(sl,ok,{k:'%.6g (%.1e)'%(o[k],r[k]) for k in o},flush=True)
  print('ALL',allok)
