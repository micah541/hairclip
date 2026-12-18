import sympy as sp
X=sp.symbols('X'); w=sp.Function('w')
phi=(1+X**2)**sp.Rational(2,3)/4
F=w(X)*sp.exp(phi)
ws=[sp.diff(w(X),X,j)*sp.exp(phi) for j in range(4)]
F1=sp.simplify((sp.diff(F,X)-ws[1]).subs(X,0).doit())
F3=sp.simplify((sp.diff(F,X,3)-ws[3]-ws[1]).subs(X,0).doit())
print(F1,F3)
s,c=sp.symbols('s c',positive=True); x=sp.symbols('x')
e1=4*(x/(4*c))*(1-(x/(4*c))**2)**4; e3=64*(x/(4*c))**3*(1-(x/(4*c))**2)**4/6
print([sp.diff(e1,x,k).subs(x,0) for k in range(5)],[sp.diff(e3,x,k).subs(x,0) for k in range(5)])
print(sp.Poly(sp.expand(e1),x).all_coeffs()[::-1]); print(sp.Poly(sp.expand(e3),x).all_coeffs()[::-1])
