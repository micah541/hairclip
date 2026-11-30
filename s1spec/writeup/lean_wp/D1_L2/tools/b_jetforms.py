"""print the new level-2 jet bound coefficients (r = 3) in Lean syntax, with pExp symbolic (used to write PW2Coef.lean)"""
import sympy as sp
a = sp.symbols('a0:5'); b = sp.symbols('b0:5'); M1, Um, P = sp.symbols('M1 Um pExp', positive=True)
z2, z3, z4 = sp.symbols('z2 z3 z4', positive=True)
c1 = P**2 - P
GA = [a[1], a[2]*M1, a[3]*M1**2 + a[2]*(P**2*Um + z2), a[4]*M1**3 + 3*a[3]*M1*(P**2*Um + z2) + a[2]*(P**3*Um + z3)]
GB = [b[1], b[2]*M1, b[3]*M1**2 + b[2]*(P**2*Um + z2), b[4]*M1**3 + 3*b[3]*M1*(P**2*Um + z2) + b[2]*(P**3*Um + z3)]
q1 = [c1*P**k*Um for k in range(4)]; q2 = [(2*P)**k*P**2*Um**2 for k in range(4)]
V2b = z2 + P**2*Um; V3b = z3 + P**3*Um
e = {}
e['03'] = sum(sp.binomial(3, k)*(GA[k]*q1[3-k] + GB[k]*q2[3-k]) for k in range(4))
e['13'] = (a[3]*M1**3 + 3*a[2]*M1*V2b + a[1]*V3b) + (b[3]*M1**3 + 3*b[2]*M1*V2b + b[1]*V3b)*(M1 + P*Um) \
    + 3*(b[2]*M1**2 + b[1]*V2b)*(V2b + P**2*Um) + 3*b[1]*M1*(V3b + P**3*Um) + b[0]*(z4 + 2*P**4*Um)
e['23'] = a[3]*M1**3 + 3*a[2]*M1*V2b + a[1]*V3b
def lean(x):
    s = sp.sstr(sp.expand(x)).replace('**', ' ^ ')
    for k in range(5): s = s.replace('a%d' % k, 'a %d' % k).replace('b%d' % k, 'b %d' % k)
    return s
for k, x in e.items():
    Pl = sp.Poly(sp.expand(x), z2, z3, z4)
    for mon, c in Pl.terms(): print(k, mon, lean(c))
