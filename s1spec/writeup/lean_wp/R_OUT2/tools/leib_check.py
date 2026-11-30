"""sympy identity (exact): d^d/ds^d [eps*om*rem*A] = eps*om * sum_{p+q+u=d} d!/(p!q!u!) (-4)^p [(d/ds-1)^q rem] A^(u),  eps = e^{-4s}, om = 28 e^{-s}"""
import sympy as sp, math
s = sp.Symbol('s'); rem = sp.Function('rem')(s); Af = sp.Function('A')(s); eps = sp.exp(-4*s); om = 28*sp.exp(-s)
def Dq(q):
    f = rem
    for _ in range(q): f = sp.diff(f, s) - f
    return f
for d in (1, 2):
    lhs = sp.diff(eps*om*rem*Af, s, d)
    rhs = eps*om*sum(sp.Integer(math.factorial(d)//(math.factorial(p)*math.factorial(q)*math.factorial(d - p - q)))*(-4)**p*Dq(q)*sp.diff(Af, s, d - p - q) for p in range(d + 1) for q in range(d + 1 - p))
    no4 = eps*om*sum(sp.Integer(math.factorial(d)//(math.factorial(p)*math.factorial(q)*math.factorial(d - p - q)))*Dq(q)*sp.diff(Af, s, d - p - q) for p in range(d + 1) for q in range(d + 1 - p))
    print('d =', d, ' residual with (-4)^p:', sp.simplify(sp.expand(lhs - rhs)), ';  residual without (as coded, any signs) is zero:', sp.simplify(sp.expand(lhs - no4)) == 0)
