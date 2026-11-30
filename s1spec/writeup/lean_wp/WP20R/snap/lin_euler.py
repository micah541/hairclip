import sympy as sp
exec(open('tools/lin_flux.py').read().split('# ansatz')[0])
# Euler operator of rho*target (rho as symbol R with R' = -f1 R)
R=sp.Symbol('R'); rules2=dict(rules); rules2[R]=-f1*R
def Dt2(e): return sp.expand(sum(sp.diff(e,v)*r for v,r in rules2.items()))
L=R*target
E=0
for j in range(5):
    t=sp.diff(L,W[j])
    for _ in range(j): t=Dt2(t)
    E+=(-1)**j*t
print('Euler', sp.simplify(E))
print('target', target)
