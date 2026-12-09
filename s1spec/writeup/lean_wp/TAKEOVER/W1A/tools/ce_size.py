# size of Lean CE trees (iterated d, unsimplified) and expanded monomial counts after eval
import sympy as sp
def d(e,R):
    t=e[0]
    if t=='a': return R(e[1])
    if t=='c': return ('c',0)
    if t=='+': return ('+',d(e[1],R),d(e[2],R))
    if t=='*': return ('+',('*',d(e[1],R),e[2]),('*',e[1],d(e[2],R)))
def size(e): return 1 if e[0] in 'ac' else 1+size(e[1])+size(e[2])
def ev(e,S):
    t=e[0]
    if t=='a': return S(e[1])
    if t=='c': return sp.Integer(e[1])
    if t=='+': return ev(e[1],S)+ev(e[2],S)
    return ev(e[1],S)*ev(e[2],S)
A=lambda x:('a',x); C=lambda c:('c',c); add=lambda a,b:('+',a,b); mul=lambda a,b:('*',a,b)
neg=lambda a: mul(C(-1),a)
al=add(C(1),neg(mul(A('k0'),A('u'))))
def RB(a):
    if a=='Y': return add(mul(al,A('rY')),neg(mul(A('b0'),A('rH'))))
    if a=='rY': return neg(mul(A('k0'),A('rH')))
    if a=='rH': return mul(A('k0'),A('rY'))
    if a=='u': return A('b0')
    return A(a[0]+str(int(a[1:])+1))
N0=add(mul(al,A('rH')),mul(A('b0'),A('rY'))); P0=RB('Y')
symB=lambda a: sp.Symbol(a)
for nm,e in (('N',N0),('P',P0)):
    for j in range(5):
        print(nm,j,size(e),len(sp.Add.make_args(sp.expand(ev(e,symB))))); e=d(e,RB)
def RM(a):
    if a=='Y': return A('P0')
    if a=='iq': return neg(mul(mul(A('iq'),A('iq')),A('P1')))
    return A(a[0]+str(int(a[1:])+1))
for nm,e in (('Fx',mul(A('N0'),A('iq'))),('r',mul(A('Y'),A('iq')))):
    for j in range(5):
        print(nm,j,size(e),len(sp.Add.make_args(sp.expand(ev(e,symB))))); e=d(e,RM)
