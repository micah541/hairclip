"""Generate the HasDerivAt stages for kss of the normal graph over S1 (GraphOpKss.lean) and check the final identity
-Ji*al*Fcore = kss against graph_struct.pkl.  Rules = graph_struct.py's (al' = -m u0 - k u1, Ji' = -Ji^3 (al al' + u1 u2))."""
import sympy as sp, pickle, sys
K,M,P,Q,U0,U1,U2,U3,U4,U5,A,Ji=sp.symbols('K M P Q U0 U1 U2 U3 U4 U5 A Ji')
Ap=-M*U0-K*U1
rules={K:M,M:P/4,P:-K*Q,Q:1+K*P,U0:U1,U1:U2,U2:U3,U3:U4,U4:U5,A:Ap,Ji:-Ji**3*(A*Ap+U1*U2)}
D=lambda e: sp.expand(sum(sp.diff(e,v)*r for v,r in rules.items()))
k0=sp.expand((K*(A**2+U1**2)+A*U2-U1*Ap)*Ji**3)
k1=D(k0); s1=sp.expand(k1*Ji); k2=D(s1); s2=sp.expand(k2*Ji)
assert not k2.has(U5)
# final identity against the pickle
GS=pickle.load(open('/home/claude/s1spec/step3nl_v4c/graph_struct.pkl','rb'))
g=dict(zip(sp.symbols('Ji al k m p q u0 u1'),[Ji,A,K,M,P,Q,U0,U1]))
F=sum(cf.subs(g,simultaneous=True)*U2**i*U3**j*U4**l for (i,j,l),cf in GS.items())
assert sp.simplify(sp.expand(-Ji*A*F) - s2)==0
print('-- final identity  -Ji*al*Fcurv = kss : OK', file=sys.stderr)
LN={K:'S.k y',M:'S.m y',P:'S.p y',Q:'S.q y',U0:'u y',U1:'deriv u y',U2:'iteratedDeriv 2 u y',
    U3:'iteratedDeriv 3 u y',U4:'iteratedDeriv 4 u y',A:'gA S u y',Ji:'gJi S u y'}
HN={K:'hK',M:'hM',P:'hP',Q:'hQ',U0:'hU0',U1:'hU1',U2:'hU2',U3:'hU3',A:'hA',Ji:'hJi'}
ORDER=[K,M,P,Q,U0,U1,U2,U3,A,Ji]
def num(c):
    c=sp.Rational(c)
    s=str(abs(c.p)) if c.q==1 else f'({abs(c.p)} / {c.q})'
    return s, c<0
def terms(e):
    out=[]
    for t in sp.Add.make_args(e):
        c,rest=t.as_coeff_Mul()
        pw=rest.as_powers_dict()
        fac=[]
        for v in ORDER:
            fac+= [v]*int(pw.get(v,0))
        assert len(fac)>0 and all(v in ORDER for v in pw), t
        out.append((sp.Rational(c),fac))
    return out
def shape(e):
    parts=[]
    for c,fac in terms(e):
        prod=LN[fac[0]]
        for v in fac[1:]: prod=f'({prod}) * {LN[v]}'
        s,neg=num(c)
        parts.append(f'({"-" if neg else ""}{s} * ({prod}))')
    acc=parts[0]
    for p_ in parts[1:]: acc=f'({acc} + {p_})'
    return acc
def comb(e):
    parts=[]
    for c,fac in terms(e):
        prod=HN[fac[0]]
        for v in fac[1:]: prod=f'({prod}).mul {HN[v]}'
        s,neg=num(c)
        parts.append(f'(({prod}).const_mul ({"-" if neg else ""}{s} : ℝ))')
    acc=parts[0]
    for p_ in parts[1:]: acc=f'({acc}).add {p_}'
    return acc
def poly(e):
    s=sp.sstr(e).replace('**',' ^ ')
    for v in sorted(ORDER+[U4],key=lambda v:-len(str(v))):
        pass
    # replace symbols by Lean terms (tokens)
    import re
    def rep(m): return '('+LN[sp.Symbol(m.group(0))]+')'
    return re.sub(r'\b(K|M|P|Q|U0|U1|U2|U3|U4|A|Ji)\b',rep,s)
out={'k0_shape':shape(k0),'k0_comb':comb(k0),'k1':poly(k1),'s1_shape':shape(s1),'s1_comb':comb(s1),'k2':poly(k2),
     'k0':poly(k0),'s1':poly(s1)}
for kk,v in out.items(): print(f'@@{kk}\n{v}')
print(len(terms(k0)),len(terms(s1)),len(sp.Add.make_args(k2)),file=sys.stderr)
