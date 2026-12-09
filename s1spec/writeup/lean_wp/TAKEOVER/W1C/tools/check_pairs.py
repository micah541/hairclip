# W1C: check that the Lean pair coefficients g_ab (= c_ab / W) equal flux2_forms.pkl level-0 reduced form exactly [sym].
import pickle, sympy as sp, json, hashlib, sys
PK='/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_forms.pkl'
f=pickle.load(open(PK,'rb'))
x=sp.Symbol('x',real=True)
W=sp.Function('W')(x); Z=sp.Function('Z')(x); C=sp.Function('C')(x); K=sp.Function('K')(x); J=sp.Function('J')(x)
ns=sp.__dict__.copy(); ns['x']=x
lv=f['level0'] if 'level0' in f else f[0]
D=lambda e,n=1: sp.diff(e,x,n)
psi1=-D(W)/W   # psi' = -W'/W
z=[Z]+[D(Z,i) for i in range(1,5)]
Jp=D(J)
mine={
 (2,0): W*(J*(2*Z*z[2]-4*z[1]**2+4*psi1*Z*z[1]) - Z*z[1]*Jp),
 (2,1): W*(-4*Z*z[1]*J),
 (1,0): W*(4*Z*z[3]*J+3*Z*z[2]*Jp+2*Z*z[1]*K),
 (0,0): W*(Z*z[4]*J+Z*z[3]*Jp+K*Z*z[2]+Z*z[1]*C),
}
res={}
for key,srep in lv.items():
    a,b=map(int,key.split(','))
    e=eval(srep,ns)
    d=sp.simplify(sp.expand(e-mine[(a,b)]))
    res[key]=(d==0)
    print(key, d==0)
print('keys', sorted(lv.keys()))
print('pkl sha256', hashlib.sha256(open(PK,'rb').read()).hexdigest())
assert all(res.values()) and len(lv)==4
