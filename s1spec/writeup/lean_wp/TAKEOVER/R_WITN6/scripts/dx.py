"""Own exact reader of D: only the pickles polished_v2 (centres m 2^e), the 9 dyadic nodes, nrm, knots, C, K0.  Exact rationals (fmpq_poly).  No t6/base.py, no exbase.
exact(i) -> dict: lc,gc (lists of 9 fmpq), nd[j,m], bb[e,k], C, src tuple"""
import pickle,json
from flint import fmpq,fmpq_poly
S4='/home/claude/s1spec/step4/'; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
J=json.load(open(T+'WITN3/out/baseD.json')); 
def fq(s): a=s.split('/'); return fmpq(int(a[0]),int(a[1]) if len(a)>1 else 1)
NU=[fq(s) for s in J['nodes_nu']]
def dq(x):
    a,b=float(x).as_integer_ratio(); return fmpq(a,b)
NRM=[dq(float.fromhex(s)) for s in J['nrm']]; TK=[dq(float.fromhex(v)) for v in json.load(open(S4+'p2/out_v42/tip_knots.json'))['xtip']]
assert [float.fromhex(v) for v in J['tk']]==[float.fromhex(v) for v in json.load(open(S4+'p2/out_v42/tip_knots.json'))['xtip']]
SN=[2*v-1 for v in NU]; LAG=[]
for j in range(9):
    p=fmpq_poly([1])
    for k in range(9):
        if k!=j: p=p*fmpq_poly([-SN[k],1])*(1/(SN[j]-SN[k]))
    LAG.append(p)
def dy(m,e): return fmpq(m)*(fmpq(2)**e if e>=0 else 1/fmpq(2)**(-e))
def pad(p): c=list(p.coeffs()); return c+[fmpq(0)]*(9-len(c))
def exact(i):
    d=pickle.load(open(S4+'t1/polished_v2/slab_%03d.pkl'%i,'rb')); Y=d['Yn']; N=d['N']; n=d['n']; C=[float(v) for v in d['C']]; assert N==41+len(C) and d['P']==11 and len(Y)==9
    rows=[[dy(t[0],t[1]) for t in r] for r in Y]
    P=[]
    for k in range(n+2):
        p=fmpq_poly([0])
        for j in range(9): p=p+LAG[j]*rows[j][k]
        P.append(p)
    nd={};bb={};k=0; Z=[fmpq(0)]*9
    for j in range(N+1):
        for m in range(5):
            if (j==0 and m in(0,1,3)) or (j==N and m in(1,3)): nd[j,m]=Z
            else: nd[j,m]=pad(P[k]*(1/NRM[m])); k+=1
        if j<N: a,b=P[k]*(1/NRM[10]),P[k+1]*(1/NRM[11]); k+=2; bb[j,0]=pad(a-b); bb[j,1]=pad(b*2)
    assert k==n,(k,n)
    return dict(N=N,C=C,lc=pad(P[n]),gc=pad(P[n+1]),nd=nd,bb=bb,Y=Y,P=P,rows=rows)
