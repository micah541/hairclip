"""exact replay prototype: run for u=(1-d)PM+d PP+e, d in [0,1].  argv: nu (substeps per piece)"""
import sys,json; from fractions import Fraction as F
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'S1EX/scripts'); import check
c=json.load(open(T+'S1EX_L/out/cert_trunc.json')); B=150; b=2**B; PM,PP=c['Pm'],c['Pp']; nu=int(sys.argv[1]); RR=F(b,2**int(sys.argv[2]))
l1=check.l1
def dfm(i):
    a,p=PM[i],PP[i]; V=[check.padd(y,[-z for z in x]) for x,y in zip(a,p)]
    dM,dP=check.defect(a,3,B),check.defect(p,3,B); d=[max(x,y) for x,y in zip(dM,dP)]
    d[2]+=l1(check.conv(V[0],V[3]))//4+1; d[3]+=l1(check.conv(V[0],V[2]))//4+1
    return d,[max(l1(x),l1(y)) for x,y in zip(a,p)],V
def rhs(E,W,d,l):
    h=F(1,4*nu); K,M,P,Q=l
    AW=[W[1],W[2]/4,(Q*W[0]+(K+RR)*W[3])/b,(P*W[0]+(K+RR)*W[2])/b]; dd=[F(d[0]),F(d[1],4),F(d[2],b),F(d[3],b)]
    return [E[j]+h*(AW[j]+dd[j]) for j in range(4)]
E=[F(x) for x in c['es']]; ev=lambda L,t:sum(x*t**k for k,x in enumerate(L)); print('es',[float(x/b) for x in E])
for i in range(115):
    d,l,V=dfm(i)
    for _ in range(nu):
        W=E
        for it in range(60): W=[F(-((-x.numerator)//x.denominator)+1) for x in (y*(1+F(1,2**30)) for y in rhs(E,W,d,l))]
        assert all(a<w for a,w in zip(rhs(E,W,d,l),W)) and max(W)<=RR; E=W
    if i%12==0 or i==114: print(i,'sig %.2f'%(26.3671875-(2*i+1)/8),'W',['%.2g'%float(x/b) for x in E],'def',['%.1g'%float(F(x)/b/s) for x,s in zip(d,(1,4,b,b))],'l1',['%.2g'%float(F(x)/b) for x in l],'V',['%.2g'%float(F(l1(v))/b) for v in V],flush=True)
