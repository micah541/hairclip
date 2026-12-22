from adj import *
import adj, re, json
from chk1 import rec,res,supx,L
def lits(fn,mark):
    T=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'+fn).read(); T=T[T.index(mark):]
    return {m[1]:Fraction(m[2]) for m in re.finditer(r'^\s*(\w+)\s*:=\s*(-?[0-9.eE+-]+)',T,re.M)}
C2=lits('E02S/Const.lean','def e02C'); M=lits('ModM/Const.lean','def modC')
inr=[b for b in BRK if b<float(XC1)]; HB=[0.]+inr+[XC0,XC1]; HB=sorted({float(b):b for b in HB if 0<=float(b)<=float(XC1)+1e-9}.values(),key=float)
def ref(l,n=1):
    o=[]
    for a,b in zip(l,l[1:]):
        a=arb(a);b=arb(b); o+=[(a+(b-a)*i/n).mid() for i in range(n)]
    return o+[arb(l[-1])]
HB=ref(HB,2)
def ipr(f,g=None,brk=HB,n=16):
    return quad(lambda x:(lambda a:rho(x,1)[0]*a)(f(x)*(g or f)(x)),brk,n)
def P(i): return lambda x:prof(x,1)[i][0]
c1=lambda x:chi(x,1)[0]
f1=lambda x:c1(x)*prof(x,1)[2][0]
f2=lambda x:-c1(x)*prof(x,1)[4][0].sin()
g0=lambda x:c1(x)*psi3(x,1)[0]
f3v=lambda x:cf(f3(x,2),0)
def gAf(x): s=psi3(x,2); return c1(x)*(s[0]-prof(x,1)[3][0]*s[1])
def gBf(x): return c1(x)*psi3(x,2)[1]*prof(x,1)[4][0].cos()
def mem(name,v):
    rec(name+' lo',v,M[name+'lo'],'down'); rec(name+' hi',v,M[name+'hi'])
if __name__=='__main__':
    print("F'(0)/F(0), F'''(0)/F(0)",float(adj.f0[1]/adj.f0[0]),float(adj.f0[3]/adj.f0[0]))
    n3=ipr(f3v).sqrt(); g33=ipr(g0,f3v); print('unscaled nf3',float(n3),'g33',float(g33),'ratio',float(g33/n3))
    # scale: H33 lead 1/g33 and nf3 fix the scale from the certificate mid of g33P
    m00,m01,m11=ipr(f1),ipr(f1,f2),ipr(f2); mem('m00',m00);mem('m01',m01);mem('m11',m11)
    r0,r1=ipr(g0,f1),ipr(g0,f2); mem('r0',r0);mem('r1',r1)
    c0,cc1=ipr(f1,f3v),ipr(f2,f3v); print('<f1,F>/|F|',float(c0/n3),'<f2,F>/|F|',float(cc1/n3))
    ga,gb=ipr(gAf,f3v),ipr(gBf,f3v); print('gA/nf3',float(ga/n3),'gB/nf3',float(gb/n3))
    for k in ('nf3','gAlo','gAhi','gBlo','gBhi','g33Plo','g33Phi','g33Llo','g33Lhi'): print(k,float(M[k]))
    rec('N3E2',ipr(g0).sqrt(),C2['N3E2'])
    rec('NH2R',ipr(lambda x:c1(x)*h2(x,1)[0]).sqrt(),C2['NH2R'])
    aa,ab_,bb=ipr(gAf),ipr(gAf,gBf),ipr(gBf); top=lambda a,b,c:((a+c)/2+(((a-c)/2)**2+b*b).sqrt()).sqrt()
    rec('GABN',top(aa,ab_,bb),C2['GABN']); rec('NF12',top(m00,m01,m11),C2['NF12'])
    # projection norm of g0 off f1,f2,f3  (N3P)
    det=m00*m11-m01**2; print('dist',end=' ')
    import itertools
    Gm=[[m00,m01,c0/n3],[m01,m11,cc1/n3],[c0/n3,cc1/n3,arb(1)]]; rv=[r0,r1,g33/n3]
    from flint import arb_mat
    sol=arb_mat(Gm).solve(arb_mat([[z] for z in rv])); N3P=(ipr(g0)-sum(rv[i]*sol[i,0] for i in range(3))).sqrt(); rec('N3P',N3P,C2['N3P'])
    for al in ('2.5e-4','-2.5e-4','1e-5'):
        a=arb(al)
        def A1u(x):
            s=u0(a,x,2); k,m,p,q,th=[z[0] for z in prof(x,1)]; return c1(x)*(-s[0]+s[1]*q/(1-k*s[0]))+a*gAf(x)
        def B1u(x):
            s=u0(a,x,2); k,m,p,q,th=[z[0] for z in prof(x,1)]; return c1(x)*s[1]*th.cos()/(1-k*s[0])-a*gBf(x)
        rec('RA2 al=%s'%al,ipr(A1u).sqrt()/a**2,C2['RA2']); rec('RB2 al=%s'%al,ipr(B1u).sqrt()/a**2,C2['RB2'])
    json.dump(res,open(HERE+'/../out_chk2.json','w'),indent=1)
