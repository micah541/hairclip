"""NumMod EA*/EB* and SU*/SR* 'for all w' clauses tested on random trigonometric w (sampled)."""
import sys; sys.argv=['x','NONE']; import random
exec(open('chk4.py').read().rsplit("if __name__==",1)[0]); random.seed(5)
t_=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/ModM/Const.lean').read(); C={m[1]:float(m[2]) for m in re.finditer(r'  (\w+) := (-?[0-9.e+-]+)\s',t_)}
sc=arb('-2.5389116054863997e-25'); F=[lambda x:prof(x,1)[2][0],lambda x:-prof(x,1)[4].sin()[0],lambda x:cf(f3(x,1)*sc,0)]
core=[b for b in HB if float(b)<float(XC0)+1e-9]; st=[XC0,XC0+1,XC0+2,XC1]; brk=core+st[1:]
def W(om,ph,am): return lambda x,n:S_([sum(a*o**j*(o*x+p+j*arb.pi()/2).cos() for o,p,a in zip(om,ph,am))/FACT[j] for j in range(n)],n)
D_=lambda s,j:cf(s,j)*FACT[j]
worst={}
def up(k,v): v=float(v); worst[k]=max(worst.get(k,0),v)
for t in range(14):
    om=[arb(random.choice([0,.05,.3,1,2,4])) for _ in range(2)]; ph=[arb(random.uniform(0,6.3)) for _ in range(2)]; am=[arb(random.uniform(-1,1)*.005) for _ in range(2)]
    w=W(om,ph,am); al=arb(random.choice([-1,1])*random.choice([1e-3,1e-4,0]))
    xs=[XC0+arb(i)/20 for i in range(61)]; sup=[max((abs(D_(w(x,4),j)) for x in xs),key=float) for j in range(4)]; S=[float(z)*1.0005 for z in sup]
    pcm=lambda x:(lambda k,m,p,q,th,c,ww:(lambda P:-(D_(P,4)-D_(c,0)*D_(ww,4))-k**2*(D_(P,2)-D_(c,0)*D_(ww,2))-l1f(k,m,q)*(D_(P,1)-D_(c,0)*D_(ww,1)))(S_([cf(c*ww,i) for i in range(5)],5)))(*pv(x),chi(x,5),w(x,5))
    for j in range(3):
        v=abs(quad(lambda x:rho(x,1)[0]*pcm(x)*F[j](x),st,10)); 
        up('SU%d'%j,v/sum(C['kap%d_%d'%(j,i)]*S[i] for i in range(4))); up('SR%d'%j,v/(C['kap%d_0'%j]*S[0]+C['kap%d_1'%j]*S[1]+C['kapR%d_2'%j]*S[2]))
    wt=lambda x,n:chi(x,n)*w(x,n)
    A=float(quad(lambda x:rho(x,1)[0]*cf(wt(x,1),0)**2,brk,8).sqrt()); W1=float(quad(lambda x:rho(x,1)[0]*D_(wt(x,2),1)**2,brk,8).sqrt())
    def pcs(x):
        k,m,p,q,th=pv(x); u=u0(al,x,2)+w(x,2); a0,a1=cf(u,0),cf(u,1); c=cf(chi(x,1),0); g=1-k*a0; return c*(-a0+a1*q/g)+c*cf(w(x,1),0),c*a1*th.cos()/g
    for j in range(3):
        for i,(E,P1,P0,I,Ik) in enumerate((('e1','Pq1','Pq0','ISq','ISqk'),('e2','Pc1','Pc0','ISc','ISck'))):
            v=abs(quad(lambda x:rho(x,1)[0]*pcs(x)[i]*F[j](x),brk,8)); a=abs(float(al)); r=C['%s_%d'%(E,j)]*a+C['%s_%d'%(P1,j)]*W1+C['%s_%d'%(P0,j)]*a*A+C['%s_%d'%(I,j)]*S[1]+C['%s_%d'%(Ik,j)]*a*S[0]
            up('E%s%d'%('AB'[i],j),v/r)
print({k:round(v,4) for k,v in worst.items()}); print('FAIL' if max(worst.values())>1 else 'all ratios <= 1')
