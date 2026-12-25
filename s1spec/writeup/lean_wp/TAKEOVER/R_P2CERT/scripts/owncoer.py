"""own check of CellCert: N(s,x)=dW+A'W+WA+Z-sg sg'/(19/20) from P2/Coer.lean, W from the Lean tables; own base.  points: all pieces (3 times), x grid; reports smallest pivot"""
import sys,os,re,ast,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
ctx.prec=128
D='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2K/'
def lists(fn):
    t=open(D+fn).read(); o={}
    for m in re.finditer(r'def (\w+) : List[^=]*:= (\[.*?\])\n\n',t,re.S): o[m[1]]=ast.literal_eval(m[2].replace('⟨','(').replace('⟩',')'))
    return t,o
TB=[]
for n in range(12):
    t,o=lists(f'T{n:02d}.lean'); a,b=re.search(r'RawT := ⟨(.*?), (.*?)⟩',t).groups()
    TB.append((sum((o[q] for q in a.split(' ++ ')),[]),sum((o[q] for q in b.split(' ++ ')),[])))
t,o=lists('Pieces.lean'); PC=sum((o[q] for q in re.search(r'def pieces[^=]*:= (.*)',t)[1].split(' ++ ')),[])
S30=arb(2)**-30
def W(n,t,x,c):
    """list of 10 (w,dw) for table mix"""
    r=[]; u=2*x-c
    for e in range(10):
        v=d=arb(0)
        for T,f in((TB[n],1-t),(TB[n+1],t)):
            a,b=T[0][c][e],T[0][c+1][e]; C=T[1][c][e]; p=C[0]+u*(C[1]+u*(C[2]+u*(C[3]+u*C[4]))); q=C[1]+u*(2*C[2]+u*(3*C[3]+u*4*C[4]))
            v+=f*((1-u)*a+u*b+u*(1-u)*p); d+=f*2*(b-a+(1-2*u)*p+u*(1-u)*q)
        r.append((v*S30,d*S30))
    return r
IX=lambda i,j:max(i,j)*(max(i,j)+1)//2+min(i,j)
def Nmat(n,t,x,cell,j,k,Q,c):
    w=W(n,t,x,cell); M=[[w[IX(a,b)][0] for b in range(4)] for a in range(4)]; dM=[[w[IX(a,b)][1] for b in range(4)] for a in range(4)]
    ph=-dphi(x,j); ph1=5/(2*x*x) if j==7 else -fq((PH[j+1]-PH[j])/(ND[j+1]-ND[j])); r=(-phi(x,j)/2).exp()
    A=[[ph/2,1,0,0],[0,ph/2,0,0],[k[3],0,ph/2,0],[r*x*k[0],0,0,0]]
    sg=[M[0][1]+(ph*ph+ph1+k[0]**2)/2,M[1][1]+ph,M[2][1],M[3][1]]
    N=[[dM[a][b]+sum((A[q][a]*M[q][b]+M[a][q]*A[q][b] for q in range(4)),arb(0))-sg[a]*sg[b]*20/19 for b in range(4)] for a in range(4)]
    N[0][0]+=-(c-k[1]**2)/2-ph*(c*x-Q)/2+2*k[0]*k[2]-arb(3)/50; N[0][2]-=k[0]; N[2][0]-=k[0]
    return N
def piv(N):
    A=[r[:] for r in N]; o=[]
    for q in(3,2,1,0):
        d=A[q][q]; o.append(d)
        if not d>0: return o,False
        for a in range(q):
            for b in range(q): A[a][b]=A[a][b]-A[a][q]*A[q][b]/d
    return o,True
if __name__=='__main__':
    res=[];cnt=0;bad=0
    for pi,(sl,a,b,n,t,be) in enumerate(PC):
        if pi%int(sys.argv[1]): continue
        for sf in (a,b):
            B=Base(sl,arb(sf)/1024); Qe=arb(0); tq=arb(t)/64; loc=(9,)
            for e in range(38):
                K=[B.kd(e,m) for m in range(4)]; QI=(K[1]*K[1]).integral()*B.h[e]
                for q in range(6):
                    u=(arb(q)+arb(1)/2)/6; x=B.x[e]+B.h[e]*u; f=float(x.mid())
                    if f>=35: break
                    N=Nmat(n,tq,x,int(2*f),max(z for z in range(8) if ND[z]<=f),[p(u) for p in K],Qe+QI(u),B.c); cnt+=1
                    o,ok=piv(N); m=min(float(v.lower()) for v in o)
                    if not ok: bad+=1; print('BAD',sl,sf,f,[v.str(5) for v in o],flush=True)
                    if m<loc[0]: loc=(m,sl,sf,f,pi,[v.str(5) for v in o])
                Qe+=QI(arb(1))
            res.append(loc)
    res.sort(key=lambda r:r[0]); print('points',cnt,'bad',bad); print(*res[:8],sep='\n')
