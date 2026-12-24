"""second transcription of Hairclip/ThetaL/Defs.lean (matrix products, table parsed from Table.lean) against theta_cells.Nent, at points (consistency check
of the program, not a certificate); also: Nmat symmetric."""
import sys,re,ast,os; HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,HERE+'/scripts'); sys.dont_write_bytecode=True
src=open(HERE+'/scripts/theta_cells.py').read().split('selftest(); t0=')[0].replace("os.path.abspath(__file__)","%r"%(HERE+'/scripts/theta_cells.py')); sys.argv=['x','chk']; exec(src)
s=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/ThetaL/Table.lean').read()
g=lambda n:ast.literal_eval(re.search(r'def %s : [^=]*:= (\[.*?\]\s*)\n\n'%n,s,re.S).group(1))
LY=sum((g(n) for n in re.search(r'def thY : [^=]*:= (.*)\n',s).group(1).split(' ++ ')),[]); LC=[g(n) for n in re.search(r'def thC : [^=]*:= \[(.*)\]\n',s).group(1).split(', ')]
qY=lambda n,e:Q(Fr(LY[n][e],2**30)); qC=lambda n,e,j:Q(Fr(LC[n][e][j],2**30)); eIx=lambda i,j:max(i,j)*(max(i,j)+1)//2+min(i,j)
def pI(n,e,t): return qC(n,e,0)+t*(qC(n,e,1)+t*(qC(n,e,2)+t*(qC(n,e,3)+t*qC(n,e,4))))
def dpI(n,e,t): return qC(n,e,1)+t*(2*qC(n,e,2)+t*(3*qC(n,e,3)+t*(4*qC(n,e,4))))
def w(n,e,x): t=2*x-n; return (1-t)*qY(n,e)+t*qY(n+1,e)+t*(1-t)*pI(n,e,t)
def dw(n,e,x): t=2*x-n; return 2*(qY(n+1,e)-qY(n,e)+(1-2*t)*pI(n,e,t)+t*(1-t)*dpI(n,e,t))
def Nmat(n,x):
    X=ser(x,3); v=lambda f:f(X)[0]; h=v(dphi); h2_=D_(dphi)(X)[0]; r=(-(phi(x)/2)).exp(); K,M,P_,Q_=v(k),v(m),v(p),v(q)
    W=arb_mat([[w(n,eIx(i,j),x) for j in range(5)] for i in range(5)]); dW=arb_mat([[dw(n,eIx(i,j),x) for j in range(5)] for i in range(5)])
    A=arb_mat([[-(h/2),1,0,0,0],[0,-(h/2),0,0,0],[r*v(f1),0,0,0,0],[r*v(f2),0,0,0,0],[r*v(f3n),0,0,0,0]]); l=(5*K*M+Q_/4)/2; c0=arb(1)/4-3*M*M-K*P_
    qq=arb_mat(5,5); qq[0,0]=-(c0+Q(Fr(1,32))); qq[0,1]=qq[1,0]=l
    sg=[W[1,0]+(h*h-h2_+K*K)/2,W[1,1]-h,W[1,2],W[1,3],W[1,4]]
    return dW+(A.transpose()*W+W*A)+qq-arb_mat([[sg[i]*sg[j] for j in range(5)] for i in range(5)])*Q(Fr(9,8))
mx=arb(0); c=0
for i in range(1,343,2):
    x=Q(Fr(i,10)); n=int(i/5); A=Nmat(n,x); B=[z[0] for z in Nent(n,ser(x,2))]
    for i_ in range(5):
        for j in range(5): d=A[i_,j]-B[eIx(i_,j)]; assert d.contains(0) and d.rad()<1e-30,(x,i_,j,d); mx=mx.max(abs(d).upper()); c+=1
print('Defs.lean transcription = theta_cells.Nent at',c,'entries; max |difference| <=',mx.str(3))
