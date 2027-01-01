"""Own float (non-rigorous, 300-bit) evaluation of Redux2.Nl0Num and the f3 clauses, from the Lean text. usage: nl0own.py lin|gam|rem|f3"""
import sys; exec(open('lib.py').read())
import math,flint; from flint import arb,arb_series,ctx
ctx.prec=320; ctx.cap=40
mid=lambda a:arb(arb(a).mid()); q=lambda s:arb(Fr(s).numerator)/Fr(s).denominator
ST=arb(Sx)-(229+arb(T0)/arb(2)**80)/8; X0_,X1_=29-ST,32-ST
def se(c,n): return arb_series([mid(z) for z in c],n)
POLX=[[[arb((A[j][i] if i<len(A[j]) else 0)+(C[j][i] if i<len(C[j]) else 0))/(2*arb(B)) for i in range(max(len(A[j]),len(C[j])))] for j in range(4)] for A,C in zip(PM,PP)]
def horner(c,t,n):
    r=se([0],n)
    for z in c[::-1]: r=r*t+z
    return se(list(r)[:n]+[arb(0)]*(n-len(list(r)[:n])),n)
def xs(x,n): return se([arb(x),1]+[0]*(n-2),n) if n>1 else se([arb(x)],1)
def prof(x,n):
    x=arb(x); s=x+ST; i=max(0,min(len(POLX)-1,int(float((arb(Sx)-s)*4)))); t=8*(arb(Sx)-s)-(2*i+1); T=se([t,-8]+[0]*(n-2),n) if n>1 else se([t],1); return [horner(POLX[i][j],T,n) for j in range(4)]
# tail sigma > Sx: Taylor steps of k'=m, m'=p/4, p'=-kq, q'=1+kp from the end values of piece 0
TL=[]
def _tay(y,N=40):
    k,m,p,q_=[[mid(v)] for v in y]
    for n in range(N-1):
        kq=sum((k[j]*q_[n-j] for j in range(n+1)),arb(0)); kp=sum((k[j]*p[n-j] for j in range(n+1)),arb(0)); nk,nm,np_,nq=m[n],p[n]/4,-kq,kp+(1 if n==0 else 0)
        for l,v in zip((k,m,p,q_),(nk,nm,np_,nq)): l.append(mid(v/(n+1)))
    return [k,m,p,q_]
_y=[sum(((-1)**i*c for i,c in enumerate(POLX[0][j])),arb(0)) for j in range(4)]
for _i in range(30): _t=_tay(_y); TL.append(_t); _y=[sum((c*(arb(1)/4)**i for i,c in enumerate(l)),arb(0)) for l in _t]
prof0=prof
def prof(x,n):
    d=arb(x)+ST-arb(Sx)
    if not bool(d>0): return prof0(x,n)
    i=min(29,int(float(d)*4)); d=d-arb(i)/4; return [se([sum((c[i_]*math.comb(i_,j)*d**(i_-j) for i_ in range(j,len(c))),arb(0)) for j in range(n)],n) for c in TL[i]]
KI=[[arb(0)]+[c/(8*(i+1)) for i,c in enumerate(P[0])] for P in POLX]
ev=lambda c,t:sum((z*t**i for i,z in enumerate(c)),arb(0)); TOT=[mid(ev(c,arb(1))-ev(c,arb(-1))) for c in KI]
NL=int(float((arb(Sx)-ST)*4)); TT=8*(arb(Sx)-ST)-(2*NL+1)
def thser(x,n):
    x=arb(x); s=x+ST; i=max(0,min(NL,int(float((arb(Sx)-s)*4)))); t=8*(arb(Sx)-s)-(2*i+1)
    
    if bool(s>arb(Sx)):  # theta = theta(Sx)+ int k (tiny)
        d=s-arb(Sx); n0=min(29,int(float(d)*4)); I=sum((sum((c*(arb(1)/4)**(i_+1)/(i_+1) for i_,c in enumerate(TL[u][0])),arb(0)) for u in range(n0)),arb(0)); e=d-arb(n0)/4; I+=sum((c*e**(i_+1)/(i_+1) for i_,c in enumerate(TL[n0][0])),arb(0))
        b=ev(KI[NL],TT)-ev(KI[NL],arb(-1))+sum(TOT[0:NL],arb(0))+I; k_=list(prof(x,n)[0]); return se([b-arb.pi()/2]+[k_[j]/(j+1) for j in range(n-1)],n)
    b=ev(KI[NL],TT)-(ev(KI[NL],t) if i==NL else ev(KI[NL],arb(-1)))
    if i<NL: b+=sum(TOT[i+1:NL],arb(0))+ev(KI[i],arb(1))-ev(KI[i],t)
    k_=list(prof(x,n)[0]); return se([b-arb.pi()/2]+[k_[j]/(j+1) for j in range(n-1)],n)
def slow(F,x,n):   # float jets are enough (psi3,h2 to 1e-12)
    return [float(F(float(x),d)[0]) for d in range(n)]
S7c=[0,0,0,0,35,-84,70,-20]
def chis(x,n):
    t=(32-(arb(x)+ST))/3; 
    if bool(t<0): return se([0]*n,n)
    if bool(t>1): return se([1]+[0]*(n-1),n)
    return horner([arb(z) for z in S7c],se([t,-arb(1)/3]+[0]*(n-2),n) if n>1 else se([t],1),n)
def rhos(x,n): X=xs(x,n); return (-(((1+X*X).log()*q('2/3')).exp()/4)).exp()
# adjoint profile: W''''=c0 W+(km+q/4)W'-k^2W'' , backward from xChi1 (Taylor steps, all balls replaced by midpoints)
WSD=[arb(7672120421526703)/2**55,-arb(2183222378806619)/2**50,arb(6564310492207823)/2**51,arb(4495853612601463)/2**51]
LT=Fr(re.search(r'def slowLAMT : ℝ := (.*)',sd)[1].replace(' ','').replace(':ℝ','').strip('()')) if False else None
m_=re.search(r'def slowLAMT[^\n]*:=\s*(.*)',sd)[1]; a_=re.findall(r'-?\d+',m_); LT=arb(int(a_[0]))/(int(a_[1]) if len(a_)>1 else 1); assert abs(float(LT)-LAMT)<1e-15,(m_)
def wtay(x,y,N):
    k,m,p,qq=prof(x,N); a=list(k*m+qq/4); b=list(k*k); a+= [arb(0)]*(N-len(a)); b+=[arb(0)]*(N-len(b)); w=[y[0],y[1],y[2]/2,y[3]/6]; c0=q('1/2')-LT
    for n in range(N-4):
        z=c0*w[n]+sum((a[j]*(n-j+1)*w[n-j+1]-b[j]*(n-j+2)*(n-j+1)*w[n-j+2] for j in range(n+1)),arb(0)); w.append(mid(z/((n+4)*(n+3)*(n+2)*(n+1))))
    return w
GRID=[]; 
def _w():
    x=mid(X1_); r=rhos(x,1)[0]; y=[mid(r*z) for z in WSD]; br=sorted([float(arb(Sx)-ST-arb(i)/4) for i in range(len(POLX)) ]+[0.]); 
    # piece ends exactly: x = Sx-ST-i/4
    ends=[mid(arb(Sx)-ST-arb(i)/4) for i in range(200)]
    while bool(x>0):
        e=max([z for z in ends if bool(z<x-arb(10)**-20)]+[arb(0)],key=float); h=arb(Fr(1,8).numerator)/8; e2=e if bool(x-e<=h) else mid(x-h)
        xm=mid((x+e2)/2)      # expand at x inside the piece (use one sided polynomial of the left piece)
        w=wtay2(x,e2,y); GRID.append((x,e2,y,w)); d=e2-x; y=[mid(sum((w[i]*fa(i)/fa(i-j)*d**(i-j) for i in range(j,len(w))),arb(0))) for j in range(4)]; x=e2
    GRID.append((x,x,y,None))
def wtay2(x,e,y):
    # profile of the piece containing (e,x): evaluate polynomial of that piece at x
    global prof; n=40; s=(x+e)/2+ST; i=max(0,int(float((arb(Sx)-s)*4))); t=8*(arb(Sx)-x-ST)-(2*i+1); T=se([t,-8]+[0]*(n-2),n); P=[horner(POLX[i][j],T,n) for j in range(4)] if bool(s<arb(Sx)) else prof(x if bool(x+ST>arb(Sx)) else x,n); old=prof; prof=lambda *_:P
    try: return wtay(x,y,n)
    finally: prof=old
_w(); W0=GRID[-1][2]; print('W at 0',[float(z) for z in W0],'F(0)',float(W0[0]/rhos(0,1)[0]),file=sys.stderr)
def Wser(x,n):
    x=arb(x)
    for (a,b,y,w) in GRID[:-1]:
        if bool(x>=b) and bool(x<=a): break
    d=x-a; return se([sum((w[i]*math.comb(i,j)*d**(i-j) for i in range(j,len(w))),arb(0)) for j in range(n)],n)
import math
F0=Wser(arb(0),5)/rhos(0,5); dF0=F0[1]; d3F0=F0[3]*6
T0d=arb(2884857583980813)/281474976710656; cF=(8-ST)/T0d; LF=4*cF; aO=cF*dF0; bO=cF**3*d3F0+cF*dF0*24/16
def f3s(x,n):
    r=chis(x,n)*(Wser(x,n)/rhos(x,n))
    if bool(arb(x)<LF):
        u=xs(x,n)/LF; z=(1-u*u)**4; r=r-aO*(4*u*z)-bO*(u*u*u*z*32/3)
    return r
psi2s=lambda x,n:-(thser(x,n).sin())
def fs(x,n): P=prof(x,n); c=chis(x,n); return [c*P[2],c*psi2s(x,n),f3s(x,n)]
def quad(a,b,N): X,Wt=gl(float(a),float(b),N,tuple(sorted({0.,float(LF),float(X0_),*BR}))); return X,Wt
def gram():
    X,Wt=quad(0,X1_,160); V=[]
    for x in X:
        f=[float(z[0]) for z in fs(x,1)]; r=float(rhos(x,1)[0]); c=float(chis(x,1)[0]); V.append(f+[r,c])
    V=np.array(V); P=psi3(X,0); return X,Wt,V,P
if __name__=='__main__' or True:
    X,Wt,V,P3=gram()
