"""Independent high-precision S1 profile (no project code used).  Unknowns (D,k0); ODE k'=m, m'=p/4, p'=-kq, q'=1+kp, th'=k.
Taylor steps in arb midpoint arithmetic at 600 bits (rounding only; truncation order 70, step 1/4). Shooting: k(X)=m(X)=0, X up to 78."""
from flint import arb, ctx, fmpq
import pickle, sys
ctx.prec = 600
N = 70; H = fmpq(1, 4)
def mid(x): return x.mid()
def coeffs(st, n=N):
    k=[st[0]]; m=[st[1]]; p=[st[2]]; q=[st[3]]; th=[st[4]]
    for i in range(n):
        kq=sum((k[j]*q[i-j] for j in range(i+1)), arb(0)); kp=sum((k[j]*p[i-j] for j in range(i+1)), arb(0))
        d=i+1
        k.append(mid(m[i]/d)); m.append(mid(p[i]/(4*d))); p.append(mid(-kq/d)); q.append(mid((kp+(1 if i==0 else 0))/d)); th.append(mid(k[i]/d))
    return k,m,p,q,th
def ev(c,h):
    r=arb(0)
    for a in reversed(c): r=r*h+a
    return mid(r)
def start(D,k0): return [k0,arb(0),-D,arb(0),-arb.pi()/2]
def run(D,k0,X,keep=False):
    st=start(D,k0); out=[]; x=fmpq(0)
    while x<X:
        c=coeffs(st)
        if keep: out.append(c)
        st=[ev(a,arb(H)) for a in c]; x+=H
    return (st,out) if keep else st
if __name__=="__main__":
    D=arb("2.500806277"); k0=arb("1.539820638"); e=arb(2)**-250
    for X in (12,14,16,18,20,24,28,34,40,48,56,64,72,78):
        for it in range(8):
            f=run(D,k0,X); a=run(D+e,k0,X); b=run(D,k0+e,X)
            A=(a[0]-f[0])/e; B=(b[0]-f[0])/e; C=(a[1]-f[1])/e; E=(b[1]-f[1])/e; det=A*E-B*C
            dD=mid((f[0]*E-B*f[1])/det); dk=mid((A*f[1]-C*f[0])/det)
            D=mid(D-dD); k0=mid(k0-dk); s=float(abs(dD)+abs(dk))
            if s<1e-70: break
        print(X,it,s,D.str(35,radius=False),k0.str(35,radius=False),flush=True)
    st,out=run(D,k0,64,True)
    pickle.dump({'D':D.str(150,radius=False),'k0':k0.str(150,radius=False),'segs':[[[a.str(120,radius=False) for a in c] for c in seg] for seg in out]},open(sys.argv[1],'wb'))
    print('k,m at 64',st[0].str(10),st[1].str(10))
