"""RB witnesses: rational AM-GM parameter t, Lagrange multiplier lam, square shift r for the two tight rows
(sI1, sI2) of the ramp-box feed at SA.peak, checked exactly with Fraction. Diagnostic optimisation in mpmath."""
from fractions import Fraction as F
import mpmath as mp, json, sys
mp.mp.dps = 40
D = lambda s: F(s)
P = D("5.3085e-8"); muL = F(2,25); epsI = F(3,100000)
KW = D("2323000.0000000005"); PSI1W = D("1.3050000000000002"); C1W = D("0.8477000000000001")
wR1 = D("0.001160564936278624"); wR2 = D("0.015459208322197328")
R2 = P*P/muL
def lam_of(a,b,d,eps):
    # max of a x^2 + b x y + d y^2 on x^2+eps y^2 = 1 : eigen of [[a,b/2],[b/2,d]] wrt diag(1,eps)
    a,b,d,eps = [mp.mpf(z.numerator)/z.denominator if isinstance(z,F) else mp.mpf(z) for z in (a,b,d,eps)]
    # det [[a-l, b/2],[b/2, d - l eps]] = 0 -> eps l^2 - (a eps + d) l + (a d - b^2/4) = 0
    A=eps; B=-(a*eps+d); C=a*d-b*b/4
    return (-B+mp.sqrt(B*B-4*A*C))/(2*A)
def row1(t): return (KW*(PSI1W+1/t+t*C1W), KW*t, F(0))
def row2(t): return (KW*(PSI1W+t)*C1W, KW*(PSI1W+t), KW/t)
def opt(row):
    f=lambda lt: lam_of(*row(F(mp.nstr(mp.e**lt,30))),epsI)
    lt=mp.findroot(lambda z: mp.diff(f,z), 0.0) if False else None
    best=None
    for k in range(-400,401):
        lt=k/40.0; v=f(lt)
        if best is None or v<best[0]: best=(v,lt)
    lo,hi=best[1]-0.05,best[1]+0.05
    for _ in range(80):
        m1=lo+(hi-lo)/3; m2=hi-(hi-lo)/3
        if f(m1)<f(m2): hi=m2
        else: lo=m1
    return mp.e**((lo+hi)/2), f((lo+hi)/2)
out={}
for name,row,T in (("sI1",row1,D("1.16045e-3")),("sI2",row2,D("1.5458e-2"))):
    t,lam=opt(row)
    tq=F(mp.nstr(t,8)); a,b,d=row(tq)
    lamf=lam_of(a,b,d,epsI)
    lq=F(mp.nstr(lamf*(1+mp.mpf('1e-6')),10))
    # PSD: lq(x^2+eps y^2) - (a x^2 + b x y + d y^2) = (lq-a)(x - r y)^2 + c y^2, r=b/(2(lq-a))
    r=F(mp.nstr(mp.mpf(b.numerator)/b.denominator/(2*(mp.mpf(lq.numerator)/lq.denominator-mp.mpf(a.numerator)/a.denominator)),10))
    c=lq*epsI-d-(lq-a)*r*r + 0  # coefficient of y^2 after: (lq-a)(x-ry)^2 = (lq-a)x^2 -2(lq-a) r x y + (lq-a) r^2 y^2
    cross = b-2*(lq-a)*r   # leftover cross coefficient -> must vanish or be handled; we require exact r = b/(2(lq-a))
    r=b/(2*(lq-a)); c=lq*epsI-d-(lq-a)*r*r
    ok=(lq>a) and (c>=0) and (lq*R2 <= T*T) and T<wR1*(1-F(1,10**12)) if name=="sI1" else (lq>a) and (c>=0) and (lq*R2<=T*T)
    true=mp.sqrt(lamf*mp.mpf(R2.numerator)/R2.denominator)
    out[name]=dict(t=str(tq),lam=str(lq),r=str(r),c=float(c),bound=float(mp.sqrt(mp.mpf((lq*R2).numerator)/(lq*R2).denominator)),true=float(true),T=str(T),ok=bool(ok),
                   room_T=float(1-mp.sqrt(mp.mpf((lq*R2).numerator)/(lq*R2).denominator)/mp.mpf(T.numerator)/T.denominator))
print(json.dumps(out,indent=1))
