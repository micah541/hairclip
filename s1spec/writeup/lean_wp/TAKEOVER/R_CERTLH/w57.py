from mpmath import mp, mpf, quad, log, exp
mp.dps=40
def S(t):
    t=min(max(t,0),1); return t**4*(35-84*t+70*t**2-20*t**3)
def dphi(x): return x/3*(1+x*x)**(-mpf(1)/3)
def dpsi(x):
    s=S((x-mpf('30.25'))/8); return (1-s)*4*x/(1+x*x)+s*dphi(x)
psi57 = 2*log(1+mpf('30.25')**2) + quad(dpsi,[mpf('30.25'),mpf('38.25')]) + ((1+mpf(57)**2)**(mpf(2)/3)-(1+mpf('38.25')**2)**(mpf(2)/3))/4
W=exp(-psi57); print('W57',mp.nstr(W,15),'room rel',mp.nstr(mpf('1.3403048e-18')/W-1,5))
# monotone? check dpsi>0 on [57,60]
print(min(dpsi(mpf(57)+k*mpf(3)/100) for k in range(101)))
