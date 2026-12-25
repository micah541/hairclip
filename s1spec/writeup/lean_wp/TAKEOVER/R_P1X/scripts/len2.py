"""[arb] own int m over stored slabs (Gauss-free: exact Chebyshev algebra through products per mode) against the old certified Lint, and centre-checkpoint distances"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/scripts')
from own import *; import json
from flint import arb_poly
ctx.prec=300; CK='/home/claude/s1spec/step4/t3/p1/ckpt/'
def ck(i):
    j=json.load(open(CK+f'slab_{i:05d}.json')); g=lambda q:arb(int(q[0]))*two(q[1])+arb(0,1)*(arb(int(q[2]))*two(q[3]) if int(q[2]) else 0); return [arb(int(m))*two(int(e)) for m,e in j['xbar']],g(j['L']),(g(j['Lint']) if j['Lint'] else None),j['history'][i-1]['h'] if i else 0
for i in (47,48,95):
    h,C=loadC(i); K=len(C)-1; M=len(C[0]); a,La,_,_=ck(i); b,Lb,Li,hh=ck(i+1); print('h centre',repr(h),'history',repr(hh),'rel diff %.2e'%(h/hh-1))
    # monomial coefficients of each mode in s, square, integrate
    T=[arb_poly([1]),arb_poly([0,1])]
    for k in range(2,K+1): T.append(2*arb_poly([0,1])*T[-1]-T[-2])
    tot=arb(0)
    for n in range(M):
        p=sum((T[k]*C[k][n] for k in range(K+1)),arb_poly([0])); q=(p*p).coeffs(); tot+=arb(n+1)**4*sum((2*q[e]/(e+1) for e in range(0,len(q),2)),arb(0))
    I=tot/2*arb(h)/2
    d=lambda s,x,p:(arb.pi()/2*sum(((sum((C[k][n]*(s**k) for k in range(K+1)),arb(0))-(x[n] if n<len(x) else 0))**2*arb(n+1)**(2*p) for n in range(M)),arb(0))).sqrt()
    print(i,'own int m',I.str(25),'old Lint',Li.str(25),'own-old mid %.3e'%float((I-Li).mid()),'old rad %.2e'%float(Li.rad()),'consistent',I.overlaps(Li),'log(La/Lb)-Lint %.2e'%float(((La/Lb).log()-Li).mid()),'| start dist L2 %.2e, w-dist %.2e | end dist %.2e %.2e'%tuple(float(z.mid()) for z in (d(-1,a,0),d(-1,a,2),d(1,b,0),d(1,b,2))))
