"""[exact] pre-check of the tail barrier inequalities (LOG.md section 3). python3 -I tools/pre.py"""
import json,os,sys
from fractions import Fraction as F
from math import isqrt
D=os.path.dirname(os.path.abspath(__file__))+'/../../S1EX'; c=json.load(open(D+'/out/cert_mu15_8.json'))
def ansatz(N):
    A=[(F(1),F(-1),F(1))]
    for n in range(N):
        a=A[-1]; b=[(F(j,4)-n-F(1,4))*a[j] for j in range(3)]; assert b[0]-b[1]+b[2]==0
        w=[F(j,4)-n-F(5,4) for j in range(3)]; t=(w[1]*b[0]-w[2]*(b[1]-b[0]))/sum(w); A.append((t,b[0]-t,b[1]-b[0]+t))
    return A
N=22; A=ansatz(N); fr=lambda k:F(int(c[k][0]),int(c[k][1])); em,ep,z0,vr0=map(fr,('em','ep','zeta','varrho'))
m0=F(15,8); s0=3*m0**4; t0=1/s0; S=4*m0**3; sc=[F(1),m0,4*m0*m0]
# residual vector r_j t^23: -t^2 Y0' = Y0+Y1+tY0/4 + r0 t^23 ; -t^2Y1'=Y1+Y2 + r1..; -t^2Y2' = Y2 - tY2/4 - Y0 + r2..
co=lambda j,k: A[k][j] if 0<=k<=N else F(0)
r=[]
for j in range(3):
    for k in range(N+3):
        lhs=-(k-1)*co(j,k-1) if k>=1 else F(0)
        rhs=[co(0,k)+co(1,k)+co(0,k-1)/4, co(1,k)+co(2,k), co(2,k)-co(2,k-1)/4-co(0,k)][j]
        if k!=N+1: assert lhs==rhs,(j,k)
        else: r.append(lhs-rhs)
assert r[0]-r[1]+r[2]==0
B=F(isqrt(int(sum(x*x for x in r)))+1); print('residual',list(map(float,r)),'B',float(B))
Yb=max(sum(abs(A[k][j])*t0**k for k in range(N+1)) for j in range(3))
Y=[sum(A[k][j]*t0**k for k in range(N+1)) for j in range(3)]
n=4; up=lambda x,d:F(-((-x.numerator*10**d)//x.denominator),10**d)
eb=up(ep,40)
def run(z,al,vr,H):
    k0=vr*H*F(3,4)*m0
    # V: 3/2 z + n t z > t*( (3.48 z+3.4642 al)/24 + k0/3 + e B t0^22 2.4495/6 )
    br=(F(348,100)*z+F(34642,10000)*al)/24+k0/3+eb*B*t0**22*F(24495,60000)
    c1=t0*(br-n*z)/(F(3,2)*z)
    c2=(F(34642,40000)*z+k0)/(3*n*al)
    c3=2*m0*H*H/vr
    c4=(eb*Yb+al+2*z)/H
    return c1,c2,c3,c4
z=up(F(93,100)*z0,44); al=up(z*F(8,100),44); H=up((eb*Yb+al+2*z)*F(1001,1000),22); vr=up(2*m0*H*H*F(1003,1000),38)
print('z',float(z),'cert z',float(z0),'al',float(al),'H',float(H),'vr',float(vr),'cert',float(vr0))
print('lhs/rhs',list(map(float,run(z,al,vr,H))))
b=2**150; ev=lambda L:sum(x*(-1)**k for k,x in enumerate(L))
for nm,P,E,e,w in (('m','Pm','Em',em,0),('p','Pp','Ep',ep,0),('w','Pm','Ew',em,1)):
    st=[F(ev(x),b) for x in c[P][0]]
    need=[abs(st[j]-e*Y[j]*sc[j])+(al+2*z)*sc[j]+(abs(Y[j])*sc[j]*(ep-em) if w else 0) for j in range(3)]+[abs(st[3]-S)+vr]
    print(nm,[float(need[j]*b/c[E][j]) for j in range(4)]); assert all(need[j]*b<=c[E][j] for j in range(4))
print('lits z=%s al=%s H=%s vr=%s eb=%s B=%s'%(z,al,H,vr,eb,B)); print('Y bound',float(Yb),list(map(float,Y)))
print('max bits coef', max(max(x.numerator.bit_length(),x.denominator.bit_length()) for a in A for x in a), 'den lcm', __import__('math').lcm(*[x.denominator for a in A for x in a]).bit_length())
