"""own (midpoint, 400 bit) integration of W''''=-k^2 W''+(km+q/4)W'+(1/2-lamt)W in sigma from 32 with wsD; profile from the Lean polynomials (own.py); compared with adj_A.pkl"""
import sys,pickle; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'R_S1FINE/scripts')
import own; from own import *; from flint import arb_series
ctx.prec=400; N=70; ctx.cap=N
ws=[Fr(7672120421526703,2**55),Fr(-2183222378806619,2**50),Fr(6564310492207823,2**51),Fr(4495853612601463,2**51)]
lam=Fr(-576805778605229,2251799813685248); a0=Q(Fr(1,2)-lam)
def coef(s0):      # Taylor coefficients (mid) of k,m,q in s-s0
    if float(s0)<float(Sx)-1e-12 or s0==Sx:
        n=min(114,int((Sx-s0)*4)); 
        if s0==Sx-Fr(n,4) and n<115 and s0!=Sx-Fr(115,4): pass
        t0=8*(Sx-s0)-(2*n+1); g=arb_poly([Q(t0),-8]); return [[z.mid() for z in (POL[n][j](g)).coeffs()] for j in (0,1,3)]
    s=arb_series([Q(s0),1],N); mu=((s/4).log()/3).exp(); e=(-(3*mu*mu*mu*mu-3*(arb(15)/8)**4)).exp(); t=1/(3*mu*mu*mu*mu); r=[]
    for a in AN:
        v=arb_series([0],N)
        for c in reversed(a): v=v*t+Q(c)
        r.append(v*EPS.mid())
    g=arb(15)/8; return [[z.mid() for z in (g/mu*r[0]*e).coeffs()],[z.mid() for z in (g*r[1]*e).coeffs()],[Q(s0),arb(1)]]
def ser_(d,s0):
    k,m,q=[arb_poly(c) for c in coef(s0)]; kk=(k*k); km=k*m+q*(arb(1)/4); kk=[kk[i] for i in range(N)]; km=[km[i] for i in range(N)]
    w=[d[0],d[1],d[2]/2,d[3]/6]
    for i in range(N-4):
        r=a0*w[i]
        for l in range(i+1): r+=km[l]*(i-l+1)*w[i-l+1]-kk[l]*(i-l+2)*(i-l+1)*w[i-l+2]
        w.append((r/((i+1)*(i+2)*(i+3)*(i+4))).mid())
    return arb_poly(w)
def jet(p,h):
    o=[]; 
    for j in range(4): o.append(p(h).mid()); p=p.derivative()
    return o
# centres: every point used stays inside one polynomial piece (steps 1/16 between Sx - i/16)
bp=[Fr(32)]
while bp[-1]-Fr(1,16)>Sx: bp.append(bp[-1]-Fr(1,16))
z=Sx
while z>-3+Fr(1,2): 
    bp.append(z); z-=Fr(1,16)
d=[Q(w) for w in ws]; A=pickle.load(open(T+'S1FINE/data/adj_A.pkl','rb')); sg=SIGm; r0=None; x0=32-own.SIG; r0=((-(((1+x0*x0).log()*2/3).exp())/4).exp()).mid()
miss=0; mx=0; mr=0; n=0; first=[]; dist=0
for a,b in zip(bp,bp[1:]):
    p=ser_(d,a)
    for i in range(548):
        s=Fr(i,16)+sg
        if b<=s<a or (s<b and b==bp[-1]):
            j=jet(p,Q(s-a)); f=1
            for l in range(4):
                v=j[l]*r0/f; f*=l+1; B=arb(*A['pieces'][i][l]); n+=1; df=abs(v-B.mid()); mr=max(mr,float(B.rad())); mx=max(mx,float(df)); dist=max(dist,float(df/B.rad()))
                if not B.contains(v): miss+=1; first.append((i,l,float(df),float(B.rad())))
            if i<4: print('x',i/16,'W coeff diff',[float(abs(j[l]*r0/[1,1,2,6][l]-arb(*A['pieces'][i][l]).mid())) for l in range(4)],'ball',[float(A['pieces'][i][l][1]) for l in range(4)])
    d=jet(p,Q(b-a))
print('W: values',n,'outside',miss,first[:5],'max |diff|',mx,'max ball radius',mr,'max diff/radius',dist)
