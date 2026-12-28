"""profile file from the refined Lean tube (out/fine_cert.json (written by gen_lean.py with the numbers of S1Fine/Data.lean): PM, PP, d0, per-piece radii, tip) and, for sigma>=Sx, from the ansatz tube TailSet with eps = em+(d0+-dd)(ep-em).
argv: fine.json   writes data/prof_A.pkl"""
import sys,os,json,pickle; D_=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D_); G=json.load(open(sys.argv[1])); FAC=arb_f=sys.argv[2] if len(sys.argv)>2 else '1'; sys.argv=sys.argv[:1]+['700','100']
import prof; from prof import *
from fractions import Fraction as Fr
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'S1EX/scripts'); import tailgate
c=json.load(open(T+'S1EX_L/out/cert_trunc.json')); q_=lambda z:arb(fmpq(z.numerator,z.denominator)); ctx.prec=700
d0=Fr(G['D0'],2**G['KD']); dd=Fr(int(G['dd'][0]),int(G['dd'][1])); dt=Fr(int(G['dt'][0]),int(G['dt'][1])); T0=Fr(G['T0'],2**80); em,ep=[Fr(int(c[k][0]),int(c[k][1])) for k in ('em','ep')]
P=[[[(1-d0)*x+d0*y for x,y in zip(a+[0]*(23-len(a)),p+[0]*(23-len(p)))] for a,p in zip(u,v)] for u,v in zip(c['Pm'],c['Pp'])]; P=[[[q_(z/2**150) for z in L] for L in w] for w in P]
E=[[(q_(Fr(z,2**150))*arb(FAC)).upper() for z in r] for r in G['rad']]
Sx=arb(fmpq(3375,128)); SG=q_(Fr(3375,128)-Fr(229,8)-T0/8)+arb(0,(q_(dt/8)*arb(FAC)).upper()); print('sigma_tip',SG.str(30))
eps=q_(em+d0*(ep-em))+arb(0,(q_(dd*(ep-em))*arb(FAC)).upper()); A=tailgate.ans(22); zt,al,vr=[q_(Fr(a,10**n)) for a,n in ((809411,44),(64753,44),(92013,38))]
def poly(n,t):
    r=[]
    for j in range(4):
        v=arb(0)
        for x in reversed(P[n][j]): v=v*t+x
        r.append(v+arb(0,E[n][j]))
    return r
def state(x): return state_s(arb(x)+SG)
def state_s(s):
    if bool(s<=Sx): n=int(float(((Sx-s)*4).mid())); return poly(n,8*(Sx-s)-(2*n+1))
    assert bool(s>=Sx); mu=(s/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); t=1/(3*mu**4); rh=(arb(15)/8/mu)**16; dv=arb(0,((al+2*zt)*rh*arb(FAC)).upper())
    N=[eps*sum(q_(Fr(a[j]))*t**n for n,a in enumerate(A))+dv for j in range(3)]; g=arb(15)/8
    return [g/mu*N[0]*e,g*N[1]*e,4*mu*g*N[2]*e,s+arb(0,(vr*e*e).upper())]
if __name__=='__main__':
    keep=[]; keep2=[]
    for i in range(1280):
        u=state(fmpq(i,16))
        if i==0: v=poly(114,q_(T0)+arb(0,(q_(dt)*arb(FAC)).upper())); assert v[1].contains(0) and v[3].contains(0); u=[v[0],arb(0),v[2],arb(0)]; print('k0',u[0].str(30),'p0',u[2].str(30))
        cc,u1,_=step(u,[],H,100); keep.append(cc); keep2.append(step(u,[],H,40)[0])
        if i%160==0: print(i/16,[float(z.rad()) for z in u],flush=True)
    hs=[]      # the same profile on the sigma grid s_n=32-(552-n)/16, n<552 (exact nodes: no error of sigma_tip); -2.5<=s
    for n in range(8,552): hs.append((n,step(state_s(arb(32)-arb(fmpq(552-n,16))),[],H,100)[0]) if 32-(552-n)/16>=-2.25 else (n,None))
    h=arb(H); th=arb(0)
    for cc in keep:
        s=arb(0)
        for j in range(len(cc[0])-1,-1,-1): s=(s+cc[0][j]/(j+1))*h
        th+=s
    mu=((80+SG)/4).root(3); th+=arb(0,(q_(Fr(156407,10**22))*(-(3*mu**4-3*(arb(15)/8)**4)).exp()).upper())
    st=lambda x:(x.mid().str(110,radius=False),float(x.rad().upper())*(1+1e-10)+1e-300+float(abs(x).upper())*1e-108)
    SP={n:[[st(x) for x in c_] for c_ in cc] for n,cc in hs if cc}; obj=dict(spieces=SP,k0=st(keep[0][0][0]),p0=st(keep[0][2][0]),sig=st(SG),thinf=st(th),H=(1,16),X=80,NT=100,pieces=[[[st(x) for x in c_] for c_ in cc] for cc in keep]); pickle.dump(obj,open(D_+'/../data/prof_As.pkl','wb')); st2=lambda x:(x.mid().str(70,radius=False),float(x.rad().upper())*(1+1e-10)+1e-300+float(abs(x).upper())*1e-68); obj2={k:v for k,v in obj.items() if k!='spieces'}; obj2.update(NT=40,pieces=[[[st2(x) for x in c_] for c_ in cc] for cc in keep2]); pickle.dump(obj2,open(D_+'/../data/prof_A.pkl','wb')); print('thinf',th.str(30),'saved')
    o=pickle.load(open(T+'S1LINK/data/prof_sf1.pkl','rb')); A=lambda t:arb(*t); print('refined chain.py values inside:',SG.overlaps(A(o['sig'])),A(obj['k0']).contains(A(o['k0'])),A(obj['p0']).contains(A(o['p0'])),th.contains(A(o['thinf'])),all(A(st(keep[i][j][0])).contains(A(o['pieces'][i][j][0])) for i in range(1280) for j in range(4)))
