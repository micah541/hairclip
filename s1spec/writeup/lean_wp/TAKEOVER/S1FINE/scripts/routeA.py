"""Route A test profile: at every node x=i/16 the state is the exported Lean tube (115 polynomials +- Ew4, sigma=x+sigmaTip, sigmaTip +-4e-13);
beyond Sx only the exported bounds |k|<=HH en etc. Taylor coefficients from (Sys).  writes data/prof_A.pkl.  argv[1]: factor on the radii (1 = as exported)"""
import sys,os,pickle; D_=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D_)
fac=sys.argv[1] if len(sys.argv)>1 else '1'; sys.argv=sys.argv[:1]+['400','40']
import prof; from prof import *
import s1facts; q_=lambda z:arb(fmpq(z.numerator,z.denominator)); F=s1facts.facts(); P,E=s1facts.tube(); fac=arb(fac)
SG=arb(q_(F['sig'][0]).mid(),(q_(F['sig'][1])*fac).upper()); Sx,HH,vr=[q_(F[n]) for n in ('Sx','HH','vr')]; E=[(q_(e)*fac).upper() for e in E]
if fac<1:       # for the accuracy study only: centre = refined values, not certified as a tube
    o=pickle.load(open(D_+'/../data/prof_sf1.pkl','rb')); SG=arb(arb(o['sig'][0]).mid(),(q_(F['sig'][1])*fac).upper())
def state(x):
    s=arb(x)+SG
    if bool(s<=Sx):
        n=int(float(((Sx-s)*4).mid())); r=[]; t=8*(Sx-s)-(2*n+1)
        for j in range(4):
            v=arb(0)
            for c in reversed(P[n][j]): v=v*t+arb(c)
            r.append(v/arb(2)**150+arb(0,E[j]))
        return r
    mu=(s/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp().upper(); return [arb(0,(HH*e).upper()),arb(0,(HH*e*15/8).upper()),arb(0,(4*mu*HH*e*15/8).upper()),s+arb(0,(vr*e*e).upper())]
if __name__=='__main__':
    keep=[]
    for i in range(1280):
        if fac<1: u=[arb(arb(o['pieces'][i][j][0][0]).mid(),E[j]) for j in range(4)]
        else: u=state(fmpq(i,16))
        if i==0: u=[arb(q_(F['k0'][0]).mid(),(q_(F['k0'][1])*fac).upper()) if fac>=1 else u[0],arb(0),arb(q_(F['p0'][0]).mid(),(q_(F['p0'][1])*fac).upper()) if fac>=1 else u[2],arb(0)]
        c,_,_=step(u,[],H,40); keep.append(c)
    h=arb(H); th=arb(0)
    for c in keep:
        s=arb(0)
        for j in range(len(c[0])-1,-1,-1): s=(s+c[0][j]/(j+1))*h
        th+=s
    mu=((80+SG)/4).root(3); th+=arb(0,(HH*(-(3*mu**4-3*(arb(15)/8)**4)).exp()).upper()) 
    st=lambda x:(x.mid().str(60,radius=False),float(x.rad().upper())*(1+1e-10)+1e-300+float(abs(x).upper())*1e-58)
    obj=dict(k0=st(keep[0][0][0]),p0=st(keep[0][2][0]),sig=st(SG),thinf=st(th),H=(1,16),X=80,NT=40,pieces=[[[st(x) for x in c_] for c_ in c] for c in keep]); pickle.dump(obj,open(D_+'/../data/prof_A.pkl','wb')); print('thinf',th,'sig',SG,'saved')
