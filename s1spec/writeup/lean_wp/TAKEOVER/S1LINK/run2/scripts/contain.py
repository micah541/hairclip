"""The box of chain.py (from S1Facts alone) against the profile data of INDEP_CHECK (read only): containment shows that the rows of INDEP_CHECK hold for the Lean S1 without cone lemma / Newton link."""
import sys,os,pickle,json,hashlib; D_=os.path.dirname(os.path.abspath(__file__)); from flint import arb,ctx,fmpq
ctx.prec=1200; O='/home/claude/s1spec/indep_check_scratch/'; n=pickle.load(open(D_+'/../data/prof_sf.pkl','rb')); A=lambda t:arb(*t); r={}
for f in ('prof.pkl','prof2.pkl'):
    d=pickle.load(open(O+f,'rb')); P=d['pieces']; h=arb(fmpq(1,16)); th=[arb(0)]
    for c in P:
        s=arb(0)
        for j in range(len(c[0])-1,-1,-1): s=(s+A(c[0][j])/(j+1))*h
        th.append(th[-1]+s)
    c=P[1024]; k,p,q=A(c[0][0]),A(c[2][0]),A(c[3][0]); sig=q-64+arb(0,(abs(k)*abs(p)).upper()); ti=th[1024]+arb(0,abs(k).upper())/2       # the balls used by INDEP_CHECK/base.py
    r[f]=dict(k0=A(d['k0']).contains(A(n['k0'])),p0=A(d['p0']).contains(A(n['p0'])),sig=sig.contains(A(n['sig'])),thinf=ti.contains(A(n['thinf'])),rad_old=[float(z.rad()) for z in (A(d['k0']),A(d['p0']),sig,ti)],sha256=hashlib.sha256(open(O+f,'rb').read()).hexdigest()); del d,P
r['rad_new']=[float(n[z][1]) for z in ('k0','p0','sig','thinf')]; print(json.dumps(r,indent=1)); json.dump(r,open(D_+'/../out/contain.json','w'),indent=1)
