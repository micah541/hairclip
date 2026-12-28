"""S1 link from S1Facts alone.   python3 -I chain.py [perturb]
Let z*=(S.k 0, S.p 0).  Known (Lean, S1Facts): z* in the box k0+-r, p0+-r; m(0)=q(0)=0; (Sys) for x>=0; field mem with Tube.bd, Tube.r,
for sigma=x+sigmaTip>=Sx, mu=(sigma/4)^(1/3), en=exp(-(3mu^4-3(15/8)^4)):  |k|<=HH en, |m|<=15/8 HH en, |q-sigma|<=vr en^2.
At a point X let Phi(z)=(k,m)(X;z).  Phi(z*)=d with |d_0|<=HH en, |d_1|<=15/8 HH en.  c=centre, J an enclosure of DPhi on the box, Y any 2x2 matrix:
   z*-c = Y(d-Phi(c)) + (1-YJ')(z*-c), J' in J.        (mean value theorem along the segment; interval Newton)
No property of solutions of (Sys) other than the exported bounds is used.  Then: tube of the solution over the final box to XE (Taylor coefficients kept),
sigmaTip = q(X)-X -+ vr en^2, and int_X^oo |k| <= HH en/mu  (d(3mu^4)/dsigma=mu increasing)."""
import sys,os,time,pickle,json,hashlib; D_=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D_)
MODE=sys.argv[1] if len(sys.argv)>1 else ''; sys.argv=sys.argv[:1]+['1200','165']
import prof; from prof import *
import s1facts; from fractions import Fraction as Fr
ctx.prec=1200
q_=lambda z:arb(fmpq(z.numerator,z.denominator)); B=lambda c:arb(q_(c[0]).mid(),(q_(c[1])*(1+arb(2)**-1000)+arb(2)**-1000).upper())
F=s1facts.facts()
if MODE=='badk0': F['k0'][0]+=Fr(1,10**12)      # negative tests: wrong input facts
if MODE=='badp0': F['p0'][0]-=Fr(1,10**11)
if MODE=='badtail': F['HH']*=10**12      # weaker tail bound: the box must get wider
K0,P0,SG=B(F['k0']),B(F['p0']),B(F['sig']); Sx,HH,vr=[q_(F[n]) for n in ('Sx','HH','vr')]
def tail(X):
    """mu and en at x=X (balls; upper ends used)"""
    s=arb(X)+SG; assert bool(s>=Sx); mu=(s/4).root(3); return mu,arb((-(3*mu**4-3*(arb(15)/8)**4)).exp().upper())
def tube(K0,P0,X,N,keep=None):
    """as s1link.tube: (u at the centre, u over the box, V over the box) at X; u intersected at every node with the mean value form"""
    kc,pc=arb(K0.mid()),arb(P0.mid()); d=[K0-kc,P0-pc]; uc=[kc,arb(0),pc,arb(0)]; u=[K0,arb(0),P0,arb(0)]; V=[[arb(1),arb(0),arb(0),arb(0)],[arb(0),arb(0),arb(1),arb(0)]]
    for i in range(int(X*16)):
        c,u,V=step(u,V,H,N); _,uc,_=step(uc,[],H,N); u=[a.intersection(b+V[0][j]*d[0]+V[1][j]*d[1]) for j,(a,b) in enumerate(zip(u,uc))]
        if keep is not None: keep.append((c,u))
    return uc,u,V
def newton(K0,P0,X,N):
    kc,pc=arb(K0.mid()),arb(P0.mid()); uc,U,V=tube(K0,P0,X,N); _,e=tail(X); J=[[V[0][0],V[1][0]],[V[0][1],V[1][1]]]
    M=[[arb(z.mid()) for z in w] for w in J]; d=M[0][0]*M[1][1]-M[0][1]*M[1][0]; Y=[[M[1][1]/d,-M[0][1]/d],[-M[1][0]/d,M[0][0]/d]]
    G=[arb(0,(HH*e).upper())-uc[0],arb(0,(HH*e*15/8).upper())-uc[1]]; r=[K0-kc,P0-pc]; C=[[(1 if i==j else 0)-Y[i][0]*J[0][j]-Y[i][1]*J[1][j] for j in (0,1)] for i in (0,1)]
    n=[c+Y[i][0]*G[0]+Y[i][1]*G[1]+C[i][0]*r[0]+C[i][1]*r[1] for i,c in enumerate((kc,pc))]
    return n,max(float(abs(z).upper()) for w in C for z in w)
if __name__=='__main__':
    t0=time.time(); hist=[]; print('start',K0.str(20),P0.str(20),'mode',MODE)
    for X,N in ((29,40),(29,40))+tuple((X,40 if X<40 else 60 if X<56 else 90) for X in range(33,73,4))+((73,165),(77,165),(81,165),(81,165)):
        n,C=newton(K0,P0,X,N)
        if not (K0.overlaps(n[0]) and P0.overlaps(n[1])): print('EMPTY at X=',X,': no solution with these facts'); json.dump(dict(mode=MODE,result='EMPTY',X=X),open(D_+'/../out/chain_%s.json'%(MODE or 'X'),'w')); sys.exit(2)
        K0,P0=K0.intersection(n[0]),P0.intersection(n[1]); hist.append((X,N,'%.3g'%C,'%.3g'%float(K0.rad()),'%.3g'%float(P0.rad()))); print(*hist[-1],round(time.time()-t0),flush=True)
        if MODE and X==49: json.dump(dict(mode=MODE,result='WIDTH',hist=hist),open(D_+'/../out/chain_%s.json'%MODE,'w')); sys.exit(0)
    XE=81; keep=[]; tube(K0,P0,XE,165,keep); h=arb(H); th=[arb(0)]; sig=None
    for i,(c,u) in enumerate(keep):
        s=arb(0)
        for j in range(len(c[0])-1,-1,-1): s=(s+c[0][j]/(j+1))*h
        th.append(th[-1]+s)
    X=arb(XE); mu,e=tail(XE); u=keep[-1][1]; sig=u[3]-X+arb(0,(vr*e*e).upper()); thinf=th[-1]+arb(0,(HH*e/mu).upper()); assert SG.contains(sig)
    print('sigmaTip',sig.str(70),'\ntheta_inf',thinf.str(70),'\nk0',K0.str(120),'\np0',P0.str(120),round(time.time()-t0))
    # Taylor pieces on [0,80] in the format of prof.pkl / prof2.pkl (decimal rounding added to the radius)
    DG=170; op=ctx.prec
    st=lambda x:(x.mid().str(DG,radius=False),float(x.rad().upper())*(1+1e-10)+1e-300+float(abs(x).upper())*10.0**(1-DG)*(1+1e-9))
    pk=[[[st(x) for x in c_] for c_ in c] for c,u in keep[:80*16]]
    obj=dict(k0=st(K0),p0=st(P0),sig=st(sig),thinf=st(thinf),H=(1,16),X=80,NT=165,pieces=pk); fn=D_+'/../data/prof_sf.pkl'; pickle.dump(obj,open(fn,'wb'))
    wr=max(float(x.rad()) for c,u in keep[:80*16] for x in u)
    # short version (order 100, 110 digits): last coefficient = enclosure of f^(101)/101! on the piece = sum_n C(n,101) c_n [0,h]^(n-101)
    from math import comb
    DG=110; I=arb(0).union(h); pk=[]
    for c,u in keep[:80*16]:
        r=[]
        for c_ in c:
            t=arb(0)
            for n in range(len(c_)-1,100,-1): t=t*I+c_[n]*comb(n,101)
            r.append([st(x) for x in c_[:101]]+[st(t)])
        pk.append(r)
    obj['pieces']=pk; obj['NT']=100; fn1=D_+'/../data/prof_sf1.pkl'; pickle.dump(obj,open(fn1,'wb'))
    json.dump(dict(result='OK',hist=hist,k0=K0.str(125),p0=P0.str(125),sig=sig.str(100),thinf=thinf.str(100),max_node_radius=wr,facts={k:str(v) if not isinstance(v,list) else [str(z) for z in v] for k,v in F.items()},lean=s1facts.USED,
        scripts={f:hashlib.sha256(open(D_+'/'+f,'rb').read()).hexdigest() for f in ('chain.py','prof.py','s1facts.py')},pkl_sha256={os.path.basename(f):hashlib.sha256(open(f,'rb').read()).hexdigest() for f in (fn,fn1)}),open(D_+'/../out/chain.json','w'),indent=1)
    print('max node radius',wr,'saved',round(time.time()-t0),flush=True)
