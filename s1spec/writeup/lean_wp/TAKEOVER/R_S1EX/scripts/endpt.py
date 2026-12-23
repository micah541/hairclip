"""last piece, IVT data, turning, p-bound on sigma>=8, mutations: own code (arb subdivision instead of l1 where noted)"""
import io,contextlib,sys
src=open('indep.py').read().split('# --- 3.')[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
def ball(lo,hi): return arb((lo+hi)/2)+arb(0,1)*arb((hi-lo)/2)*(1+arb(2)**-200)
def ev(L,x):
    s=arb(0)
    for z in reversed(L): s=s*x+z
    return s
E_=lambda w,j:arb(fmpq(w[j].p,w[j].q))/b
low=S-2*n*r; print('tube reaches sigma =',float(arb(low)),' last piece',float(arb(low+2*r)))
for nm,PP,tk in (('-','Pm','taum'),('wide','Pm','taum'),('+','Pp','taup')):
    ws=W[nm,'truncated tail: E0+alpha'][-1]; pc=c[PP][-1]; w=[max(E_(x,j).upper() for x in ws) for j in range(4)]; w=[arb(x) for x in w]
    sl=max((1+(ev(pc[0],ball(fmpq(i,32),fmpq(i+1,32)))/b+arb(0,1)*w[0])*(ev(pc[2],ball(fmpq(i,32),fmpq(i+1,32)))/b+arb(0,1)*w[2])).upper() for i in range(-32,32)); cc=-arb(sl)
    ta=arb(fmpq(c[tk],2**60)); q0,m0=ev(pc[3],ta)/b,ev(pc[1],ta)/b; ds=(abs(q0)+w[3])/cc; mp=(arb(max(abs(ev(pc[2],ball(fmpq(i,32),fmpq(i+1,32)))/b).upper() for i in range(-32,32)))+w[2])/4
    em_=w[1]+mp*ds; ql,qr=ev(pc[3],arb(-1))/b,ev(pc[3],arb(1))/b
    print(nm,'c %.4f'%fl(cc),'ds %.3g'%fl(ds),'m %.4g +- %.3g ratio %.1f'%(fl(m0),fl(em_),abs(fl(m0))/fl(em_)),'q ends %.3f %.3f'%(fl(ql),fl(qr)))
    if nm=='wide':
        xs=low+r-0*r; ce=arb(S-(2*n-1)*r); s_=ce-ta*arb(r); tot=arb(0); er=arb(0)
        for i in range(n):
            ce=S-(2*i+1)*r; lo,hi=ce-r,ce+r
            if lo>=8: continue
            t1=arb(max(fmpq(-1),(ce-8)/r)); t2=arb(1) if i<n-1 else ta; pr=[arb(0)]+[arb(z)/(k+1) for k,z in enumerate(c['Pm'][i][0])]
            tot+=arb(r)*(ev(pr,t2)-ev(pr,t1))/b; er+=2*arb(r)*max(E_(x,0) for x in W['wide','design'][i])
        print('  tip',s_.str(20,radius=False),'turning %.13f - %.2g'%(fl(tot),fl(er+2*ds*2)))
        g=0;gk=0;qm=1e9
        for i in range(n):
            ce=S-(2*i+1)*r
            if ce+r<=8: break
            hi=min(fmpq(1),(ce-8)/r); 
            for j in range(16):
                x=ball(-1+(hi+1)*fmpq(j,16),-1+(hi+1)*fmpq(j+1,16)); P=abs(ev(c['Pm'][i][2],x)/b).upper(); K=abs(ev(c['Pm'][i][0],x)/b).upper(); g=max(g,float(P)); gk=max(gk,float(K)); qm=min(qm,float((ev(c['Pm'][i][3],x)/b-(arb(ce)-x*arb(r))).lower()))
        print('  sigma in [8,S]: |p|<=%.6g |k|<=%.4g, min(q-sigma) %.3g'%(g,gk,qm))
# mutations, in my replay: joint-preserving bump on one coefficient pair; P+:=P-
import copy
def ratio(P,e):
    w=replay(P,e,0,fmpq(0))[-1][-1]; return [fl(x/b) for x in w]
print('clean',ratio(c['Pm'],em))
for sh in (60,80,100):
    P=copy.deepcopy(c['Pm']); P[40][0][3]+=2**(150-sh); P[40][0][1]-=2**(150-sh); print('bump 2^-%d in K_40'%sh,['%.2g'%x for x in ratio(P,em)])
print('P+:=P-  W_m =%.3g (m(s) is 6.6e-16)'%ratio(c['Pm'],ep)[1])
