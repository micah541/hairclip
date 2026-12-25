"""gate.py i K M npol Mf prec Nb A0 Y0 [h K-slab from Gamma_0 if i==-1]: complete certificate of one slab. Output out/gate_i.json + centre out/C_i.pkl"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *
from ricc import *
import os,pickle,functools; print=functools.partial(print,flush=True)
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
i,K,M,npol,Mf,pr,Nb=map(int,sys.argv[1:8]); A0,Y0=map(float,sys.argv[8:10]); setprec(pr); t0=time.time()
if i>=0:
    x,tau,_=load(i); h=load(i+1)[2]['history'][i]['h']
    if sys.argv[-1]=='chain':
        Cp=[[arb(a)*arb(2)**b for a,b in r_] for r_ in pickle.load(open(O+f'C_{i-1}.pkl','rb'))[1]]; x=ends(Cp)[1]; del Cp; print('start = end of the previous centre')
else:
    h=float(sys.argv[10]); j=json.load(open(O+'b2.json')); x=[arb(0)]*3762
    for n,m,e in modes(): x[n-1]=arb(m)*arb(2)**e
    x[1]=x[1]+arb(int(j['b2'][0]))*arb(2)**j['b2'][1]
print('slab',i,'h',h,'K',K,'M',M)
if os.environ.get('REUSE'): C=[[arb(a)*arb(2)**b for a,b in r_] for r_ in pickle.load(open(O+f'C_{i}.pkl','rb'))[1]]; print('centre read from file')
else: C,pol,Ms=solve2(x,h,K,M,Mf,npol,log=print)
t1=time.time()
pickle.dump((h,[[(int(a.mid().man_exp()[0]),int(a.mid().man_exp()[1])) for a in row] for row in C]),open(O+f'C_{i}.pkl','wb'))
r,tail=residual2(C,h); t2=time.time(); print('res',r,tail,'r0*h',r[0]*h,'t',t2-t1,rss())
def l1(v,p): return ub(sum((abs(c)*arb(n+1)**p for n,c in enumerate(v)),arb(0)))
def l2u(v,p): return ub((arb.pi()/2*sum(((abs(c)*arb(n+1)**p).upper()**2 for n,c in enumerate(v)),arb(0))).sqrt())
st,e=ends(C); d=[st[n]-(x[n] if n<len(x) else 0) if n<M else -x[n] for n in range(max(M,len(x)))]; J=[l2u(d,0),l2u(d,5)]; print('jump at start',J)
a,T=sups(C); T2=[min(T[q],1e300) for q in range(5)]; print('T',['%.3g'%v for v in T])
QQ=int(os.environ.get('Q','32')); R=None
for dl in ((.01,.01,.01,.03,.02),(.01,.015,.015,.04,.03),(.01,.03,.03,.04,.03),(.01,.02,.02,.08,.05),(.01,.02,.02,.12,.06),(.01,.03,.03,.16,.12)):
    R=rate(C,h,Q=QQ,Nb=Nb,dl=dl,Nf=(3.,1.),fine=float(os.environ.get('FINE','1.5e-4')))
    if all(q[0] for q in R) and len(R)==QQ: break
    print('slack',dl,'fails at piece',len(R)-1,R[-1][3])
assert all(q[0] for q in R) and len(R)==QQ; print('slack',dl)
muh=sum((arb(float(q[1])) for q in R),arb(0))*arb(h)/QQ; t3=time.time()
print('rate mu/K4 %.4f..%.4f'%(min(q[1]/q[2]**4 for q in R),max(q[1]/q[2]**4 for q in R)),'mu h',ub(muh),'t',t3-t2,rss())
cl=close(A0+J[0],Y0+J[1],T,muh,h,r[0],r[3]); print('close',cl)
out=dict(i=i,h=h,K=K,M=M,res=r,jump=J,T=T,muh=ub(muh),close=cl,A0=A0,Y0=Y0,time=[t1-t0,t2-t1,t3-t2],rss=rss())
if i>=0:
    y=load(i+1)[0]; d=[(e[k] if k<M else 0)-(y[k] if k<len(y) else 0) for k in range(max(len(y),M))]; out['dist_ckpt']=[l1(d,j) for j in range(5)]; print('dist to checkpoint',out['dist_ckpt'])
json.dump(out,open(O+f'gate_{i}.json','w'),indent=1,default=float); print('total time',time.time()-t0)
