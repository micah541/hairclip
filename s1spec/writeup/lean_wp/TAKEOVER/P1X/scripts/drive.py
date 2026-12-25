"""P1X driver.  drive.py RUNDIR [--init start=gamma0|ckpt:I|cent:I end=I|96 A0=auto|x Q0=auto|x K=52 h=.. M=.. scale=1.06 Aend=3e-21 kstar=52]
Builds the centres and the numbers of P1Data slab by slab.  RUNDIR/config.json is written once by --init; later calls without --init resume.
Per slab i: s_IIIII.pkl.z (exact centre) then s_IIIII.json (all numbers + sha256 of the centre), both atomic; the json is the done mark.
Stops on the first field that cannot be certified (RUNDIR/STOPPED.txt), on RUNDIR/STOP (file made by the user), above the memory limit (separate watchdog process)."""
import sys,os,signal,time
R=sys.argv[1]; LIM=int(os.environ.get('P1X_MB','700')); os.makedirs(R,exist_ok=True); os.nice(max(0,19-os.nice(0)))
PID=os.path.join(R,'driver.pid')
def alive(p):
    try: return 'drive.py' in open(f'/proc/{p}/cmdline').read()
    except OSError: return False
if os.path.exists(PID) and alive(open(PID).read().strip()): sys.exit('driver already running')
me=os.getpid(); open(PID,'w').write(str(me))
if os.fork()==0:                                   # memory watchdog: reads real memory of the parent, ends it above LIM
    while True:
        time.sleep(.5)
        try: r=[int(l.split()[1])//1024 for l in open(f'/proc/{me}/status') if l.startswith('VmRSS')][0]
        except (OSError,IndexError): os._exit(0)
        if os.getppid()!=me: os._exit(0)
        if r>LIM: open(os.path.join(R,'STOPPED.txt'),'a').write(f'{time.ctime()} memory {r} MB above the limit {LIM} MB; driver ended; restart resumes\n'); os.kill(me,signal.SIGKILL); os._exit(0)
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *; from rate2 import *; from arith import *
import pickle,zlib,hashlib,shutil
from fractions import Fraction as Fr
OUT='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
def log(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True)
def atomic(p,b):
    t=p+'.tmp'
    with open(t,'wb') as g: g.write(b); g.flush(); os.fsync(g.fileno())
    os.replace(t,p)
def dy(x):
    """Fraction (dyadic) -> [num,exp]"""
    e=x.denominator.bit_length()-1; assert x.denominator==1<<e; return [str(x.numerator),-e]
def fr(a): return Fr(int(a[0]))*Fr(2)**a[1]
def ar(x): a=dy(x); return arb(int(a[0]))*arb(2)**a[1]
def ball(x): m,e=x.mid().man_exp(); r,q=x.rad().man_exp(); return [str(int(m)),int(e),str(int(r)),int(q)]
def tau(i): return sum((Fr(a['h']) for a in load(i)[2]['history']),Fr(0))
if '--init' in sys.argv:
    assert not os.path.exists(R+'/config.json'),'config exists'; cfg=dict(start='gamma0',end='96',A0='auto',Q0='auto',K='52',h='1e-13',M='7800',scale='1.06',Aend='3e-21',kstar='52',frac='.003')
    for a in sys.argv[sys.argv.index('--init')+1:]: k,v=a.split('=',1); assert k in cfg,k; cfg[k]=v
    cfg['s_end']=dy(tau(int(cfg['end']))); cfg['s_start']=dy(Fr(0) if cfg['start']=='gamma0' else tau(int(cfg['start'][5:])) if cfg['start'][:4]=='ckpt' else tau(int(cfg['start'][5:])+1)); atomic(R+'/config.json',json.dumps(cfg,indent=1).encode())
cfg=json.load(open(R+'/config.json')); fo=json.load(open(OUT+'fore.json')); Gs=np.array([x[1] for x in fo]); Gv=np.array([x[4] for x in fo])
def allow(s): return float(cfg['Aend'])*np.exp(-float(cfg['scale'])*(Gv[-1]-np.interp(float(s),Gs,Gv)))
end=fr(cfg['s_end']); frac=float(cfg['frac']); Kst=int(cfg['kstar'])
class Stop(Exception): pass
def l2u(v,p): return ub((arb.pi()/2*sum(((abs(c)*arb(n+1)**p)**2 for n,c in enumerate(v)),arb(0))).sqrt())
def start():
    if cfg['start']=='gamma0':
        setprec(420); j=json.load(open(OUT+'b2.json')); x=[arb(0)]*3762
        for n,m,e in modes(): x[n-1]=arb(m)*arb(2)**e
        x[1]=x[1]+arb(int(j['b2'][0]))*arb(2)**j['b2'][1]; return x,2e-123,64e-123                # 2e and 64e of start0, start5, e=1e-123>7.21e-124
    setprec(420)
    if cfg['start'][:4]=='cent': return ends([[arb(a)*arb(2)**b for a,b in r_] for r_ in pickle.load(open(OUT+f"C_{cfg['start'][5:]}.pkl",'rb'))[1]])[1],0.,0.      # cent:I = end of the gate centre of old slab I
    return load(int(cfg['start'][5:]))[0],0.,0.
def done():
    i=0
    while os.path.exists(f'{R}/s_{i:05d}.json'): i+=1
    return i
def rd(i):
    j=json.load(open(f'{R}/s_{i:05d}.json')); b=open(f'{R}/s_{i:05d}.pkl.z','rb').read()
    if hashlib.sha256(b).hexdigest()!=j['sha256']: raise Stop(f'slab {i}: stored centre does not match its sha256')
    return j,pickle.loads(zlib.decompress(b))
def need(x,hf,tgt,M,off):
    """[float] first n with h |lam x|_2 beyond n below tgt (log-linear continuation beyond the known modes)"""
    v=np.array([log10(max(abs(f(c)),1e-300)) for c in x]); n=len(v); e=np.maximum.accumulate(v[::-1])[::-1]; a=int(.6*n); sl=(e[a]-e[int(.95*n)])/(.35*n)
    if n<100 or sl<=1e-4: return M,None
    ext=np.arange(1,4*n+1); y=np.where(ext<=.95*n,np.append(e,np.zeros(3*n)),e[int(.95*n)]-sl*(ext-.95*n))+4*np.log10(ext)+log10(hf)+off; y=y[:4*n]
    t=np.log10(np.cumsum((10**(2*np.clip(y,-150,150)))[::-1])[::-1]+1e-300)/2; k=np.nonzero(t<log10(tgt))[0]; return (int(k[0]) if len(k) else 4*n),sl
def slab(i,s0,x0,A,Y,e0,e5,st):
    """one accepted slab: returns record"""
    h=min(Fr(float('%.5g'%st['h'])).limit_denominator(2**200),end-s0)
    if end-s0<h*Fr(13,10): h=end-s0
    K,M=st['K'],st['M']; t0=time.time(); U0=None
    for att in range(8):
        hf=float(h); tgt=frac*max(allow(s0),A or 0.); acc=(.1 if i<3 else .03)/frac*tgt; Lb=1+2/np.pi*np.log(K+2); pr=bits(-log10(tgt)+13)
        log(f'slab {i} try {att}: s={float(s0):.6e} h={hf:.4e} K={K} M={M} prec={pr} A={A} target r0h={tgt:.1e}')
        setprec(pr); hA=ar(h)
        try: CI,pol,Ms=solve3(x0,hA,K,M,.05*tgt/hf/Lb,pr,log=log)
        except ArithmeticError as e: log('   ',e,'-> h/2'); h=Fr(float(h)/2); continue
        C=toarb(CI,pr); r,tail,mid,nn=residual3(C,hA,{0:.05*tgt/hf,3:1e300}); 
        cn=np.array([log10(max(1e-300,max(abs(f(c))*(n+1.)**2 for n,c in enumerate(row)))) for row in C]); fl=max(cn[-3:])+1.5; ks=int(np.nonzero(cn>fl)[0].max()); ka=min(4,ks//2); sk=max(.05,(cn[ka]-cn[ks])/max(1,ks-ka))
        rk,rm=r[0]*hf,Lb*tail*hf; tk=max(rk-rm,1e-300); lv=cn[-3:].max()+log10(tgt/2/tk); Kn=K+(cn[-3:].max()-lv)/sk if lv<fl else int(np.nonzero(cn>lv)[0].max())+1; log(f'   r0h={rk:.2e} (space {rm:.1e}) r3={r[3]:.1e} nodes={nn} digits/degree={sk:.3f} Kneed={Kn:.0f} t={time.time()-t0:.0f}s')
        if rk<=acc: break
        if rm>acc/2: M=int(min(M*1.6,max(M*1.05,M+log10(rm/(tgt/3))/(st.get('sm') or .02)))) 
        if tk>acc/2:
            if Kn<=1.35*Kst: K=int(np.ceil(max(Kn+1,K+2)))
            else: h=Fr(float('%.5g'%(float(h)*.6))); K=Kst
        del C,CI; gc.collect()
    else: raise Stop(f'slab {i}: residual r0 not reached: r0h={rk:.2e}, allowed {acc:.2e}')
    finite(r[0],r[3]); t1=time.time(); setprec(pr); sA,eA=ends(C); d=[sA[n]-(x0[n] if n<len(x0) else 0) if n<M else -x0[n] for n in range(max(M,len(x0)))]; J=[l2u(d,0),l2u(d,5)]; finite(J); T=sups(C)[1]; finite(T)
    hi=st.get('hint'); mh=(hi[0] if hi and hi[0] else .5*T[0]**4)*hf; G=1; Qg=8
    while mh/G>.7: G*=2
    while mh/G/Qg>.022 and Qg<32: Qg*=2
    while True:
        try: rt,hint,cur=rateall(C,hf,G,Qg,hint=hi,first=max(0,st.get('cur',0)-(i%4==0)),log=log); break
        except ArithmeticError as e:
            if Qg<64: Qg*=2
            else: G*=2
            log(f'   {e}; again with {G} x {Qg} sub-pieces')
            if G*Qg>2048: raise Stop(f'slab {i}: {e}')
    Q=G*Qg; t2=time.time(); hq=hA/Q; Ns=[]; sh=None
    if A is None: A=float(cfg['A0']) if cfg['A0']!='auto' else float(allow(s0))
    if Y is None:
        Y=float(cfg['Q0']) if cfg['Q0']!='auto' else find(A,1e-300,T,rt[0][0],hq,r[0],r[3])['Q1']
    A=ub(arb(A)+J[0]+e0); Y=ub(arb(Y)+J[1]+e5)
    try:
        for q in range(Q): N=find(A,Y,T,rt[q][0],hq,r[0],r[3],sh); A,Y,sh=N['A1'],N['Q1'],N['s']; N.pop('T'); Ns.append(N)
    except ArithmeticError as e: raise Stop(f'slab {i} sub-piece {len(Ns)}: {e}')
    Li,w=lengthdata(C,hA); finite(w,ub(Li)); b=zlib.compress(pickle.dumps((pr,CI)),6); atomic(f'{R}/s_{i:05d}.pkl.z',b)
    # controller for the next slab
    s2=max(.3,Kn*sk/Kst); ds=np.clip(sk-s2,-.4,.4); nh=hf*10**ds; nK=int(np.clip(np.ceil(Kn*sk/max(sk-ds,.3))+3,24,1.35*Kst))
    tgn=frac*max(allow(s0+h),A); n1,sl=need(eA,nh,tgn/3,M,st.get('off',.5)); n0,_=need(eA,hf,max(rm,1e-300)/Lb,M,0.); 
    rec=dict(i=i,s0=dy(s0),h=dy(h),K=K,M=M,prec=pr,r0=r[0],r3=r[3],tail=tail,nodes=nn,jump=J,T=T,w=w,Lint=ball(Li),Q=Q,mu=[q[0] for q in rt],rate=[[q[1],q[2],q[3]] for q in rt],N=Ns,sha256=hashlib.sha256(b).hexdigest(),bytes=len(b),A=A,Y=Y,allow=allow(s0+h),
        next=dict(h=nh,K=nK,M=int(np.clip(max(n1,64),.7*M,1.5*M)),hint=hint,cur=cur,sm=sl,off=st.get('off',.5)),time=[t1-t0,t2-t1,time.time()-t2],rss=rss(),done=time.ctime(),start_extra=[e0,e5])
    atomic(f'{R}/s_{i:05d}.json',json.dumps(rec,default=float).encode()); log(f'   done: jump {J[0]:.1e} {J[1]:.1e} | muh={sum(rec["mu"])*hf/Q:.4f} pieces {Q} slack {cur} | A={A:.2e} (forecast {rec["allow"]:.1e}) Q={Y:.2e} s4={Ns[-1]["s"][4]:.2e} | file {len(b)>>10} kB | t={time.time()-t0:.0f}s next h={nh:.2e} M={rec["next"]["M"]}'); return rec,eA
def progress(i,s,T0):
    g0,g1=np.interp(float(fr(cfg['s_start'])),Gs,Gv),np.interp(float(end),Gs,Gv); g=np.interp(float(s),Gs,Gv); ts=[sum(json.load(open(f'{R}/s_{j:05d}.json'))['time']) for j in range(max(0,i-6),i)]; gb=[float(fr(json.load(open(f'{R}/s_{j:05d}.json'))['s0'])) for j in range(max(0,i-6),i)]
    el=np.interp(float(s),Gs,Gv)-np.interp(gb[0],Gs,Gv); left=(g1-g)*sum(ts)/max(el,1e-9); 
    atomic(R+'/progress.txt',f'{time.ctime()}\nslabs done {i}\nsigma {float(s):.6e} of {float(end):.6e}\nexponent used {100*(g-g0)/max(g1-g0,1e-9):.1f} %\nestimated time left {left/3600:.2f} h, end {time.ctime(time.time()+left)} [est from the last {len(ts)} slabs]\nreal memory maximum {rss()} MB\n'.encode())
def main():
    T0=time.time(); i=done(); mx=int(os.environ.get('P1X_NMAX','100000'))
    if i==0: x,e0,e5=start(); s=fr(cfg['s_start']); A=Y=None; st=dict(h=float(cfg['h']),K=int(cfg['K']),M=int(cfg['M'])); A,Y=(0.,0.) if cfg['start']=='gamma0' else (None,None)
    else:
        j,(pr,CI)=rd(i-1); setprec(pr); x=ends(toarb(CI,pr))[1]; s=fr(j['s0'])+fr(j['h']); A,Y=j['A'],j['Y']; st=j['next']; e0=e5=0.; log('resume after slab',i-1)
    while s<end and mx>0:
        if os.path.exists(R+'/STOP'): log('STOP file found'); return
        j,x=slab(i,s,x,A,Y,e0,e5,st); e0=e5=0.; s+=fr(j['h']); A,Y,st=j['A'],j['Y'],j['next']; i+=1; mx-=1; progress(i,s,T0); gc.collect()
    if s==end: atomic(R+'/FINISHED.txt',f'{time.ctime()} {i} slabs, {time.time()-T0:.0f} s in this call\n'.encode()); log('finished',i,'slabs',time.time()-T0,'s')
try: main()
except (Stop,ArithmeticError,AssertionError) as e: open(R+'/STOPPED.txt','a').write(f'{time.ctime()} {e}\n'); log('STOPPED:',e); sys.exit(2)
finally:
    if os.path.exists(PID): os.remove(PID)
