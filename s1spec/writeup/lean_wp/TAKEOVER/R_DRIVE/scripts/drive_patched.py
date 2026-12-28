"""P1X driver.  drive.py RUNDIR [--init start=gamma0|ckpt:I|cent:I end=I|96 A0=auto|x Q0=auto|x K=52 h=.. M=.. scale=1.06 Aend=3e-21 kstar=52]
Builds the centres and the numbers of P1Data slab by slab.  RUNDIR/config.json and RUNDIR/init.json are written once by --init; later calls without --init resume.
Per slab i: s_IIIII.pkl.z (exact centre) then s_IIIII.json (all numbers + sha256 of the centre + prev_sha256 of previous record), both atomic; the json is the done mark.
At end=96 from start=gamma0: writes RUNDIR/final.json (exact sum h == sigma96_q, len_lo, len_hi, last 5 derivatives vs thbar96 and e96).
Stops on the first field that cannot be certified (RUNDIR/STOPPED.txt), on RUNDIR/STOP (file made by the user), above the memory limit (separate watchdog process)."""
import sys,os,signal,time,glob,re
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
HERE='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts'
HERE=os.path.abspath(HERE+'/../../P1X/scripts'); sys.path.insert(0,HERE)
from core2 import *; from rate2 import *; from arith import *
import pickle,zlib,hashlib,shutil,flint,scipy
from fractions import Fraction as Fr
OUT='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
LEAN_DIR='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
GAMMA0_LEAN=LEAN_DIR+'C1/Gamma0Data.lean'
END96_LEAN=LEAN_DIR+'Cert4Split/End96Data.lean'
STMT_LEAN=LEAN_DIR+'Cert4Split/Statements.lean'

def log(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True)
def atomic(p,b):
    t=p+'.tmp'
    with open(t,'wb') as g: g.write(b); g.flush(); os.fsync(g.fileno())
    os.replace(t,p)
def sha_file(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
def dy(x):
    """Fraction (dyadic) -> [num,exp]"""
    e=x.denominator.bit_length()-1; assert x.denominator==1<<e; return [str(x.numerator),-e]
def fr(a): return Fr(int(a[0]))*Fr(2)**int(a[1])
def ar(x): a=dy(x); return arb(int(a[0]))*arb(2)**int(a[1])
def rat_to_arb(q): return arb(q.numerator)/arb(q.denominator)
def ball(x): fin(x); m,e=x.mid().man_exp(); r,q=x.rad().man_exp(); return [str(int(m)),int(e),str(int(r)),int(q)]
def unball(b): return arb((int(b[0]),int(b[1])))+arb(0,1)*arb((int(b[2]),int(b[3])))
def tau(i): return sum((Fr(a['h']) for a in load(i)[2]['history']),Fr(0))

def parse_lean_constants():
    t_end=open(END96_LEAN).read(); t_stmt=open(STMT_LEAN).read(); t_gam=open(GAMMA0_LEAN).read()
    def rq(txt,nm):
        m=re.search(rf'def {nm} : ℚ := (-?\d+) / (\d+)',txt)
        if m: return Fr(int(m.group(1)),int(m.group(2)))
        m2=re.search(rf'def {nm} : ℚ := (-?\d+\.\d+)',txt)
        assert m2,nm; return Fr(m2.group(1))
    sig96=rq(t_end,'sigma96_q'); L96_lo=rq(t_end,'L96_lo_q'); L96_hi=rq(t_end,'L96_hi_q')
    L0=rq(t_gam,'L0_q'); b2_lo=rq(t_gam,'b2_lo_q'); b2_hi=rq(t_gam,'b2_hi_q')
    m_e96=re.search(r'def e96 : Fin 5 → ℚ := !\[([^\]]+)\]',t_stmt); assert m_e96
    e96=[Fr(x.strip()) for x in m_e96.group(1).split(',')]
    modes96=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((\d+),\s*(-?\d+),\s*(-?\d+)\)',t_end)]
    assert len(modes96)==2800
    return dict(sigma96_q=sig96,L96_lo_q=L96_lo,L96_hi_q=L96_hi,L0_q=L0,b2_lo_q=b2_lo,b2_hi_q=b2_hi,e96=e96,modes96=modes96)

LC=parse_lean_constants()
# F-2 assertion: the 96 steps of slab_00096.json sum as exact Fractions to sigma96_q
assert tau(96)==LC['sigma96_q'], 'F-2: history steps of slab_00096.json do not sum to sigma96_q'

class Stop(Exception): pass

def env_meta():
    return dict(
        scripts_sha256={os.path.basename(p):sha_file(p) for p in sorted(glob.glob(HERE+'/*.py'))},
        lean_sha256={'Gamma0Data.lean':sha_file(GAMMA0_LEAN),'End96Data.lean':sha_file(END96_LEAN),'Statements.lean':sha_file(STMT_LEAN),
                     **{os.path.basename(p):sha_file(p) for p in sorted(glob.glob(LEAN_DIR+'P1X/*.lean'))}},
        versions={'python':sys.version.split()[0],'python_flint':getattr(flint,'__version__','unknown'),'numpy':np.__version__,'scipy':scipy.__version__}
    )

def write_init_record(cfg):
    setprec(512)
    jb=json.load(open(OUT+'b2.json')); beta_fr=fr(jb['b2']); beta_arb=ar(beta_fr)
    e_fr=Fr(1,10**123); e_arb=rat_to_arb(e_fr)
    md=modes(); C_val,C1_val,_=closure(beta_arb,md,32768)
    slope_val=-C1_val                      # gam0.closure C1 = -∫ sin(phi0) sin(2 alpha); Lean P1Data.slope: 3/2 <= ∫ sin(phi0) sin(2 alpha)
    b2_mem_ok=(LC['b2_lo_q']<=beta_fr<=LC['b2_hi_q'])
    close_ok=bool(abs(fin(C_val))<=e_arb)
    slope_ok=bool(fin(slope_val)>=arb(3)/2)
    if not (b2_mem_ok and close_ok and slope_ok):
        raise Stop(f'init checks failed: b2_mem={b2_mem_ok} close={close_ok} slope={slope_ok}')
    init_rec=dict(
        record='P1X_init',
        created=time.ctime(),
        start=cfg['start'],
        end=cfg['end'],
        beta_dyadic=jb['b2'],
        e_rational=[str(e_fr.numerator),str(e_fr.denominator)],
        e_float=float(e_fr),
        beta_mem_ok=b2_mem_ok,
        closure_ball=ball(C_val),
        closure_ub=ub(abs(C_val)),
        close_ok=close_ok,
        slope_ball=ball(slope_val),
        slope_lo=float(slope_val.lower()),
        slope_ok=slope_ok,
        sigma96_q=[str(LC['sigma96_q'].numerator),str(LC['sigma96_q'].denominator)],
        L0_q=[str(LC['L0_q'].numerator),str(LC['L0_q'].denominator)],
        L96_lo_q=[str(LC['L96_lo_q'].numerator),str(LC['L96_lo_q'].denominator)],
        L96_hi_q=[str(LC['L96_hi_q'].numerator),str(LC['L96_hi_q'].denominator)],
        e96=[[str(q.numerator),str(q.denominator)] for q in LC['e96']],
        **env_meta()
    )
    atomic(R+'/init.json',json.dumps(init_rec,indent=1).encode())

if '--init' in sys.argv:
    assert not os.path.exists(R+'/config.json'),'config exists'; cfg=dict(start='gamma0',end='96',A0='auto',Q0='auto',K='52',h='5e-14',M='7800',scale='1.06',Aend='3e-21',kstar='52',frac='.003')
    for a in sys.argv[sys.argv.index('--init')+1:]: k,v=a.split('=',1); assert k in cfg,k; cfg[k]=v
    if cfg['start'][:4]=='cent' and int(cfg['start'][5:]) in (47,48):
        raise SystemExit('F-2: stored centres C_47 and C_48 must not be reused (rounded step lengths)')
    cfg['s_end']=dy(tau(int(cfg['end']))); cfg['s_start']=dy(Fr(0) if cfg['start']=='gamma0' else tau(int(cfg['start'][5:])) if cfg['start'][:4]=='ckpt' else tau(int(cfg['start'][5:])+1))
    if int(cfg['end'])==96: assert fr(cfg['s_end'])==LC['sigma96_q']
    atomic(R+'/config.json',json.dumps(cfg,indent=1).encode())
    write_init_record(cfg)

cfg=json.load(open(R+'/config.json'))
if cfg['start'][:4]=='cent' and int(cfg['start'][5:]) in (47,48):
    sys.exit('F-2: stored centres C_47 and C_48 must not be reused (rounded step lengths)')
if not os.path.exists(R+'/init.json'): write_init_record(cfg)
fo=json.load(open(OUT+'fore.json')); Gs=np.array([x[1] for x in fo]); Gv=np.array([x[4] for x in fo])
def allow(s): return float(cfg['Aend'])*np.exp(-float(cfg['scale'])*(Gv[-1]-np.interp(float(s),Gs,Gv)))
end=fr(cfg['s_end']); frac=float(cfg['frac']); Kst=int(cfg['kstar'])
if int(cfg['end'])==96: assert end==LC['sigma96_q'],'F-2: config s_end != sigma96_q'

def l2u(v,p): return ub((arb.pi()/2*sum(((arb(fin(c).abs_upper())*arb(n+1)**p)**2 for n,c in enumerate(v)),arb(0))).sqrt())
def start():
    if cfg['start']=='gamma0':
        setprec(420); j=json.load(open(OUT+'b2.json')); x=[arb(0)]*3762
        for n,m,e in modes(): x[n-1]=arb(m)*arb(2)**e
        x[1]=x[1]+arb(int(j['b2'][0]))*arb(2)**j['b2'][1]; return x,2e-123,64e-123                # 2e and 64e of start0, start5, e=1e-123>7.21e-124
    setprec(420)
    if cfg['start'][:4]=='cent': return ends([[arb(a)*arb(2)**b for a,b in r_] for r_ in pickle.load(open(OUT+f"C_{cfg['start'][5:]}.pkl",'rb'))[1]])[1],0.,0.
    return load(int(cfg['start'][5:]))[0],0.,0.
def done():
    i=0
    while os.path.exists(f'{R}/s_{i:05d}.json'): i+=1
    return i
def prev_hash(i):
    return sha_file(f'{R}/init.json') if i==0 else sha_file(f'{R}/s_{i-1:05d}.json')
def rd(i):
    j=json.load(open(f'{R}/s_{i:05d}.json')); b=open(f'{R}/s_{i:05d}.pkl.z','rb').read()
    if hashlib.sha256(b).hexdigest()!=j['sha256']: raise Stop(f'slab {i}: stored centre does not match its sha256')
    if 'prev_sha256' in j and j['prev_sha256']!=prev_hash(i): raise Stop(f'slab {i}: prev_sha256 mismatch in chain')
    return j,pickle.loads(zlib.decompress(b))

def subpiece_length_balls(C,hA,Q):
    """[cert] exact arb balls of ∫_{t_q}^{t_{q+1}} (1/pi) ∫_0^pi theta_c''^2 dx dsigma for q = 0..Q-1, plus slab total and w >= sup_s |theta_c''|_2."""
    fin(hA)
    K=len(C)-1; M=len(C[0])
    A=arb_mat(K+1,M,[fin(C[k][n])*(n+1)**2 for k in range(K+1) for n in range(M)]); G=A*A.transpose()
    def cheb_vals(Nmax,x):
        T=[arb(1),arb(x)]
        for m in range(2,Nmax+1): T.append(2*arb(x)*T[-1]-T[-2])
        return T[:Nmax+1]
    Nmax=2*K+1
    nodes=[arb(2*q)/Q-1 for q in range(Q+1)]
    Tnodes=[cheb_vals(Nmax,x) for x in nodes]
    def prim_T(m,idx):
        T=Tnodes[idx]; x=nodes[idx]
        if m==0: return x
        if m==1: return x*x/2
        return (T[m+1]/(m+1)-T[m-1]/(m-1))/2
    # symmetry weights for sum_{j<=k} g_{jk} (T_{j+k} + T_{k-j})/2
    coeff=[arb(0)]*(2*K+1); s_sup=arb(0)
    for j in range(K+1):
        for k in range(j,K+1):
            g=fin(G[j,k]*(1 if j==k else 2))
            coeff[j+k]+=g/2; coeff[k-j]+=g/2; s_sup+=abs(g)
    Lsub=[]; Ltot=arb(0)
    for q in range(Q):
        Iq=arb(0)
        for m in range(2*K+1):
            if not coeff[m].is_zero(): Iq+=coeff[m]*(prim_T(m,q+1)-prim_T(m,q))
        Vq=fin(Iq*hA/4); Lsub.append(ball(Vq)); Ltot+=Vq
    w=ub((fin(s_sup)/2*arb.pi()).sqrt())
    return fin(Ltot),Lsub,w

def need(x,hf,tgt,M,off):
    """[float] first n with h |lam x|_2 beyond n below tgt (log-linear continuation beyond the known modes)"""
    v=np.array([log10(max(abs(f(c)),1e-300)) for c in x]); n=len(v); e=np.maximum.accumulate(v[::-1])[::-1]; a=int(.6*n); sl=(e[a]-e[int(.95*n)])/(.35*n)
    if n<100 or sl<=1e-4: return M,None
    ext=np.arange(1,4*n+1); y=np.where(ext<=.95*n,np.append(e,np.zeros(3*n)),e[int(.95*n)]-sl*(ext-.95*n))+4*np.log10(ext)+log10(hf)+off; y=y[:4*n]
    t=np.log10(np.cumsum((10**(2*np.clip(y,-150,150)))[::-1])[::-1]+1e-300)/2; k=np.nonzero(t<log10(tgt))[0]; return (int(k[0]) if len(k) else 4*n),sl

def slab(i,s0,x0,A,Y,e0,e5,st):
    """one accepted slab: returns record"""
    h=min(Fr(float('%.5g'%st['h'])),end-s0)
    if end-s0<h*Fr(13,10): h=end-s0
    K,M=st['K'],st['M']; t0=time.time(); U0=None; Kn=float(K); sk=.3
    for att in range(8):
        hf=float(h); tgt=frac*max(allow(s0),A or 0.); acc=(.1 if i<3 else .03)/frac*tgt; Lb=1+2/np.pi*np.log(K+2); pr=bits(-log10(tgt)+13)
        log(f'slab {i} try {att}: s={float(s0):.6e} h={hf:.4e} K={K} M={M} prec={pr} A={A} target r0h={tgt:.1e}')
        setprec(pr); hA=ar(h)
        try: CI,pol,Ms=solve3(x0,hA,K,M,.05*tgt/hf/Lb,pr,log=log)
        except ArithmeticError as e: log('   ',e,'-> h/2'); h=Fr(float(h)/2); continue
        C=toarb(CI,pr); r,tail,mid,nn=residual3(C,hA,{0:.05*tgt/hf,3:1e300})
        cn=np.array([log10(max(1e-300,max(abs(f(c))*(n+1.)**2 for n,c in enumerate(row)))) for row in C]); fl=max(cn[-3:])+1.5
        nz_fl=np.nonzero(cn>fl)[0]; ks=int(nz_fl.max()) if len(nz_fl) else max(1,K//2)
        ka=min(4,ks//2); sk=max(.05,(cn[ka]-cn[ks])/max(1,ks-ka))
        rk,rm=r[0]*hf,Lb*tail*hf; tk=max(rk-rm,1e-300); lv=cn[-3:].max()+log10(tgt/2/tk)
        if lv<fl: Kn=K+(cn[-3:].max()-lv)/sk
        else:
            nz_lv=np.nonzero(cn>lv)[0]; Kn=float(int(nz_lv.max())+1 if len(nz_lv) else 4)
        log(f'   r0h={rk:.2e} (space {rm:.1e}) r3={r[3]:.1e} nodes={nn} digits/degree={sk:.3f} Kneed={Kn:.0f} t={time.time()-t0:.0f}s')
        if rk<=acc: break
        if rm>acc/2: M=int(min(M*1.6,max(M*1.05,M+log10(rm/(tgt/3))/(st.get('sm') or .02))))
        if tk>acc/2:
            if Kn<=1.35*Kst: K=int(np.ceil(max(Kn+1,K+2)))
            else: h=Fr(float('%.5g'%(float(h)*.6))); K=Kst
        del C,CI; gc.collect()
    else: raise Stop(f'slab {i}: residual r0 not reached: r0h={rk:.2e}, allowed {acc:.2e}')
    finite(r[0],r[3]); t1=time.time(); setprec(pr); sA,eA=ends(C); d=[sA[n]-(x0[n] if n<len(x0) else 0) if n<M else -x0[n] for n in range(max(M,len(x0)))]; J=[l2u(d,0),l2u(d,5)]; finite(J); T=sups(C)[1]; finite(T)
    hi=st.get('hint'); mh=(hi[0] if hi and hi[0] else .5*T[0]**4)*hf; G=1; Qg=8
    while mh/G>.35: G*=2
    while mh/G/Qg>.022 and Qg<32: Qg*=2
    while True:
        try: rt,hint,cur=rateall(C,hf,G,Qg,hint=hi,first=max(0,st.get('cur',0)-(i%4==0)),log=log); break
        except ArithmeticError as e:
            if G*Qg<1024 and G<32: G*=2     # the Taylor remainder over a group fails first (failures at sub-piece 0 and at the last one)
            else: Qg*=2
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
    Li,Lsub,w=subpiece_length_balls(C,hA,Q); finite(w,ub(Li)); b=zlib.compress(pickle.dumps((pr,CI)),6); atomic(f'{R}/s_{i:05d}.pkl.z',b)
    # controller for the next slab
    s2=max(.3,Kn*sk/Kst); ds=np.clip(sk-s2,-.4,.4); nh=hf*10**ds; nK=int(np.clip(np.ceil(Kn*sk/max(sk-ds,.3))+3,24,1.35*Kst))
    tgn=frac*max(allow(s0+h),A); n1,sl=need(eA,nh,tgn/3,M,st.get('off',.5)); n0,_=need(eA,hf,max(rm,1e-300)/Lb,M,0.)
    rec=dict(i=i,prev_sha256=prev_hash(i),s0=dy(s0),h=dy(h),K=K,M=M,prec=pr,r0=r[0],r3=r[3],tail=tail,nodes=nn,jump=J,T=T,w=w,Lint=ball(Li),Lsub=Lsub,Q=Q,mu=[q[0] for q in rt],rate=[[q[1],q[2],q[3]] for q in rt],N=Ns,sha256=hashlib.sha256(b).hexdigest(),bytes=len(b),A=A,Y=Y,allow=allow(s0+h),
        next=dict(h=nh,K=nK,M=int(np.clip(max(n1,64),.7*M,1.5*M)),hint=hint,cur=cur,sm=sl,off=st.get('off',.5)),time=[t1-t0,t2-t1,time.time()-t2],rss=rss(),done=time.ctime(),start_extra=[e0,e5])
    atomic(f'{R}/s_{i:05d}.json',json.dumps(rec,default=float).encode()); log(f'   done: jump {J[0]:.1e} {J[1]:.1e} | muh={sum(rec["mu"])*hf/Q:.4f} pieces {Q} slack {cur} | A={A:.2e} (forecast {rec["allow"]:.1e}) Q={Y:.2e} s4={Ns[-1]["s"][4]:.2e} | file {len(b)>>10} kB | t={time.time()-t0:.0f}s next h={nh:.2e} M={rec["next"]["M"]}'); return rec,eA

def write_final_record(nslabs,last_eA):
    """REVIEW section 6(b): final block tn == sigma96_q, len_lo, len_hi, last 5 sups vs thbar96 and e96."""
    setprec(256); pi=arb.pi()
    h_sum=Fr(0); sum_hi=arb(0); sum_lo=arb(0); npieces=0
    for k in range(nslabs):
        jk=json.load(open(f'{R}/s_{k:05d}.json'))
        if jk.get('prev_sha256')!=prev_hash(k): raise Stop(f'final check: slab {k} prev_sha256 mismatch')
        hk=fr(jk['h']); h_sum+=hk; Qk=int(jk['Q']); hq=ar(hk)/Qk; wk=arb(jk['w'])
        Lsub=jk['Lsub']; assert len(Lsub)==Qk and len(jk['N'])==Qk
        for q in range(Qk):
            npieces+=1; Nq=jk['N'][q]; Lam=arb(Nq['Lam']); A1=arb(Nq['A1'])
            dm_q=Lam**2*A1*(2*wk+Lam**2*A1)/pi
            bq=fin(unball(Lsub[q])); hi_q=arb(bq.upper()); lo_q=arb(bq.lower())
            sum_hi+=hi_q+dm_q*hq; sum_lo+=lo_q-dm_q*hq
    tn_ok=(cfg['start']=='gamma0' and int(cfg['end'])==96 and h_sum==LC['sigma96_q'])
    L0_a=rat_to_arb(LC['L0_q']); L96_lo_a=rat_to_arb(LC['L96_lo_q']); L96_hi_a=rat_to_arb(LC['L96_hi_q'])
    L_lower_est=fin(L0_a*(-sum_hi).exp()); L_upper_est=fin(L0_a*(-sum_lo).exp())
    len_lo_ok=bool(L96_lo_a<=L_lower_est); len_hi_ok=bool(L_upper_est<=L96_hi_a)
    # `last`: |c(n-1, j, t_n, x) - thbar96^(j)(x)| + s_j <= e96_j on [0, pi]
    jlast=json.load(open(f'{R}/s_{nslabs-1:05d}.json')); s_last=[arb(v) for v in jlast['N'][-1]['s']]
    M_max=max(len(last_eA),max(n for n,_,_ in LC['modes96']))
    diff_modes=[arb(0)]*M_max
    for idx,v in enumerate(last_eA): diff_modes[idx]+=fin(v)
    for n_m,m_m,e_m in LC['modes96']: diff_modes[n_m-1]-=arb(m_m)*arb(2)**e_m
    last_sups=[]; last_totals=[]; last_ok=[]
    for j in range(5):
        sup_j=fin(sum((abs(diff_modes[idx])*arb(idx+1)**j for idx in range(M_max)),arb(0)))
        tot_j=fin(sup_j+s_last[j]); e96_j=rat_to_arb(LC['e96'][j])
        last_sups.append(ub(sup_j)); last_totals.append(ub(tot_j)); last_ok.append(bool(tot_j<=e96_j))
    fin_rec=dict(
        record='P1X_final',
        created=time.ctime(),
        prev_sha256=prev_hash(nslabs),
        slabs=nslabs,
        pieces=npieces,
        h_sum=[str(h_sum.numerator),str(h_sum.denominator)],
        tn_equals_sigma96=tn_ok,
        L_lower_ball=ball(L_lower_est),
        L_upper_ball=ball(L_upper_est),
        len_lo_ok=len_lo_ok,
        len_hi_ok=len_hi_ok,
        last_centre_diff_l1=last_sups,
        last_s=[float(v) for v in jlast['N'][-1]['s']],
        last_total=last_totals,
        e96=[float(q) for q in LC['e96']],
        last_ok=last_ok,
        all_ok=bool(tn_ok and len_lo_ok and len_hi_ok and all(last_ok))
    )
    atomic(R+'/final.json',json.dumps(fin_rec,indent=1).encode())
    if cfg['start']=='gamma0' and int(cfg['end'])==96 and not fin_rec['all_ok']:
        raise Stop(f'final P1Data checks failed: {fin_rec}')

def progress(i,s,T0):
    g0,g1=np.interp(float(fr(cfg['s_start'])),Gs,Gv),np.interp(float(end),Gs,Gv); g=np.interp(float(s),Gs,Gv); ts=[sum(json.load(open(f'{R}/s_{j:05d}.json'))['time']) for j in range(max(0,i-6),i)]; gb=[float(fr(json.load(open(f'{R}/s_{j:05d}.json'))['s0'])) for j in range(max(0,i-6),i)]
    el=np.interp(float(s),Gs,Gv)-np.interp(gb[0],Gs,Gv); left=(g1-g)*sum(ts)/max(el,1e-9)
    atomic(R+'/progress.txt',f'{time.ctime()}\nslabs done {i}\nsigma {float(s):.6e} of {float(end):.6e}\nexponent used {100*(g-g0)/max(g1-g0,1e-9):.1f} %\nestimated time left {left/3600:.2f} h, end {time.ctime(time.time()+left)} [est from the last {len(ts)} slabs]\nreal memory maximum {rss()} MB\n'.encode())
def main():
    T0=time.time(); i=done(); mx=int(os.environ.get('P1X_NMAX','100000'))
    if i==0: x,e0,e5=start(); s=fr(cfg['s_start']); st=dict(h=float(cfg['h']),K=int(cfg['K']),M=int(cfg['M'])); A,Y=(0.,0.) if cfg['start']=='gamma0' else (None,None)
    else:
        j,(pr,CI)=rd(i-1); setprec(pr); x=ends(toarb(CI,pr))[1]; s=fr(j['s0'])+fr(j['h']); A,Y=j['A'],j['Y']; st=j['next']; e0=e5=0.; log('resume after slab',i-1)
    while s<end and mx>0:
        if os.path.exists(R+'/STOP'): log('STOP file found'); return
        j,x=slab(i,s,x,A,Y,e0,e5,st); e0=e5=0.; s+=fr(j['h']); A,Y,st=j['A'],j['Y'],j['next']; i+=1; mx-=1; progress(i,s,T0); gc.collect()
    if s==end:
        write_final_record(i,x)
        atomic(R+'/FINISHED.txt',f'{time.ctime()} {i} slabs, {time.time()-T0:.0f} s in this call\n'.encode()); log('finished',i,'slabs',time.time()-T0,'s')
try: main()
except (Stop,ArithmeticError,AssertionError) as e: open(R+'/STOPPED.txt','a').write(f'{time.ctime()} {e}\n'); log('STOPPED:',e); sys.exit(2)
finally:
    if os.path.exists(PID): os.remove(PID)
