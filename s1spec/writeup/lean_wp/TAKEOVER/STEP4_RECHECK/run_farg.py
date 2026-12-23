"""every slab: farg.py on k tc-balls (k doubled until trG0, trG2, trGE <= pinned, n_i >= pinned)"""
import sys,json,os,time;sys.path.insert(0,'.');exec(open('farg.py').read().split("\nif __name__")[0])
OUT='/home/claude/s1spec/step4_recheck_scratch/farg.jsonl'; done={json.loads(l)['slab'] for l in open(OUT)} if os.path.exists(OUT) else set(); PP=json.load(open(S4+'t7/constants.json'))['slabs']; q=lambda v:sum(v)**.5*(1+1e-12)
for sl in range(2,181):
    if sl in done: continue
    W_=Whole(sl); P=PP[str(sl)]['farg']; t0=time.time(); pos=-1.; hw=.25; R=None; ok=True; nb=0
    while pos<1:
        h=min(hw,(1-pos)/2); h=np.floor(h*2**20)/2**20 if pos+2*h<1 else h; r=one(sl,arb(pos+h,h*(1+1e-12)),W_); r.pop('end'); nb+=1
        if q(r['G0'])<=P['sqrt_lmax_G0'] and q(r['G2'])<=P['sqrt_lmax_G2'] and q(r['GE'])<=P['sqrt_lmax_G2E'] and all(a>=b for a,b in zip(r['n'],P['norm_chi_g_min'])):
            R=r if R is None else {k:[(min if k=='n' else max)(x,y) for x,y in zip(R[k],r[k])] for k in r}; pos=pos+2*h if pos+2*h<1 else 1.; hw=min(hw*1.3,.5)
        else:
            hw=h*.6
            if hw<1e-3: ok=False; R=r; break
    c={'G0':q(R['G0'])/P['sqrt_lmax_G0']-1,'G2':q(R['G2'])/P['sqrt_lmax_G2']-1,'GE':q(R['GE'])/P['sqrt_lmax_G2E']-1,'n':[1-a/b for a,b in zip(R['n'],P['norm_chi_g_min'])]}
    open(OUT,'a').write(json.dumps(dict(slab=sl,ok=ok,balls=nb,at=pos,R=R,cmp=c))+'\n'); print(sl,ok,nb,round(time.time()-t0,1),c,flush=True)
