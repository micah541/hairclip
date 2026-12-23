"""adaptive tc cover of slabs: own mbar, Cx, Cx_full <= pinned per-slab values, n_V >= pinned. order: every 10th slab first."""
import sys;sys.path.insert(0,'.');exec(open('c3.py').read().split("\nif __name__")[0])
OUT='/home/claude/s1spec/step4_recheck_scratch/c3.jsonl'; done={json.loads(l)['slab'] for l in open(OUT)} if os.path.exists(OUT) else set(); PP=json.load(open(S4+'t7/constants.json'))['slabs']; print('c_phi',cphi)
allsl=list(range(2,181)); order=[2,3,4,5]+[s for s in allsl if s%10==0]+[s for s in allsl if s%10 and s>5]; hw=.125
for sl in order:
    if sl in done: continue
    P=PP[str(sl)]['C3']; SL=Slab(sl); pos=-1.; t0=time.time(); W=None; ok=True; nb=0
    while pos<1:
        h=min(hw,(1-pos)/2); h=np.floor(h*2**20)/2**20 if pos+2*h<1 else h; r=ball(SL,pos+h,h*(1+1e-12)); nb+=1
        if r['mbar']<=P['mbar'] and r['Cx']<=P['Cx'] and r['Cx_full']<=P['Cx_full'] and r['lbar']<=P['lbar'] and r['nV']>=P['nV_min']:
            W=r if W is None else {q:(min if q in('nV','np','nn') else max)(W[q],r[q]) for q in r if q!='Cxi'}; pos=pos+2*h if pos+2*h<1 else 1.; hw=min(hw*1.3,.5)
        else:
            hw=h*.6
            if hw<1e-3: ok=False; W=r; break
    open(OUT,'a').write(json.dumps(dict(slab=sl,ok=ok,balls=nb,at=pos,mine=W,pinned=P))+'\n'); print(sl,ok,nb,round(time.time()-t0,1),pos,flush=True)
