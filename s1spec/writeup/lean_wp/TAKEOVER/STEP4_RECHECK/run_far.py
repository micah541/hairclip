"""far.py on slabs 2-5 and every 10th; tc cut in 8, 16, 32 balls until all constants are confirmed"""
import sys;sys.path.insert(0,'.');exec(open('far.py').read().split("\nif __name__")[0])
OUT='/home/claude/s1spec/step4_recheck_scratch/far.jsonl'; done={json.loads(l)['slab'] for l in open(OUT)} if os.path.exists(OUT) else set()
for sl in [2,3,180,100,4,5]+[s for s in range(10,180,10) if s!=100]:
    if sl in done: continue
    W=Whole(sl); t0=time.time(); M=None; nb=0; st=[((2*i+1)/8-1,1/8) for i in range(8)][::-1]; ok=True
    while st:
        t,h=st.pop(); o=slab(sl,t,h*(1+1e-12),W); nb+=1; bad=[(j,q) for j,d in o.items() for q,v in d.items() if not (v[0]>=v[1]*(1-1e-7) if q=='lam' else v[0]<=v[1])]
        if bad and h>1/65: st+=[(t+h/2,h/2),(t-h/2,h/2)]; continue
        ok&=not bad; M=o if M is None else {j:{q:((min if q=='lam' else max)(M[j][q][0],v[0]),v[1]) for q,v in d.items()} for j,d in o.items()}
    open(OUT,'a').write(json.dumps(dict(slab=sl,ok=ok,balls=nb,vals=M,rel=rel(M)))+'\n'); print(sl,ok,nb,round(time.time()-t0,1),max((v,j,q) for j,d in rel(M).items() for q,v in d.items()),flush=True)
