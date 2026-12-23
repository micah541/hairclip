"""all slabs 2-180: covers tc in [-1,1] by sub-balls; target c = pinned c_I of the certificate interval + 2e-8. usage run_coer.py a b"""
import sys,os,json;sys.path.insert(0,'.');exec(open('coer_shift.py').read().split("if __name__=='__main__'")[0])
OUT='/home/claude/s1spec/step4_recheck_scratch/coer_shift.jsonl'; done={json.loads(l)['slab'] for l in open(OUT)} if os.path.exists(OUT) else set()
CI={i:c['c_I'] for c in json.load(open(S4+'t7/constants.json'))['certificates'] for i in range(c['slabs'][0],c['slabs'][1]+1)}
fixed(); hw=0.125
for sl in range(int(sys.argv[1]),int(sys.argv[2])+1):
    if sl in done: continue
    t0=time.time(); SL=Slab(sl); c=CI[sl]+2e-8; pos=-1.0; balls=[]; ok=True; info=None
    while pos<1:
        h=min(hw,(1-pos)/2); h=np.floor(h*2**20)/2**20 if pos+2*h<1 else h; good,d=run(SL,pos+h,h*(1+1e-12),c)
        if good:
            balls.append((pos+h,h,d['err'],d['shift'],d['mu0'],d['eP'])); pos=pos+2*h if pos+2*h<1 else 1.0; hw=min(hw*1.25,.5)
        else:
            hw=h*.6
            if hw<1e-4: ok=False; info={k:str(v)[:80] for k,v in d.items()}; break
    r=dict(slab=sl,ok=ok,c=c,nballs=len(balls),balls=balls,t=time.time()-t0,fail=info); open(OUT,'a').write(json.dumps(r)+'\n'); print(sl,ok,c,len(balls),round(r['t'],1),info or '',flush=True)
