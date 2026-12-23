"""garding.py on all slabs a..b; refine tau split until every constant <= pinned per-slab value (hardy exempt: it enters only through mu_f and a_mu, compared separately)"""
import sys;sys.path.insert(0,'.');exec(open('garding2.py').read().split("if __name__")[0]); ws=json.load(open(S4+'t7/se_widths.json'))['per_slab']
OUT='/home/claude/s1spec/step4_recheck_scratch/gard2.jsonl'; done={json.loads(l)['slab'] for l in open(OUT)} if os.path.exists(OUT) else set()
for sl in range(int(sys.argv[1]),int(sys.argv[2])+1):
    if sl in done: continue
    for ns in (4,8,16) if sl<25 else (2,4,8):
        R=slab(sl,ns,ws[str(sl)]); c=cmp(sl,R); bad={k:v for k,v in c.items() if v>0 and k not in('hardy','mu1raw-h')}
        if not bad: break
    open(OUT,'a').write(json.dumps(dict(slab=sl,ns=ns,R=R,cmp=c,bad=bad))+'\n'); print(sl,ns,'bad',bad,'max',max((v,k) for k,v in c.items() if k!='hardy'),flush=True)
