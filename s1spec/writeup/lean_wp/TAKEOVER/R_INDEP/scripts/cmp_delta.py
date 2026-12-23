import json,glob,os
S='/tmp/claude-1000/s/232534144914/scratchpad'
for f in sorted(glob.glob(S+'/ic2/out/*.json')):
    b=os.path.basename(f)
    if b in('SUMMARY.json','litcheck.json'): continue
    g=S+'/ic2/out_ref/'+b
    if not os.path.exists(g): print('no ref',b); continue
    A={r['field']:r for r in json.load(open(f))['rows']}; B={r['field']:r for r in json.load(open(g))['rows']}
    print(b,'rows',len(A),len(B),'status',sorted({r['status'] for r in A.values()}),'differ',[k for k in A if any(A[k].get(z)!=B.get(k,{}).get(z) for z in('own_lo','own_hi','lean','status'))])
import pickle
a=pickle.load(open(S+'/ic2/data/adj4.pkl','rb')); b=pickle.load(open('/home/claude/s1spec/indep_check_scratch/adj4.pkl','rb')); print('adj4 regenerated equal',a==b)
