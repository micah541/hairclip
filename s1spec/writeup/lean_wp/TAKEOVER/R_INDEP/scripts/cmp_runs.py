"""rerun with the final code (argv1 = out dir) against INDEP_CHECK SUMMARY rows"""
import sys,json,glob
S={r['field']:r for r in json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/out/SUMMARY.json'))['rows']}
N={}
for f in glob.glob(sys.argv[1]+'/*.json'):
    if 'cells' in f: continue
    for r in json.load(open(f))['rows']:
        if r['field'] not in N or N[r['field']]['status']!='PASS': N[r['field']]=r
print('rerun fields',len(N),'of',len(S)); c={}
for k,r in N.items(): c[r['status']]=c.get(r['status'],0)+1
print(c,[k for k,r in N.items() if r['status']!='PASS']); print('lean literal changed',[k for k in N if k in S and N[k].get('lean')!=S[k].get('lean')]); print('not in summary',[k for k in N if k not in S])
print('not rerun',sorted({k.split('[')[0] for k in S if k not in N}))
fl=lambda s:float(s.strip('[]').split(' ')[0]) if s else None
b=[(k,r['own_hi'],S[k]['own_hi']) for k,r in N.items() if k in S and r['own_hi'] and S[k]['own_hi'] and abs(fl(r['own_hi'])-fl(S[k]['own_hi']))>1e-6*abs(fl(S[k]['own_hi']))]; print('own_hi moved >1e-6 rel:',len(b),b[:12])
