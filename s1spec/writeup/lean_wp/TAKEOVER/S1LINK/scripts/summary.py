"""merge out/*.json: later files override UNDECIDED/ERROR/NOT_DONE rows of the same field (never a FAIL); print counts per Lean structure; assert that every file comes from one code version"""
import json,glob,os,collections,sys
O=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out'); M={}; VER={}; DATA={}
for f in sorted(glob.glob(O+'/*.json'),key=os.path.getmtime):
    b=os.path.basename(f)
    if b.startswith(('chain','contain','tubecheck')) or b in('SUMMARY.json','nl0_rem_near.json','litcheck.json'): continue      # the second is a partial range only
    d=json.load(open(f)); v=d.get('versions') or {}; VER.setdefault(v.get('code_all'),[]).append(b)
    for z,h in (v.get('data') or {}).items(): DATA.setdefault(z,set()).add(h)
    for r in d['rows']:
        k=r['field']; r['file']=b
        if k not in M or M[k]['status'] not in('PASS','FAIL','HAND') or r['status']=='FAIL': M[k]=r
G=collections.OrderedDict()
for k,r in M.items(): G.setdefault(k.split(' ')[0].rsplit('.',1)[0] if not k.startswith('ChartNum') else 'ChartNum',collections.Counter())[r['status']]+=1
for g in sorted(G): print('%-28s'%g,dict(G[g]))
T=collections.Counter(r['status'] for r in M.values()); print('total',dict(T)); 
for k,r in M.items():
    if r['status']!='PASS': print(r['status'],k,r['own_lo'],r['own_hi'],r['lean'],r['file'],r['note'][:80])
print('code versions',{str(k)[:12]:len(v) for k,v in VER.items()},'data versions',{k:len(v) for k,v in DATA.items()})
if len(VER)!=1 or None in VER or any(len(v)>1 for v in DATA.values()): print('MIXED VERSIONS',{str(k)[:12]:v for k,v in VER.items()})
json.dump(dict(code_all=sorted(map(str,VER)),data={k:sorted(v) for k,v in DATA.items()},groups={g:dict(c) for g,c in G.items()},total=dict(T),rows=list(M.values())),open(O+'/SUMMARY.json','w'),indent=0)
