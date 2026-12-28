"""rows of this run (out5/, or argv[1]) against S1LINK/out/SUMMARY.json: same fields, status; thinnest rows; one code version. cells.py (25 rows, own table of the Lean text) does not read the profile and is not rerun."""
import json,glob,os,sys; D=os.path.dirname(os.path.abspath(__file__)); N=sys.argv[1] if len(sys.argv)>1 else 'out5'; M={}; V={}; DA={}
for f in sorted(glob.glob(D+'/../'+N+'/*.json'),key=os.path.getmtime):
    b=os.path.basename(f)
    if b.startswith('tubecheck') or b in('SUMMARY.json','nl0_rem_near.json'): continue
    d=json.load(open(f)); v=d['versions']; V.setdefault(v['code_all'],[]).append(b)
    for z,h in v['data'].items(): DA.setdefault(z,set()).add(h)
    for r in d['rows']:
        k=r['field']; r['file']=b
        if k not in M or M[k]['status'] not in('PASS','FAIL','HAND') or r['status']=='FAIL': M[k]=r
O={r['field']:r for r in json.load(open(D+'/../../S1LINK/out/SUMMARY.json'))['rows']}
C={k for k,r in O.items() if r['file']=='cells.json'}; print('here',len(M),'S1LINK',len(O),'of these cells',len(C)); print('missing',sorted((k,O[k]['file']) for k in set(O)-set(M)-C)); print('extra',sorted(set(M)-set(O)))
print('not PASS',[(k,r['status'],r['own_hi'],r['lean']) for k,r in M.items() if r['status']!='PASS']); print('lean literal changed',[k for k in M if k in O and M[k]['lean']!=O[k]['lean']])
room=lambda r:r.get('room_rel')
L=sorted((room(r),k) for k,r in M.items() if room(r) is not None and r['status']=='PASS'); L0=[z for z in L if z[0]<=0]; print('rooms <=0 (rows judged by another test, see note; same as before):',len(L0),'changed:',[k for a,k in L0 if k not in O or abs(a-(room(O[k]) or 0))>1e-9]); L=[z for z in L if z[0]>1e-25]; X=sorted(((room(O[k])-a)/room(O[k]),k) for a,k in L if k in O and (room(O[k]) or 0)>0); print('largest relative loss of room',[('%.1e'%a,k) for a,k in X[-6:]]); print('thinnest'); [print('  %.2e %s  before %.2e'%(a,k,room(O[k]) if k in O and room(O[k]) is not None else -1)) for a,k in L[:25]]
print('versions',{k[:12]:len(v) for k,v in V.items()},{k:sorted(h[:12] for h in v) for k,v in DA.items()})
T={}
for r in M.values(): T[r['status']]=T.get(r['status'],0)+1
print('total',T); assert len(V)==1 and all(len(v)==1 for v in DA.values())
json.dump(dict(source='profile: data/prof_A.pkl (scripts/proffine.py from the Lean theorem S1_fine, S1Fine/Final.lean); f3: data/adj_A.pkl (scripts/f3fine.py from the Lean definition F3Ex/Adj.lean and the same profile). chain.py and S1LINK/data are not used.',code_all=list(V),data={k:sorted(v) for k,v in DA.items()},total=T,rows=list(M.values())),open(D+'/../'+N+'/SUMMARY.json','w'),indent=0)
