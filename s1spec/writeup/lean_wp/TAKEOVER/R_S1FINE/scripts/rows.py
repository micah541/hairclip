import json,glob,os,collections
D='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/out4/'
R=[];
for f in sorted(glob.glob(D+'*.json')):
    d=json.load(open(f))
    print(os.path.basename(f),d['counts'],d['env'],d['versions']['code_all'][:8],d['args']['prec'],{k:v[:8] for k,v in d['versions']['data'].items()})
    for r in d['rows']: r['file']=os.path.basename(f); R.append(r)
c=collections.defaultdict(list)
for r in R: c[r['field']].append(r)
print(len(R),len(c))
for k,v in c.items():
    if len(set(r['status'] for r in v))>1: print('MIXED',k,[(r['file'],r['status'],r['own_hi']) for r in v])
print('nan rows',[(r['field'],r['own_lo'],r['own_hi']) for r in R if any('nan' in str(r[z]) or 'inf' in str(r[z]) for z in('own_lo','own_hi'))])
z=[r for r in R if r['status']=='PASS' and r.get('room_rel') is not None and r['room_rel']<=0]
print('rooms<=0',len(z)); 
for r in z[:400]: print(r['file'],r['field'],r['own_lo'],r['own_hi'],r['lean'],r['sense'],'%.1e'%r['room_rel'],r['note'][:60])
n=[r for r in R if r['status']=='PASS' and r.get('room_rel') is None]; print('no room',len(n))
for r in n[:400]: print('  NR',r['file'],r['field'],r['own_lo'],r['own_hi'],r['lean'],r['note'][:70])
