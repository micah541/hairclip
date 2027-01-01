import json,os,hashlib,collections
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; L=T+'../../../../lean/CWFlow/Hairclip/'
c=json.load(open(T+'REDUX2/out/coverage_FI.json'))['rows']; h={}; n=collections.Counter(); seen=set()
def H(p):
    if p not in h: h[p]=hashlib.sha256(open(p,'rb').read()).hexdigest() if os.path.exists(p) else 'missing'
    return h[p]
where={'prof_A.pkl':T+'S1FINE/data/prof_A.pkl','adj_A.pkl':T+'S1FINE/data/adj_A.pkl'}
for o in sorted({o for r in c for o in r['output']}):
    j=json.load(open(T+o)); v=j.get('versions') if isinstance(j,dict) else None
    if not v: print('no versions',o); n['none']+=1; continue
    for k,d,b in (('code',T+'S1FINE/scripts/',0),('data',None,0),('lean',L,0)):
        for f,s in (v.get(k) or {}).items():
            p=where.get(f,T+'S1FINE/data/'+f) if k=='data' else d+f; ok=H(p)==s; n[k+(' same' if ok else ' CHANGED')]+=1
            if not ok and (o,f) not in seen: seen.add((o,f)); print('changed' if H(p)!='missing' else 'missing',o,k,f)
print(n)
