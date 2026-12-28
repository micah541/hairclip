import json,re
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
c={r['slab']:r for r in json.load(open(H+'P2CERT/out/c4l.json'))['rows']}; c1={}
for l in open(H+'P2CERT/out/c1_run1.jsonl'): r=json.loads(l); c1[r['slab']]=r['norms']
def hi(s):
    m=re.match(r'\[(\S+) \+/- (\S+)\]',s) or re.match(r'\[()\+/- (\S+)\]',s)
    return (float(m[1] or 0)+float(m[2])) if m else float(s)
best={}
for l in open(H+'R_GROUPB/out/r2.jsonl'):
    r=json.loads(l); b=best.setdefault(r['slab'],{})
    for k in ('gk','kk2','gx','q1','R2','the+pi','Ik0','Ik1','Ik2'): b[k]=max(b.get(k,-1),abs(hi(r[k])) if k=='the+pi' else hi(r[k]))
for i,b in best.items():
    G=c[i]['G']; 
    for k in ('gk','kk2','gx','R2'): print(i,k,'own max over s',b[k],'program',G[k],'ratio %.6f'%(float(G[k])/b[k]))
    print(i,'q1+q2 own',b['q1']+float(c[i]['q2']),'qJ',G['qJ'],'ratio %.5f'%(float(G['qJ'])/(b['q1']+float(c[i]['q2']))),'the+pi',b['the+pi'])
    for m in (0,1,2): print(i,f'H{m} program',c1[i][f'H{m}'],' 4 Ik/kappa^2 (kappa=19.2):',2*b[f'Ik{m}']**.5/19.2, 'implied kappa',2*b[f'Ik{m}']**.5/float(c1[i][f'H{m}']))
