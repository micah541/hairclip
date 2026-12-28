"""row by row: out4 (before the fix round) against out5 (after)"""
import json,glob,os; D=os.path.dirname(os.path.abspath(__file__))+'/../'; g=lambda n:{os.path.basename(f):json.load(open(f))['rows'] for f in glob.glob(D+n+'/*.json') if 'SUMMARY' not in f}; a,b=g('out4'),g('out5'); print('files',len(a),len(b),sorted(set(a)^set(b))); n=0; st=[]; val=[]; rm=[]
for f in sorted(set(a)&set(b)):
    assert [r['field'] for r in a[f]]==[r['field'] for r in b[f]],f
    for x,y in zip(a[f],b[f]):
        n+=1; assert x['lean']==y['lean']
        if x['status']!=y['status']: st.append((f,x['field'],x['status'],y['status']))
        if (x['own_lo'],x['own_hi'])!=(y['own_lo'],y['own_hi']): val.append((f,x['field'],x['own_hi'],y['own_hi']))
        p,q=x.get('room_rel'),y.get('room_rel')
        if p!=q: rm.append((abs(p-q)/abs(p) if p and q is not None else 9,x['field'],p,q))
print('rows',n,'status changed',st,'values changed',len(val),val[:12],'rooms changed',len(rm),'largest relative change',sorted(rm)[-3:])
c,d=[json.load(open(D+p)) for p in('../S1LINK/out/cells.json','out/cells.json')] if os.path.exists(D+'out/cells.json') else (0,0)
if c: R=lambda z:[(r['field'],r['status'],r.get('own'),r.get('lean')) for r in (z['rows'] if isinstance(z,dict) else z)]; k=[r[1] for r in R(d)]; print('cells rows',len(k),{s:k.count(s) for s in set(k)},'identical to S1LINK',R(c)==R(d))
from flint import arb,ctx; ctx.prec=200; bad=[]; m=0
for f in a:
    for x,y in zip(a[f],b[f]):
        if x['own_lo'] and x['own_hi'] and (x['own_lo'],x['own_hi'])!=(y['own_lo'],y['own_hi']):
            m+=1; u=[arb(x['own_lo']),arb(x['own_hi']),arb(y['own_lo']),arb(y['own_hi'])]
            if bool(u[0]>u[3]) or bool(u[2]>u[1]): bad.append((f,x['field'],x['own_lo'],x['own_hi'],y['own_lo'],y['own_hi']))
print('changed rows with both ends',m,'intervals [lo,hi] before/after disjoint:',bad)
