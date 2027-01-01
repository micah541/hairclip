"""independent re-read of every program row that coverage_FI.json uses: exists, PASS, own numbers satisfy it, freshness of recorded inputs"""
import json,collections,re,os,hashlib
from fractions import Fraction as F
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
c=json.load(open(T+'REDUX2/out/coverage_FI.json'))['rows']; cache={}
def num(s,up):
    if s is None: return None
    s=str(s); m=re.fullmatch(r'\[(?:(\S+) )?\+/- (\S+)\]',s)
    try: return (F(m[1] or 0)+(1 if up else -1)*F(m[2])) if m else F(s)
    except Exception: return None
st=collections.Counter(); nov=[]; bad=[]; thin=[]
for r in c:
    for o in r['output']:
        if o not in cache: cache[o]=json.load(open(T+o))
    for n in r['rows']:
        hit=[x for o in r['output'] for x in cache[o].get('rows',[]) if isinstance(x,dict) and x.get('field')==n]
        if not hit: st['no row object']+=1; nov.append((r['structure'],r['clause'],n,'no object')); continue
        for x in hit:
            hi=num(x.get('own_hi'),1); lo=num(x.get('own_lo'),0); l=num(x.get('lean'),1); s=x.get('sense','<=')
            if l is None or (hi is None and s!='>=') or (lo is None and s=='>='): st['status only']+=1; nov.append((r['structure'],r['clause'],n,str(x.get('note'))[:110])); continue
            ok=(hi<=l) if s!='>=' else lo>=l; st['numbers ok' if ok else 'numbers NOT ok']+=1
            if not ok: bad.append((n,float(hi) if hi is not None else None,float(l),x['status'],o,str(x.get('note'))[:100]))
            elif l: thin.append((abs(float((l-(hi if s!='>=' else lo))/l)),n))
print(st); print('BAD'); [print(b) for b in bad]; print('STATUS ONLY'); [print(x) for x in nov]
print('THIN'); [print('%.2e %s'%z) for z in sorted(set(thin))[:45]]
print('INPUT FRESHNESS'); R='/mnt/c/Users/micahw/hairclip/'; ch=collections.Counter()
for o,j in cache.items():
    _a=j.get('args'); inp=(_a if isinstance(_a,dict) else {}).get('inputs') or j.get('inputs') or {}
    for p,h in (inp.items() if isinstance(inp,dict) else []):
        h=h if isinstance(h,str) else (h.get('sha256') if isinstance(h,dict) else None); q=p if os.path.isabs(p) else next((d+p for d in (T,R,T+'S1FINE/scripts/',T+'REDUX2/scripts/',R+'lean/CWFlow/Hairclip/',R+'lean/') if os.path.exists(d+p)),None)
        if not q or not os.path.exists(q): ch['missing']+=1; print('missing',o,p); continue
        if q not in cache_h if (cache_h:=globals().setdefault('cache_h',{})) is not None else 0: cache_h[q]=hashlib.sha256(open(q,'rb').read()).hexdigest()
        ok=cache_h[q].startswith(h or 'x'); ch['same' if ok else 'changed']+=1
        if not ok: print('changed',o,p)
    if not inp: ch['no inputs recorded']+=1; print('no inputs',o,list(j)[:8])
print(ch)
