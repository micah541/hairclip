"""For every decimal of the two texts not covered by check_numbers.json: nearest value in the step-4 JSON files (value match, not key match).
python3 -I scan.py -> scan.json ; classes: near = agrees within 1 unit of the last printed digit; none = no such value."""
import json,re,os,glob,bisect,math
S='/home/claude/s1spec/'; P=S+'step4/p2/'
fs=[]
for d in ('step4/t2','step4/t3','step4/t3/p1','step4/t7','step4/p2/out','step4/p2/out/h1slab','step4/p2/v43/out','step4/p2/t6c','step4/p2/t7','step4/p2/t8se/constants','step4/p2/out_v33','step4/p2/out_v38','step4/p2/out_v38/iface','step4/p2/out_v40','step4/p2/out_v42','step3nl_v4c_premises/out','writeup/step4_proof_v4/checks','step4/t1','step4/t1/polished_v2','step4/p2/v43/down/final/res/step4/p2/out','step4/p2/v43/down/final/res/step4/p2/t8se/constants','step4/t6','step4/p2/h6','step4/p2/t9h'):
    for f in glob.glob(S+d+'/*.json'):
        if os.path.getsize(f)<20e6 and 'manifest' not in f and 'check_numbers' not in f: fs.append(f)
V=[]
def w(o,p,f):
    if isinstance(o,dict):
        for k,v in o.items(): w(v,p+'/'+str(k)[:40],f)
    elif isinstance(o,list):
        for i,v in enumerate(o[:400]): w(v,p+'/'+str(i),f)
    elif isinstance(o,bool) or o is None: pass
    else:
        try: x=abs(float(o))
        except Exception: return
        if x and math.isfinite(x) and len(V)<12000000: V.append((x,f,p))
for f in fs:
    try: w(json.load(open(f)),'',f)
    except Exception as e: print('skip',f,e)
V.sort(key=lambda t:t[0]); X=[v[0] for v in V]; print(len(fs),'files',len(V),'values')
d=json.load(open(S+'writeup/step4_proof_v4/checks/check_numbers.json')); out=[]
pat=re.compile(r'(\d+\.\d+)(?:\\cdot10\^(?:\{(-?\d+)\}|(\d)))?')
for t,k in (('step4_proof_v4/step4_proof_v4.tex','S'),('c1_v45/C1_identification_v45.tex','C')):
    L={r['literal'] for r in d['rows'] if r['doc']==k}; seen=set()
    for n,l in enumerate(open(S+'writeup/'+t).read().split('\n'),1):
        if n<75 and k=='S': continue
        for m in pat.finditer(l):
            s=m.group(0)
            if s in L or s in seen: continue
            seen.add(s); a=m.group(1); e=int(m.group(2) or m.group(3) or 0); x=float(a)*10.0**e; u=10.0**(e-len(a.split('.')[1]))*1.0001
            i=bisect.bisect_left(X,x-u); j=bisect.bisect_right(X,x+u)
            sig=len(a.replace('.','').lstrip('0'))
            hits=[(V[q][1].replace(S,''),V[q][2],V[q][0]) for q in range(i,min(j,i+400))]
            out.append(dict(doc=k,line=n,lit=s,sig=sig,nhit=j-i,hits=hits[:6],ctx=l[max(0,m.start()-70):m.end()+30]))
json.dump(out,open('scan.json','w'),indent=0)
non=[o for o in out if o['nhit']==0]; print(len(out),'literals',len(non),'without a match')
for o in non: print(o['doc'],o['line'],o['lit'],'|',o['ctx'])
