"""leantags43.py: every @cert tag in the Lean tree whose file is an output that changed in down/final (or a manifest summary of it): literal against the v43 value -> out/leantags43.json"""
import re, os, json
R='/home/claude/'; N='/home/claude/s1spec/step4/p2/v43/down/final/res/'; L='/mnt/c/Users/micahw/hairclip/lean/CWFlow'
from fractions import Fraction as F
new={}
for t,b in (('step4','s1spec/step4/'),('lw','s1spec/writeup/lean_wp/')):
    for r,_,fs in os.walk(N+t):
        for f in fs: p=os.path.join(r,f); new[b+os.path.relpath(p,N+t)]=p
def get(o,k):
    ks=k.split('.'); i=0
    while i<len(ks):
        if isinstance(o,list): o=o[int(ks[i])]; i+=1; continue
        for j in range(len(ks),i,-1):
            if '.'.join(ks[i:j]) in o: o=o['.'.join(ks[i:j])]; i=j; break
        else: raise KeyError(k)
    return o
rows=[]; files={}
for r,_,fs in os.walk(L):
    for f in fs:
        if f.endswith('.lean'):
            for m in re.finditer(r'@cert\s+([^`]*)`', open(os.path.join(r,f)).read()):
                d=dict(re.findall(r'(\w+)=(\S+)',m.group(1))); fl=d.get('file','')
                files[fl]=files.get(fl,0)+1
                if fl in new:
                    try: v=get(json.load(open(new[fl])),d['key']); o=get(json.load(open(R+fl)),d['key'])
                    except Exception as e: rows.append((f,fl,d.get('key'),'unread '+repr(e)[:60])); continue
                    try: ok = F(v)<=F(d['lit']) if d['dir']=='up' else F(v)>=F(d['lit'])
                    except Exception as e: ok='? '+repr(e)[:40]
                    rows.append((f,fl,d['key'],d['lit'],o,v,ok))
for x in rows: print(x)
man={k:v for k,v in files.items() if 'manifest' in k or 'step4' in k}; print(man)
json.dump(dict(rows=rows,other_step4_files=man),open('/home/claude/s1spec/step4/p2/v43/out/leantags43.json','w'),indent=1,default=str)
