import os,re
B='.lake/build/lib/lean/'; seen={}; bad=[]
def t(m):
    p=B+m.replace('.','/')+'.olean'; return os.path.getmtime(p) if os.path.exists(p) else None
def go(m):
    if m in seen: return
    seen[m]=1; s=m.replace('.','/')+'.lean'
    if not os.path.exists(s): return
    a=t(m); 
    if a is None: bad.append(('no olean',m)); return
    if os.path.getmtime(s)>a: bad.append(('source newer',m))
    for i in re.findall(r'^import (CWFlow\S*)',open(s,encoding='utf-8').read(),re.M):
        if os.path.exists(i.replace('.','/')+'.lean'):
            b=t(i)
            if b is not None and b>a+1: bad.append(('import olean newer',m,i,round((b-a)/60)))
            go(i)
go('CWFlow.Hairclip.Redux2.Main'); print(len(seen)); [print(b) for b in bad]
