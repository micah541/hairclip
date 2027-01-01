# own closure: qualified-name resolution is approximated by import closure of Redux3/MainK premises; lists defs with if/max/min/sSup/piecewise/floor/match on reals
import re,os
R='/mnt/c/Users/micahw/hairclip/lean/'; ROOT=R+'CWFlow/Hairclip/'
def strip(s): return re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))
seen=set(); st=['CWFlow.Hairclip.Redux2.Main','CWFlow.Hairclip.Redux3.Squares']
# restrict to imports actually holding definitions: full import closure
while st:
    m=st.pop()
    if m in seen: continue
    p=R+m.replace('.','/')+'.lean'
    if not os.path.exists(p): continue
    seen.add(m); st+=re.findall(r'^(?:public )?import (CWFlow\S+)',open(p).read(),re.M)
defs={}
for m in seen:
    f=m[len('CWFlow.'):]; t=strip(open(R+m.replace('.','/')+'.lean').read())
    ns=[];cur=None
    for mm in re.finditer(r'^(namespace|end|section) ?(\S*)|^(?:noncomputable |@\[[^\]]*\] |private |protected )*(def|structure|abbrev|inductive) (\S+)(.*?)(?=^\S|\Z)',t,re.M|re.S):
        if mm[1]=='namespace': ns.append(('n',mm[2]))
        elif mm[1]=='section': ns.append(('s',mm[2]))
        elif mm[1]=='end':
            if ns: ns.pop()
        else:
            q='.'.join([x for k,x in ns if k=='n']+[mm[4]])
            defs.setdefault(mm[4].split('.')[-1],[]).append((q,m,mm[0]))
need=['CWFlow.Hairclip.Main.Cert1I','CWFlow.Hairclip.Main.Cert2K','CWFlow.Hairclip.Main.Cert3K']
import sys
byq={q:(m,b) for L in defs.values() for q,m,b in L}
opens={}
def imports(m,c={}):
    if m in c: return c[m]
    s=set(); st=[m]
    while st:
        x=st.pop()
        if x in s: continue
        p=R+x.replace('.','/')+'.lean'
        if not os.path.exists(p): continue
        s.add(x); st+=re.findall(r'^(?:public )?import (CWFlow\S+)',open(p).read(),re.M)
    c[m]=s; return s
txt={}
def openns(m,q):
    if m not in txt:
        t=strip(open(R+m.replace('.','/')+'.lean').read()); o=set()
        for l in re.findall(r'^open (?:scoped )?([^\n]*?)(?: in)?$',t,re.M): o|=set(re.sub(r'\(.*?\)','',l).split())
        txt[m]=o
    n=q.split('.')[:-1]; pre=['.'.join(n[:i]) for i in range(len(n),-1,-1)]
    return pre,txt[m]
def resolve(w,m,q):
    pre,o=openns(m,q); c=[]
    base=w.split('.')[-1]
    for qq,mm,b in defs.get(base,[]):
        if mm not in imports(m): continue
        for p in pre:
            if qq==(p+'.'+w if p else w): c.append(qq)
            for x in o:
                for p2 in pre:
                    if qq=='.'.join(z for z in (p2,x,w) if z): c.append(qq)
        # field notation D.f / x.f
        if '.' in w and not c and qq.endswith('.'+base): c.append(qq)
    return set(c)
done={}; need=[q for q in byq if q in ('CWFlow.Hairclip.Main.Cert1I','CWFlow.Hairclip.Main.Cert2I','CWFlow.Hairclip.Main.Cert3I','CWFlow.Hairclip.Redux3.NumEITS','CWFlow.Hairclip.Redux3.FluxShellNumS')]
print(need,len(byq))
while need:
    q=need.pop()
    if q in done: continue
    m,b=byq[q]; done[q]=(m,b)
    for w in set(re.findall(r"[A-Za-z_α-ωΑ-Ωζψχ][\w'₀-₉α-ωΑ-Ω]*(?:\.[\w'₀-₉α-ωΑ-Ω]+)*",b)): need+=[z for z in resolve(w,m,q) if z not in done]
print('closure',len(done),'defs in',len({m for m,_ in done.values()}),'files')
for q,(m,b) in sorted(done.items()):
    bb=b
    k=[w for w in ('if ','max ','min ','sSup','iSup','piecewise','indicator','⌊','sign','Ioo','Ico','Ioc','Ici','Iio','Ioi','iteratedDeriv','deriv ','Real.sqrt','√','log','arctan','Classical','choose') if re.search(r'(?<![\w])'+re.escape(w) if w[0].isalpha() else re.escape(w),bb)]
    if any(x in k for x in ('if ','max ','min ','sSup','iSup','piecewise','indicator','⌊','sign','Ico','Ioc','Ioo','Ici','Iio','Ioi')): print(q,'|',m.replace('CWFlow.Hairclip.',''),'|',k)
import json; json.dump({q:[m,b] for q,(m,b) in done.items()},open('/tmp/claude-1000/s/232534144914/scratchpad/clo.json','w'))
