import re,os,sys
def strip_(s):
    return re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))
def closure(LR,roots,topmods):
    """full-name dependency closure of the definitions in `roots`, over the import closure of `topmods`. Returns (done, amb): done: full name -> (module, text);
    amb: (token, full name) for tokens that could not be resolved by namespace/open/field rules although an imported definition has the same last component"""
    P=lambda m:LR+m.replace('.','/')+'.lean'; T={}; st=list(topmods); IMP={}
    while st:
        m=st.pop()
        if m in T or not os.path.exists(P(m)): continue
        raw=open(P(m),encoding='utf-8').read(); IMP[m]=re.findall(r'^(?:public )?import (CWFlow\S+)',raw,re.M); T[m]=strip_(raw); st+=IMP[m]
    allimp={}
    def imps(m):
        if m not in allimp:
            s=set(); q=[m]
            while q:
                x=q.pop()
                if x in s or x not in T: continue
                s.add(x); q+=IMP[x]
            allimp[m]=s
        return allimp[m]
    D={}; BY={}; OP={}
    for m,t in T.items():
        ns=[]; o=set()
        for l in re.findall(r'^open (?:scoped )?((?:[^\n]|\n[ \t])*)',t,re.M): o|=set(re.sub(r'\(.*?\)|\bin\b','',l).split())
        OP[m]=o
        for x in re.finditer(r'^(namespace|end|section)\b ?(\S*)|^(?:noncomputable |@\[[^\]]*\]\s*|private |protected |irreducible_def )*(def|structure|abbrev|inductive|instance|class|irreducible_def) (\S+)(.*?)(?=^\S|\Z)|^noncomputable section',t,re.M|re.S):
            if x[0].startswith('noncomputable section'): ns.append(('s','')); continue
            if x[1]=='namespace': ns.append(('n',x[2]))
            elif x[1]=='section': ns.append(('s',x[2]))
            elif x[1]=='end':
                if ns: ns.pop()
            elif x[3]:
                q='.'.join([b for a,b in ns if a=='n']+[x[4]]); D.setdefault(q,(m,x[0])); BY.setdefault(x[4].split('.')[-1],[]).append(q)
    done={}; amb=set(); need=list(roots); miss=[r for r in roots if r not in D]; assert not miss,miss
    while need:
        q=need.pop()
        if q in done: continue
        m,b=D[q]; done[q]=(m,b); n=q.split('.')[:-1]; pre=['.'.join(n[:i]) for i in range(len(n),-1,-1)]; im=imps(m)
        for w in set(re.findall(r"[A-Za-z_α-ωΑ-Ωζψχ][\w'₀-₉α-ωΑ-Ω]*(?:\.[\w'₀-₉α-ωΑ-Ω]+)*",b)):
            parts=w.split('.'); hit=set(); cand=set()
            for k in range(1,len(parts)+1):          # a dotted token may be name.field.field
                pw='.'.join(parts[:k])
                for qq in BY.get(parts[k-1],[]):
                    if D[qq][0] not in im or qq==q: continue
                    ok=any(qq=='.'.join(z for z in (p,x,pw) if z) for p in pre for x in [''] + sorted(OP[m]))
                    if ok: hit.add(qq)
                    elif k>1: hit.add(qq) if True else None      # field notation: every definition with that last name
                    else: cand.add(qq)
            need+=[z for z in hit if z not in done]
            if not hit: amb|={(w,z) for z in cand}
    return done,amb,len(T)
