"""recursive enumeration of premise structures from Lean text: fields whose type mentions another structure/Prop-def are descended; prints each structure once with its fields and the number of SUMMARY rows naming the field"""
import re,os,json,collections,sys
R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; I='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/out/SUMMARY.json'
rows=[r['field'] for r in json.load(open(I))['rows']]
def strip(s): 
    s=re.sub(r'/-.*?-/','',s,flags=re.S); return re.sub(r'--[^\n]*','',s)
S={};P={}
for d,_,fs in os.walk(R):
    for f in fs:
        if not f.endswith('.lean'): continue
        s=strip(open(d+'/'+f,encoding='utf-8').read())
        for b in re.split(r'\n(?=\S)',s):
            m=re.match(r'(?:noncomputable )?structure (\S+)(.*)',b,re.S)
            if m:
                body=m[2]; ext=re.search(r'extends ([^\n]*?)(?: where|$)',body); w=re.split(r'\bwhere\b',body,maxsplit=1); w=w[1] if len(w)>1 else ''
                fl=re.split(r'\n  (?=[^\s(∀∃|]\S*(?: \S+)* :(?!=))',w); S.setdefault(m[1],[]).append((f,ext[1] if ext else '',[x.strip() for x in fl if x.strip()])); continue
            m=re.match(r'(?:noncomputable )?def (\S+)((?:(?!:=).)*): Prop :=(.*)',b,re.S)
            if m: P.setdefault(m[1],[]).append((f,m[3].strip()))
seen=set()
def go(n,ind=0):
    n0=n.split('.')[-1]
    if n0 in seen: return
    seen.add(n0)
    for f,ext,fl in S.get(n0,[]):
        print('  '*ind+f'== {n0} [{f}] fields {len(fl)} extends {ext}')
        for x in ext.split(','): 
            if x.strip(): go(x.split()[0],ind+1)
        for x in fl:
            nm,_,ty=x.partition(' :'); subs=[z for z in dict.fromkeys(re.findall(r"[A-Z][\w'.]*",ty)) if z.split('.')[-1] in S or z.split('.')[-1] in P]
            for q in nm.split():
                c=sum(1 for r in rows if re.search(r'(?<![\w])'+re.escape(q)+r'(?![A-Za-z0-9_\'])',r))
                if c==0: print('  '*ind+'  - no row:',q,':',' '.join(ty.split())[:170],subs[:4])
            for z in subs: go(z,ind+1)
    for f,b in P.get(n0,[]) if n0 not in S else []:
        c=sum(1 for r in rows if n0 in r); subs=[z for z in dict.fromkeys(re.findall(r"[A-Z][\w'.]*",b)) if z.split('.')[-1] in S or z.split('.')[-1] in P]
        print('  '*ind+f'== def {n0} [{f}] rows {c}'); 
        for z in subs: go(z,ind+1)
for r in ('Cert1_ShrinkerS1L','Cert2_LinearCoercivityL','Cert3_PointwiseTablesL'): go(r)
