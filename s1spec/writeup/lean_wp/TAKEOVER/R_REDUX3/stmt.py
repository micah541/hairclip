import re,sys
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
def rd(f):
    s=open(L+f).read(); s=re.sub(r'/-.*?-/','',s,flags=re.S); return re.sub(r'--[^\n]*','',s)
def thm(f,n):
    s=rd(f); i=s.index('theorem '+n); return s[i:s.index(':=',s.index('EndgameConclusion',i))]
def split(t):
    i=t.index('∃ b2'); return ' '.join(t[:i].split()),' '.join(t[i:].split())
T={n:split(thm(f,n)) for n,f in [('hairclip_blowup_finiteFH','P2W6/Combined.lean'),('hairclip_blowup_finiteFI','Redux2/Main.lean'),('hairclip_blowup_finiteFJ','Redux3/Main.lean'),('hairclip_blowup_finiteFK','Redux3/MainK.lean')]}
b=T['hairclip_blowup_finiteFH'][1]
for n,(p,c) in T.items(): print(n,c==b,p)
def struct(f,n):
    s=rd(f); m=re.search(r'structure '+n+r'\b.*?where\n(.*?)(?=\n\n|\nend |\ntheorem|\nstructure|\Z)',s,re.S)
    body=m.group(1); d={}
    for x in re.split(r'\n  (?=[A-Za-z_0-9\']+ :)','\n'+body):
        if ':' in x:
            k,v=x.split(':',1); d[k.strip()]=' '.join(v.split())
    return d
def cmp(a,b,na):
    print('---',na,len(a),len(b),'same',sum(a.get(k)==b.get(k) for k in a))
    for k in list(a)+[k for k in b if k not in a]:
        if a.get(k)!=b.get(k): print('  ',k,'|',a.get(k),'|=>|',b.get(k))
cmp(struct('Redux2/Main.lean','Cert2I'),struct('Redux3/MainK.lean','Cert2K'),'Cert2I->K')
cmp(struct('Redux2/Main.lean','Cert3I'),struct('Redux3/Main.lean','Cert3J'),'Cert3I->J')
cmp(struct('Redux3/Main.lean','Cert3J'),struct('Redux3/MainK.lean','Cert3K'),'Cert3J->K')
cmp(struct('Redux2/EITab.lean','NumEITF'),struct('Redux3/Squares.lean','NumEITS'),'NumEIT')
cmp(struct('Flux3/ShellNum.lean','FluxShellNum'),struct('Redux3/Squares.lean','FluxShellNumS'),'FluxShellNum')
