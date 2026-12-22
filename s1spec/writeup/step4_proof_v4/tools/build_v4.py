"""Build step4_proof_v4.tex from step4_proof_v3.tex: exact-match, once-only edits by v3 line number."""
import hashlib, os, sys
T=os.path.dirname(os.path.abspath(__file__)); SRC='/home/claude/s1spec/writeup/step4_proof_v3/step4_proof_v3.tex'
raw=open(SRC,encoding='utf-8').read()
assert hashlib.sha256(raw.encode()).hexdigest()=='e86830902f06279da3d540154d77046aabcfb8442bf979f4c166b52ba1a7202a'
L=[None]+raw.split('\n')
def F(n): return open(f'{T}/frag/{n}',encoding='utf-8').read().rstrip('\n')
E=dict(S=[],RG={},INS={}); n=0
for f in ('edits_A.py','edits_B.py'):
    if not os.path.exists(f'{T}/{f}'): continue
    g=dict(F=F); exec(compile(open(f'{T}/{f}',encoding='utf-8').read(),f,'exec'),g)
    E['S']+=g['S']
    for k in('RG','INS'):
        assert not set(E[k])&set(g[k]); E[k].update(g[k])
bad=0; dead=set()
for a,b in E['RG']:
    for i in range(a,b+1): assert i not in dead,i; dead.add(i)
for l,o,w in E['S']:
    if l in dead or L[l].count(o)!=1: print('BAD',l,'dead' if l in dead else L[l].count(o),o[:90]); bad+=1; continue
    L[l]=L[l].replace(o,w)
if bad: sys.exit(1)
out=[]; i=1
st={a:(b,t) for (a,b),t in E['RG'].items()}
while i<len(L):
    if i in st: b,t=st[i]; out.append(t); i=b
    else: out.append(L[i])
    if i in E['INS']: out.append(E['INS'][i])
    i+=1
TX='\n'.join(out)
g={}; exec(compile(open(f'{T}/edits_C.py',encoding='utf-8').read(),'edits_C.py','exec'),g); nb=0
for o,w,c in g['R2']:
    if TX.count(o)!=c: print('BAD2',TX.count(o),c,o[:110]); nb+=1; continue
    TX=TX.replace(o,w)
if nb: sys.exit(1)
def cut(a,b,keep=''):
    """remove a...b (inclusive); return the text in between"""
    global TX
    assert TX.count(a)==1 and TX.count(b)==1,(a,b); i=TX.index(a); j=TX.index(b,i); s=TX[i+len(a):j]; TX=TX[:i]+keep+TX[j+len(b):]; return s
GAL=cut('@@GAL@@','@@GALEND@@'); assert 'lem:gal' in GAL
TX=TX.replace('@@GALTEXT@@',GAL.strip('\n'))
TX=TX.replace('@@LAMT@@',F('lamt.tex'))
a=r'\noindent\emph{What remains a hand estimate} \tH.'; i=TX.index(a); j=TX.index('\n',i); TX=TX[:i]+TX[j+1:].lstrip('\n')
cut('@@CUT101@@','@@CUT101END@@',keep=r"every clause of Theorem~4(c), at every good time of slab~180. The cone time ratio (Lemma~O H7) is in \S\ref{ss:LOjets}.")
assert '@@' not in TX
# Table tab:hashes: one entry per row, in two stacked blocks
i=TX.index(r'\begin{tabular}{@{}ll|ll@{}}\toprule'); j=TX.index(r'\end{tabular}',i); rows=[r.strip() for r in TX[i+len(r'\begin{tabular}{@{}ll|ll@{}}\toprule'):j].replace(r'\bottomrule','').split(r'\\') if r.strip()]
A=[]; B=[]
for r in rows:
    c=[x.strip() for x in r.split('&')]; assert len(c)==4,r; A.append(c[:2]); B+= [c[2:]] if c[2] else []
R_=lambda L: '\n'.join(' & '.join(x)+r'\\' for x in L)
TX=TX[:i]+r'\begin{tabular}{@{}l@{\qquad}l@{}}\toprule'+'\n'+R_(A)+r'\midrule'+'\n'+R_(B)+r'\bottomrule'+TX[j:]
open(f'{T}/../step4_proof_v4.tex','w',encoding='utf-8').write(TX)
print('ok',len(E['S']),'edits',len(E['RG']),'blocks')
