"""coverage_FI.py : every clause of Cert1I, Cert2I, Cert3I (premises hC1..hC3 of hairclip_blowup_finiteFI) -> rows of a program output, with status.
Field names are read from the Lean text of each structure; a field without a row, a row that does not PASS, or a field in the exact Lean form still taken
from a superseded S1FINE row is an error.  Output REDUX2/out/coverage_FI.json, .tsv; exit code 1 if anything is missing."""
import sys,os,re,json,glob,hashlib
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')+'/'; sys.path.insert(0,T+'S1FINE/scripts'); sys.dont_write_bytecode=True
from leanx import strip_comments,ROOT
txt={}
for d,_,fs in os.walk(ROOT):
    for f in fs:
        if f.endswith('.lean'): txt[os.path.relpath(os.path.join(d,f),ROOT)]=strip_comments(open(os.path.join(d,f),encoding='utf-8').read())
def fields(st):
    hit=[(f,m) for f,s in txt.items() for m in re.finditer(r'^structure %s\b'%st,s,re.M)]; assert len(hit)==1,(st,hit); f,m=hit[0]
    b=txt[f][m.start():]; e=re.search(r'\n(?=\S)',b[1:]); b=b[:e.start()+1] if e else b
    return f,[x for l in re.findall(r'^  (\w+(?: \w+)*) :',b[b.find('where')+5:],re.M) for x in l.split()]
rows=[]
for x in json.load(open(T+'S1FINE/out5/SUMMARY.json'))['rows']: rows.append((x['field'],'S1FINE/out5/'+x['file'],x['status']))
for p in sorted(glob.glob(T+'REDUX2/out/*.json')):
    b=os.path.basename(p)
    if 'neg' in b or 'smoke' in b or b.startswith('coverage'): continue
    j=json.load(open(p))
    for x in j.get('rows',[]):
        if not str(x['field']).startswith('NEG'): rows.append((x['field'],'REDUX2/out/'+b,x['status']))
q=json.load(open(T+'REDUX2/out/quot_run1.json'))
for n in ('RA2','RB2'): rows.append(('E0NNum.'+n.lower(),'REDUX2/out/quot_run1.json','PASS' if q[n]['ok'] else 'FAIL'))
# rows of the old programs that bounded something else than the Lean clause (REPORT section 4), or an older shape: never used
BAD=[('NumE0T.drift',"S1FINE"),('NumE0T.strip SRW','S1FINE'),('NumE0T.strip RW','S1FINE'),('NumE0T.strip IRW','S1FINE'),('NumSliver','S1FINE'),('NumUHair','S1FINE'),('NumE0T.cf','S1FINE'),('NumZone','S1FINE'),('GS2Cells','S1FINE'),('LaunchLink.c3','S1FINE'),('NumE0N.gabn','S1FINE'),
     ('NumE0N.RA2','S1FINE'),('NumE0N.RB2','S1FINE'),('NumEIT.NAB','S1FINE'),('NumEIT.FN','S1FINE')]+[(z,'S1FINE') for z in ('DProfFacts','ShellProfNum')]
R2={z[0] for z in rows if z[1].startswith('REDUX2')}
use=[z for z in rows if not any(z[0].startswith(a) and z[1].startswith(b) for a,b in BAD) and not (z[1].startswith('S1FINE') and z[0] in R2)]
# e02_alin.json: the two rows that stay undecided with the mean value form are decided by e02_alin2.json
use=[z for z in use if not (z[1].endswith('e02_alin.json') and z[0] in ('NumE0T.alin ALIN_W1B','NumE0T.alin ALIN_BB'))]
# nl0_strip3.json bounds sm*.M1 with a coarser form that stays undecided; nl0_strip4.json (1/64 cells, x-Taylor form) decides the same three clauses
use=[z for z in use if not (z[1].endswith('nl0_strip3.json') and re.fullmatch(r'NumNl0\.sm\d\.M1',z[0]))]
Q='(?<![A-Za-z0-9_])%s(?![A-Za-z0-9])'
def by(pref,pat=None):      # rows with one of the prefixes; pat None: the field name as a word (an index suffix such as _0, .00, [2] is allowed)
    return lambda f:[z for z in use if any(z[0].startswith(p) for p in pref) and re.search(pat(f) if pat else Q%re.escape(f),z[0])]
def tab(d,rest=None): return lambda f:[z for z in use if any(z[0].startswith(p) for p in d[f])] if f in d else (rest(f) if rest else [])
def mk(k,h=()): return lambda f:k(f)
SW=lambda f:[z for z in use if z[0]=='NumUFin.'+f] or [z for z in use if re.fullmatch(r'(QLinkL|QLinkOuter|LaunchLink)\.'+re.escape(f),z[0])]
nl=lambda f:[z for z in use if z[0].startswith('NumNl0.'+dict(core='lin',rm='sm').get(re.sub(r'\d','',f),re.sub(r'\d','',f))+(re.search(r'\d',f).group(0) if f!='core' else ''))]+([z for z in use if z[0]=='NumNl0.off'] if f=='core' else [])
eit=lambda f:[z for z in use if z[0]=='NumEIT.'+f or z[0].startswith('NumEIT.'+f+'.')]
nm=lambda p:(lambda f:[z for z in use if re.fullmatch(re.escape(p+'.'+f)+r'(\[.*\]|_.*|\..*)?',z[0])])
E0T=dict(alinQ=['NumE0T.alin ALIN_sq'],alinAB=['NumE0T.alin ALIN_AB'],alinWB=['NumE0T.alin ALIN_W1B'],alinBB=['NumE0T.alin ALIN_BB'],cdr=['NumE0T.cdr'],mstrip=['NumE0T.mstrip'],c3s=['NumE0T.c3s'],cf=['CfTab.coef'],drift=['NumE0T.drift'],strip=['NumE0T.strip'],comm=['NumE0T.comm'])
C1=[('hA','ArmEndS',2),('hR','ArmRampS',3),('hCore','ArmCoreS',4),('hGC','GS2Cells',1),('hGP','GS2Sups',8)]      # defs, not structures: number of conjuncts read off by hand
out=[]; none=[]
def add(prem,st,f,z,lean): 
    out.append(dict(premise=prem,structure=st,clause=f,lean=lean,rows=[a[0] for a in z],output=sorted({a[1] for a in z}),ok=bool(z) and all(a[2]=='PASS' for a in z)))
    if not out[-1]['ok']: none.append((prem,st,f,[(a[0],a[2]) for a in z if a[2]!='PASS']))
def deff(n): return next(f for f,s in txt.items() if re.search(r'^(def|structure) %s\b'%n,s,re.M))
for p,n,k in C1:
    z=[a for a in use if a[0].split('.')[0]==n]; add(p,n,'all %d conjuncts'%k,z if len(z)==k else [],deff(n))
def st(p,s,fn,only=None):
    f,fl=fields(s)
    for x in fl: add(p,s,x,fn(x),f)
st('hCN','ChartNumI',nm('ChartNum')); st('hDP','DProfFacts',nm('DProfFacts')); 
z=[a for a in use if a[0].startswith('DProfFactsC')]; add('hDPC','DProfFactsC','ramp, core, wnorm',z if len(z)==12 else [],deff('DProfFactsC'))
th=json.load(open(T+'REDUX2/theta/out/theta_cells_redux2.json')); sp='REDUX2/theta/out/cert7_A.json'; V=T; c7=json.load(open(V+sp))['rows']; sha=hashlib.sha256(open(V+sp,'rb').read()).hexdigest()
for x in fields('ThetaPiv')[1]: add('hTh','ThetaPiv',x,[('ThetaPiv %d cells, status %s'%(th['subcells'],th['status']),'REDUX2/theta/out/theta_cells_redux2.json','PASS' if str(th['status']).upper() in('PASS','OK','TRUE','CERTIFIED') else 'FAIL')],'Redux2/Forms.lean')
qf=[x for x in fields('SpecCert')[1] if x.startswith('qf')]
for x in fields('SpecCert')[1]:
    a=[r for r in c7 if r['field']==('qf%d'%qf.index(x) if x in qf else x)]; add('hSC','SpecCert',x,[(r['field'],sp,r['status']) for r in a],'ThetaL/R7Defs.lean')
one=lambda *n:[a for a in use if a[0] in n]
for x,n in (('g0norm','NumSpectral.g0norm'),('u3n','NumMod.u3 / NumSpectral.u3res EPS1'),('u3g','NumSpectral.u3res XU3'),('h2c','NumModE0.h2c')): add(x,'Cert2I',x,one(n),'Redux2/Main.lean')
st('hMod','NumModS',lambda f:one('NumMod.'+f) or [a for a in use if re.fullmatch(r'NumMod\.%s\b.*'%f,a[0])]); st('hNl0','Nl0Num',nl)
hj=[r for r in json.load(open(T+'S1FINE/out/cells.json'))['rows']]
for x in fields('HJWCertN')[1]:
    k={'marchBox':'march"Box'}; a=[r for r in hj if r['field'].replace(' ','')=='HJWCertN'+x]; add('hHJW','HJWCertN',x,[(r['field'],'S1FINE/out/cells.json',r['status']) for r in a],'HJWN/Defs.lean')
st('hNE','NumEIW',nm('NumEIW')); 
def neit(f):
    if f=='alpha': return [a for a in use if a[0].startswith('AlphaNum') or a[0]=='CfTab.tame']
    return eit(f)
st('hNET','NumEITF',neit); st('hE0T','E0TNum',tab(E0T))
st('hE0N','E0NNum',lambda f:dict(gab=[a for a in use if a[0].startswith('GabNum')],nh2r=[a for a in use if a[0].startswith('NumE0N.nh2r')]).get(f) or [a for a in use if a[0]=='E0NNum.'+f])
st('hGard','NumGard',lambda f:[a for a in use if a[0].startswith('NumGard')]); st('hE2T','NumE02T',lambda f:[a for a in use if a[0].startswith('NumE02T.'+f)])
st('hFF','NumModFFR',nm('NumModFF')); st('hSP','ShellProfNum',nm('ShellProfNum')); st('hSW','FluxShellNum',nm('FluxShellNum'))
def sub(p,top):
    f,_=fields(top); s=txt[f]; b=s[s.index('structure '+top+' '):]; 
    for x,t in re.findall(r'^  (\w+) : (\w+)',b.split('\n\n')[0],re.M): 
        fn=nm(t) if t not in('NumZone','NumZone2') else (lambda y:[a for a in use if a[0].startswith('NumD1.'+y)])
        st(p+'.'+x,t,fn)
sub('hND1','NumD1'); sub('hND2','NumD1L2'); st('hNumU','NumUFin',SW)
rc=json.load(open(T+'REDUX/out/rdx_cells_run2.json')); 
for x in fields('CellsCertN')[1]:
    a=[r for r in rc['rows'] if r['cell'].startswith(x)]; add('hCells','CellsCertN',x,[(r['cell'],'REDUX/out/rdx_cells_run2.json','PASS' if r['box'] and r['rad'] else 'FAIL') for r in a],'Redux/CellsSplit.lean')
# completeness of the premise list itself: every field of Cert1I..3I occurs
top=[x for c in ('Cert1I','Cert2I','Cert3I') for x in fields(c)[1]]; got={o['premise'].split('.')[0] for o in out}; none+=[('TOP',x) for x in top if x not in got]+[('TOP extra',x) for x in got if x not in top]
json.dump(dict(all=not none,missing=none,clauses=len(out),cert7_A_sha256=sha,rows=out),open(T+'REDUX2/out/coverage_FI.json','w'),indent=1,ensure_ascii=False)
with open(T+'REDUX2/out/coverage_FI.tsv','w',encoding='utf-8',newline='\n') as h:
    h.write('premise\tstructure\tclause\tlean file\trows\toutput\tok\n')
    for o in out: h.write('\t'.join([o['premise'],o['structure'],o['clause'],o['lean'],str(len(o['rows'])),' ; '.join(o['output']),str(o['ok'])])+'\n')
print('clauses',len(out),'all ok',not none)
for n in none: print('MISSING',n)
sys.exit(bool(none))
