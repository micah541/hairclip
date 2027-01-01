"""coverage_FJ.py : every clause of Cert1I, Cert2I, Cert3I (and of the changed premises of Cert3J) -> rows of a program output, AND comparison of the clause itself with the rows
(review R_REDUX2 F-3: coverage_FI.py matched names only).  Generated once from coverage_FI.py, then corrected by hand:
 - E0TNum.cf needs the rows CfTab.coef and CfTab.tame; AlphaNum.tame has its own row (tame60); ThetaPiv.range and .cell have separate checks;
 - the numbers of conjuncts of hA, hR, hCore, hGC, hGP are counted in the Lean text; newer rows (REDUX3) replace the older ones.
Comparison: samp.jsonl holds, for the clause as exported from Lean, the largest ratio (left side)/(right side) at sample points of the Lean domain, separately for every right side.
For a row with literal l and certified enclosure [own_lo, own_hi] of its supremum:
   (i) l equals a right side of the clause;  (ii) sampled ratio <= own_hi/l;  (iii) sampled ratio >= 0.9 own_lo/l (own_lo missing: >= 0.5 own_hi/l).
   (ii) violated = the row bounds another expression or a smaller domain (error).  (iii) violated = listed for reading.
Output REDUX3/out/coverage_FJ.json/.tsv; exit code 1 if anything is missing or (ii) fails."""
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
for x in json.load(open(T+'S1FINE/out5/SUMMARY.json'))['rows']: rows.append((x['field'],'S1FINE/out5/'+x['file'],x['status'],x))
for p in sorted(glob.glob(T+'REDUX2/out/*.json'))+sorted(glob.glob(T+'REDUX3/out/*.json')):
    b=os.path.basename(p); d=os.path.relpath(os.path.dirname(p),T)+'/'
    if 'neg' in b or 'smoke' in b or '_x3' in b or b.startswith(('coverage','leaves','box5','breaks','hash')): continue
    j=json.load(open(p))
    for x in j.get('rows',[]):
        if not str(x['field']).startswith('NEG'): rows.append((x['field'],d+b,x['status'],x))
q=json.load(open(T+'REDUX2/out/quot_run1.json'))
for n in ('RA2','RB2'): rows.append(('E0NNum.'+n.lower(),'REDUX2/out/quot_run1.json','PASS' if q[n]['ok'] else 'FAIL',dict(own_hi=q[n]['own_hi'],lean=q[n]['lit'])))
# rows of the old programs that bounded something else than the Lean clause (REPORT section 4), or an older shape: never used
BAD=[('NumE0T.drift',"S1FINE"),('NumE0T.strip SRW','S1FINE'),('NumE0T.strip RW','S1FINE'),('NumE0T.strip IRW','S1FINE'),('NumSliver','S1FINE'),('NumUHair','S1FINE'),('NumE0T.cf','S1FINE'),('NumZone','S1FINE'),('GS2Cells','S1FINE'),('LaunchLink.c3','S1FINE'),('NumE0N.gabn','S1FINE'),
     ('NumE0N.RA2','S1FINE'),('NumE0N.RB2','S1FINE'),('NumEIT.NAB','S1FINE'),('NumEIT.FN','S1FINE')]+[(z,'S1FINE') for z in ('DProfFacts','ShellProfNum')]
R3={z[0] for z in rows if z[1].startswith('REDUX3')}; rows=[z for z in rows if z[1].startswith('REDUX3') or z[0] not in R3]
R2={z[0] for z in rows if z[1].startswith('REDUX')}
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
E0T=dict(alinQ=['NumE0T.alin ALIN_sq'],alinAB=['NumE0T.alin ALIN_AB'],alinWB=['NumE0T.alin ALIN_W1B'],alinBB=['NumE0T.alin ALIN_BB'],cdr=['NumE0T.cdr'],mstrip=['NumE0T.mstrip'],c3s=['NumE0T.c3s'],cf=['CfTab.coef','CfTab.tame'],drift=['NumE0T.drift'],strip=['NumE0T.strip'],comm=['NumE0T.comm'])
C1=[(h,n,re.search(r'^def %s .*?(?=\n\n)'%n,next(t for t in txt.values() if re.search(r'^def %s '%n,t,re.M)),re.M|re.S).group(0).count('≤')) for h,n in (('hA','ArmEndS'),('hR','ArmRampS'),('hCore','ArmCoreS'),('hGC','GS2Cells'),('hGP','GS2Sups'))]; assert [z[2] for z in C1]==[2,3,4,1,8],C1
out=[]; none=[]; Z={}
def add(prem,st,f,z,lean): 
    out.append(dict(premise=prem,structure=st,clause=f,lean=lean,rows=[a[0] for a in z],output=sorted({a[1] for a in z}),ok=bool(z) and all(a[2]=='PASS' for a in z))); Z[len(out)-1]=z
    if not out[-1]['ok']: none.append((prem,st,f,[(a[0],a[2]) for a in z if a[2]!='PASS']))
def deff(n): return next(f for f,s in txt.items() if re.search(r'^(def|structure) %s\b'%n,s,re.M))
for p,n,k in C1:
    z=[a for a in use if a[0].split('.')[0]==n]; add(p,n,'all %d conjuncts'%k,z if len(z)==k else [],deff(n))
def st(p,s,fn,only=None):
    f,fl=fields(s)
    for x in fl: add(p,s,x,[a for a in fn(x) if a[0].split('.',1)[-1]==x or a[0].split('.',1)[-1] not in fl],f)      # a row named exactly like another field belongs to that field
st('hCN','ChartNumI',nm('ChartNum')); st('hDP','DProfFacts',nm('DProfFacts')); 
z=[a for a in use if a[0].startswith('DProfFactsC')]; add('hDPC','DProfFactsC','ramp, core, wnorm',z if len(z)==12 else [],deff('DProfFactsC'))
th=json.load(open(T+'REDUX2/theta/out/theta_cells_redux2.json')); sp='REDUX2/theta/out/cert7_A.json'; V=T; c7=json.load(open(V+sp))['rows']; sha=hashlib.sha256(open(V+sp,'rb').read()).hexdigest()
import fractions; tf='REDUX2/theta/out/theta_cells_redux2.json'; xc=float(th['xChi1'].split()[0].strip('['))
add('hTh','ThetaPiv','range',[('xChi1 <= last node',tf,'PASS' if 0<=xc and xc+1e-9<=float(fractions.Fraction(th['last_node'])) and th['last_node']=='69/2' else 'FAIL')],'Redux2/Forms.lean')
add('hTh','ThetaPiv','cell',[('5 pivots, %d cells, %d subcells'%(th['cells'],th['subcells']),tf,'PASS' if th['status']=='PASS' and th['cells']==69 else 'FAIL')],'Redux2/Forms.lean'); assert fields('ThetaPiv')[1]==['range','cell']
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
    if f=='alpha': return [a for a in use if a[0].startswith('AlphaNum') ]
    return eit(f)
st('hNET','NumEITF',neit); SQ='IR_EA0 IR_EA1 IR_DQ0 IR_DQ1 ZA_EA0 ZA_DQ0 ZA_DQ1 ZB_EA0 ZB_DQ0 ZB_DQ1 hd_EA1'.split()
for x in SQ: assert x in fields('NumEITS')[1]; add('hNET(Cert3J)','NumEITS',x,[a for a in use if a[0].startswith('NumEITS.'+x)],'Redux3/Squares.lean')
add('hSW(Cert3J)','FluxShellNumS','t_EA1',[a for a in use if a[0].startswith('FluxShellNumS.')],'Redux3/Squares.lean'); st('hE0T','E0TNum',tab(E0T))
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
top=[x for c in ('Cert1I','Cert2I','Cert3I') for x in fields(c)[1]]; got={o['premise'].split('.')[0].split('(')[0] for o in out}; none+=[('TOP',x) for x in top if x not in got]+[('TOP extra',x) for x in got if x not in top]
# ---- comparison with the Lean clause at sample points
CJ={}; 
for fn in ('samp.jsonl','samp_int.jsonl'):        # second file: integrals by a Gauss rule (estimate), used only for this comparison
    for l in open(T+'REDUX3/out/'+fn):
        z=json.loads(l)
        if z['clause'] not in CJ or z.get('by') or not CJ[z['clause']].get('by'): CJ[z['clause']]=z
for fn in ('samp_fine.jsonl','samp_fine2.jsonl','samp_np.jsonl','samp_off.jsonl','samp_off2a.jsonl','samp_off2b.jsonl','samp_off2c.jsonl'):      # finer quadrature (panels end at the joints of S1) replaces the coarse value; more sample points: the larger ratio counts
    if not os.path.exists(T+'REDUX3/out/'+fn): continue
    for l in open(T+'REDUX3/out/'+fn):
        z=json.loads(l)
        if not z.get('by'): continue
        o=CJ.get(z['clause'],{}).get('by') or {}
        if 'np' in fn or 'off' in fn: z['by']={k:max(v,o.get(k,-9e99)) for k,v in {**o,**z['by']}.items()}
        CJ[z['clause']]=z
# negative tests of the comparison itself: MUT=scale (one row literal kept, certified sup halved), MUT=swap (rows of two clauses exchanged), MUT=drop (a row removed)
MUT=os.environ.get('MUT','')
def num(z):
    """midpoint and radius of a ball string / number"""
    if z is None: return None
    z=str(z).strip()
    if 'None' in z or 'inf' in z or 'nan' in z: return None
    m=re.match(r'^\[?\s*(?:(-?[\d.]+(?:e[-+]?\d+)?))?\s*(?:\+/-\s*([\d.e+-]+))?\]?$',z)
    return (float(m.group(1) or 0),float(m.group(2) or 0)) if m else None
CERT={x:c for c in ('Cert1I','Cert2I','Cert3I') for x in fields(c)[1]}
# literals that the clause names: numerals in its text and values of the constants occurring in it (definitions unfolded up to depth DEPTH)
VAL={}; DEF={}; DEPTH=int(os.environ.get('DEPTH',1))
for f_,t_ in txt.items():
    for m in re.finditer(r'^  (\w+) := (-?[\d.]+(?:e-?\d+)?)\s*,?$',t_,re.M): VAL.setdefault(m.group(1),set()).add(float(m.group(2)))
    for m in re.finditer(r'^(?:noncomputable )?(?:def|abbrev) ([\w.]+)(.*?)(?=\n\S|\Z)',t_,re.M|re.S):
        DEF.setdefault(m.group(1).split('.')[-1],[]).append(m.group(2)); v=re.fullmatch(r'\s*:\s*[\wℚℝℕ]+ :=\s*(-?[\d.]+(?:e-?\d+)?)\s*',m.group(2))
        if v: VAL.setdefault(m.group(1).split('.')[-1],set()).add(float(v.group(1)))
def body(st,f):
    if re.fullmatch(r'\w+',f) and st in STF and f in STF[st][1]:
        t=txt[STF[st][0]]; b=t[re.search(r'^structure %s\b'%st,t,re.M).start():]; m=re.search(r'^  (?:\w+ )*%s(?: \w+)* :(.*?)(?=^  \w[\w ]* :|^\S|\Z)'%f,b[b.find('where'):],re.M|re.S); return m.group(1) if m else ''
    return ' '.join(DEF.get(st,[]))
STF={}
def named(st,f):
    if st not in STF:
        try: STF[st]=fields(st)
        except AssertionError: STF[st]=(None,[])
    out_=set(); seen=set(); todo=[(body(st,f),0)]
    while todo:
        t,d=todo.pop()
        for w in re.findall(r"[\d.]+(?:e-?\d+)?",t):
            try: out_.add(float(w))
            except ValueError: pass
        for w in set(re.findall(r"[A-Za-z_][\w']*(?![\w'.])",t))-seen:
            seen.add(w); out_|=VAL.get(w,set())
            if d<DEPTH and len(DEF.get(w,[]))==1 and DEF[w][0].count(':=')<30: todo.append((DEF[w][0],d+1))
    return out_
def compare(o,z):
    p=o['premise']; 
    if '(' in p: return dict(cmp='square form: rows sqrows.json read the Lean text of Redux3/Squares.lean')
    pre=CERT[p.split('.')[0]]+'.'+p; cl=pre if (pre in CJ) else pre+'.'+o['clause']; ks=[k for k in CJ if k==cl or k.startswith(cl+'.') or (p=='hDPC' and k.startswith(pre+'.'))]
    if not ks: return dict(cmp='no sample')
    nv=[]; NV=lambda: nv[0] if nv else (nv.append(named(o['structure'],o['clause'])) or nv[0])
    by={}; st=[]; LH=[(CJ[k]['lhs'],CJ[k]['r']) for k in ks if 'lhs' in CJ[k]]
    for k in ks:
        st.append(CJ[k]['st'])
        for a,b in CJ[k].get('by',{}).items(): by[float(a)]=max(by.get(float(a),-9e99),b)
    r=dict(sample=st,dom=[CJ[k].get('dom') for k in ks][:3],lits=len(by)); L=[]; RO=[]; n=0
    for a in z:
        x=a[3] if len(a)>3 else {}; l=num(x.get('lean')); h=num(x.get('own_hi')); lo=num(x.get('own_lo'))
        if not l or not h or l[0]==0: L.append((a[0],'row without one value')); continue
        q=min(by,key=lambda b:abs(abs(b)-abs(l[0])),default=None)
        if q is None or abs(abs(q)-abs(l[0]))>1e-9*abs(l[0]): 
            lh=[r_ for v,r_ in LH if abs(abs(v)-abs(l[0]))<=1e-9*abs(l[0])]            # lower bound: the literal is the left side; ratio l/f <= l/own_lo
            w=(lo or h); w=w[0]-w[1]
            if lh and w>0 and l[0]>0:
                n+=1; rs=max(lh); rh=l[0]/w
                if rs>rh*(1+1e-7)+1e-12: L.append((a[0],'ABOVE: sample %.6f, row %.6f (lower bound)'%(rs,rh)))
                elif rs<0.5*rh: L.append((a[0],'low: sample %.4f, row %.4f (lower bound)'%(rs,rh)))
                continue
            rh=(h[0]+h[1])/l[0]; t=(0.9*lo[0] if lo and lo[0]>0 else 0.9*h[0])/l[0]      # the right side is a derived number (square, product with another constant): compare the ratios only
            m=[(b,rs,e) for b,rs in by.items() for e in (1,2,.5) if t**e<=rs<=rh**e*(1+1e-6)] if t>0 else []
            if m and not any(abs(abs(v)-abs(l[0]))<=1e-9*abs(l[0]) for v in NV()): L.append((a[0],'row literal %.6e neither a right side nor named in the clause'%l[0])); continue
            if m: n+=1; RO.append((a[0],'ratio only: sample %.6f at right side %.6e, row %.6f, power %s'%(m[0][1],m[0][0],rh,m[0][2]))); continue
            L.append((a[0],'literal %.6e not among the right sides'%l[0])); continue
        rs=by[q]; rh=(h[0]+h[1])/l[0] if l[0]>0 else l[0]/h[0] if h[0]<0 else 9e99; n+=1
        if l[0]>0: rh=max([rh]+[(num(y[3]['own_hi'])[0]+num(y[3]['own_hi'])[1])/l[0] for y in z if len(y)>3 and num(y[3].get('lean')) and abs(num(y[3]['lean'])[0]-l[0])<=1e-9*l[0] and num(y[3].get('own_hi'))])      # conjuncts with the same literal: one common ratio
        if rs>rh*(1+1e-7)+1e-12: L.append((a[0],'ABOVE: sample %.6f, row %.6f'%(rs,rh))); continue
        t=0.9*lo[0]/l[0] if lo and lo[0]>0 and l[0]>0 else 0.5*rh
        if rs<t: L.append((a[0],'low: sample %.4f, row %.4f, own_lo %s'%(rs,rh,None if not lo else '%.4f'%(lo[0]/l[0]))))
    r.update(ratio_only=RO[:40],compared=n,rows=len(z),notes=L[:40],cmp='above' if any(x[1].startswith('ABOVE') for x in L) else 'agree' if n and not L else 'agree, notes' if n else 'notes'); return r
MT=[]
if MUT:
    def half(a):
        x=dict(a[3]); h=num(x.get('own_hi')); x['own_hi']=h[0]/2; x['own_lo']=None; return (a[0],a[1],a[2],x)
    good=[i for i,o in enumerate(out) if Z[i] and all(len(a)>3 and num(a[3].get('own_hi')) and num(a[3].get('lean')) and num(a[3].get('own_hi'))[0]>0 for a in Z[i]) and '(' not in o['premise'] and compare(o,Z[i])['cmp']=='agree']
    if MUT=='scale':
        for i in good: MT.append((out[i]['clause'],compare(out[i],[half(a) for a in Z[i]])['cmp']))
    if MUT=='swap':
        for i,j in zip(good,good[1:]): MT.append((out[i]['clause'],compare(out[i],Z[j])['cmp']))
    c=__import__('collections').Counter(x[1] for x in MT); print('MUT',MUT,len(MT),dict(c)); print('not noticed:',[x[0] for x in MT if x[1]=='agree']); sys.exit(0)
bad=[]
for i,o in enumerate(out):
    o['lean_clause']=compare(o,Z[i])
    if o['lean_clause']['cmp']=='above': bad.append((o['premise'],o['clause'],o['lean_clause']['notes']))
import collections; cnt=collections.Counter(o['lean_clause']['cmp'] for o in out)
none+=[('ABOVE',)+b for b in bad]
json.dump(dict(all=not none,missing=none,clauses=len(out),comparison=cnt,cert7_A_sha256=sha,rows=out),open(T+'REDUX3/out/coverage_FJ.json','w'),indent=1,ensure_ascii=False)
with open(T+'REDUX3/out/coverage_FJ.tsv','w',encoding='utf-8',newline='\n') as h:
    h.write('premise\tstructure\tclause\tlean file\trows\toutput\tok\tcomparison\tnotes\n')
    for o in out: h.write('\t'.join([o['premise'],o['structure'],o['clause'],o['lean'],str(len(o['rows'])),' ; '.join(o['output']),str(o['ok']),o['lean_clause']['cmp'],json.dumps(o['lean_clause'].get('notes',[]))[:400]])+'\n')
print('clauses',len(out),'all ok',not none,dict(cnt))
for n in none: print('MISSING',n)
sys.exit(bool(none))
