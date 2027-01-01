"""review F-6: hash blocks for the five outputs without one; comparison with the reruns *_x3 (times and arguments left out)."""
import json,hashlib,os,re,glob
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')+'/'; R=T+'../../../../'; L=R+'lean/CWFlow/Hairclip/'
def sha(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
DATA=['S1FINE/data/prof_A.pkl','S1FINE/data/adj_A.pkl']; LIB=sorted(os.path.relpath(p,T) for p in glob.glob(T+'S1FINE/scripts/*.py'))
def lean(*pat): return sorted({os.path.relpath(p,R) for z in pat for p in glob.glob(L+z)})
REC={'REDUX/out/rdx_cells_run2.json':('REDUX3/out/rdx_cells_x3.json',['REDUX/scripts/rdx_cells.py'],lean('Cells/*.lean','EIS/Const.lean','EIS/Expr.lean','E02S/Const.lean','E02S/Expr.lean','Redux/CellsSplit.lean','HJWN/Defs.lean')),
 'REDUX2/out/quot_run1.json':('REDUX3/out/quot_x3.json',None,lean('E02S/Const.lean','E02S/Hyp.lean','Redux2/*.lean')),
 'REDUX2/out/sliver_cert.json':('REDUX3/out/sliver_x3.json',['REDUX2/scripts/sliver_cert.py'],lean('SAD1/NumD1.lean')),
 'REDUX2/theta/out/cert7_A.json':('REDUX3/out/cert7_x3.json',['HULL45/theta7/scripts/cert7.py'],lean('ThetaL/R7Defs.lean','ThetaL/R7Final.lean')),
 'REDUX2/theta/out/theta_cells_redux2.json':('REDUX3/out/theta_cells_x3.json',None,lean('ThetaL/*.lean','Redux2/Forms.lean'))}
DROP=('tag','args','time','sec','file','argv')
def strip(x):
    if isinstance(x,dict): return {k:strip(v) for k,v in x.items() if k not in DROP}
    return [strip(v) for v in x] if isinstance(x,list) else x
def find(n): return sorted(os.path.relpath(p,T) for d in ('REDUX','REDUX2','REDUX2/theta','REDUX3') for p in glob.glob(T+d+'/scripts/'+n))
out={}
for o,(x,pr,le) in REC.items():
    if pr is None: pr=find('*quot*.py') if 'quot' in o else find('theta_cells.py')
    assert pr,o
    a,b=json.load(open(T+o)),json.load(open(T+x)); same=strip(a)==strip(b); df=[] if same else [k for k in strip(a) if strip(a)[k]!=strip(b).get(k)]
    out[o]=dict(sha256=sha(T+o),rerun=x,rerun_sha256=sha(T+x),equal_up_to_time=same,different_keys=df,program={p:sha(T+p) for p in pr},data={p:sha(T+p) for p in DATA},library={p:sha(T+p) for p in LIB},lean={p:sha(R+p) for p in le})
    print(o,'rerun equal' if same else 'DIFFERENT '+str(df),pr)
d=[z for z in __import__('difflib').unified_diff(open(T+'THETA7/scripts/cert7.py').read().split('\n'),open(T+'HULL45/theta7/scripts/cert7.py').read().split('\n'),lineterm='',n=0) if z[:1] in '+-' and z[:3] not in('+++','---')]
out['cert7']=dict(recorded=json.load(open(T+'REDUX2/theta/out/cert7_A.json'))['args'],THETA7=sha(T+'THETA7/scripts/cert7.py'),HULL45=sha(T+'HULL45/theta7/scripts/cert7.py'),difference=d)
print(d); ND={p:sha(T+p) for p in ('S1FINE/out5/nd1.json','S1FINE/out5/nd1L2.json')}
out['nd1_note']=dict(files=ND,note='these outputs record the sha of SAD1/NumD1.lean before the repair c <= 26 of the field sliver; the edit changed only that field, its rows come from sliver_cert.json')
json.dump(out,open(T+'REDUX3/out/hash_records.json','w'),indent=1)
