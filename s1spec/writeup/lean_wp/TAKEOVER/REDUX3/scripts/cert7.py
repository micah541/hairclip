"""Copy of HULL45/theta7/scripts/cert7.py (R_REDUX3 F-4): only the paths and the record of the input hashes differ.
CERTIFIED stage (python-flint arb, 200 bits, outward): the finite premise `SpecCert S D` (Lean, Hairclip/ThetaL/R7Defs.lean); LOG.md for the statement.
Every integral is int_0^{xChi1} rho f g of the explicit functions below, by validated quadrature (base.tint, order 12, cells 1/16 split at xChi0).
usage: python3 -I cert7.py tag [neg]      neg: negative tests (wrong multipliers / smaller literals: every row must fail)"""
import sys,os,json,hashlib,time,resource
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); TK=os.path.dirname(HERE); I=os.path.join(TK,'S1FINE','scripts'); sys.dont_write_bytecode=True; sys.path.insert(0,I)
import f3 as F3M; from f3 import *
ctx.prec=200; t0=time.time()
tag=sys.argv[1]; NEG='neg' in sys.argv[2:]
J=json.load(open(TK+'/HULL45/theta7/out/coef.json')); q_=lambda z:Q(Fr(int(z),J['den'])); fs=[f1,f2,f3]; rs=[r1,r2]; ROW=[]
def lin(terms): return terms
B=dict(f1=f1,f2=f2,f3=f3,g0=g0,gA=gA,gB=gB,r1=r1,r2=r2,s1=s1,s2=s2); BN=list(B); FN=['f1','f2','f3']
T={'c':{'g0':Q(1),**{FN[j]:-q_(J['c'][j]) for j in range(3)}}}
for i in (0,1): T['R%d'%(i+1)]={'r%d'%(i+1):Q(1),**{FN[j]:-q_(J['cg'][i][j]) for j in (0,1)}}
def tfun(a,d,i): return {**a,**{'r%d'%(j+1):q_(d['P'][i][j]) for j in (0,1)},**{FN[j]:q_(d['D'][i][j]) for j in range(len(d['D'][i]))}}
for i in (0,1): T['S%d'%(i+1)]=tfun({'s%d'%(i+1):Q(1)},J['q2'],i)
for n,d in enumerate(J['qf']):
    x,y=Q(getattr(C,d['ca'])),Q(getattr(C,d['cb'])); sg=d['sg']
    T['A%d1'%n]=tfun({'gA':Q(-sg),'g0':sg*x},d,0); T['A%d2'%n]=tfun({'gB':Q(sg),'g0':sg*y},d,1)
PAIR=[('f1','f1'),('f1','f2'),('f2','f2'),('c','c'),('R1','R1'),('R1','R2'),('R2','R2'),('S1','S1'),('S1','S2'),('S2','S2')]+[('A%d%d'%(n,i),'A%d%d'%(n,j)) for n in range(8) for i,j in ((1,1),(1,2),(2,2))]
def F(x):
    v={n:f(x) for n,f in B.items()}
    for n,t in T.items(): v[n]=sum((c*v[k_] for k_,c in t.items()),x*0)
    w=rho(x); return [w*v[a]*v[b] for a,b in PAIR]
I_=[arb(0)]*len(PAIR)
for a,b in IN:
    for i,z in enumerate(tint(F,a,b,12)): I_[i]+=z
I_=dict(zip(PAIR,I_))
def row(nm,ok,room,**kw): ROW.append(dict(field=nm,status='PASS' if ok else 'FAIL',room=room,**{k_:(v.str(18) if isinstance(v,arb) else v) for k_,v in kw.items()})); print(nm,ROW[-1]['status'],'room',room,flush=True)
sc=Q(Fr(99,100)) if NEG else Q(1)
v=I_['c','c']; l=Q(C2.N3P)*(Q(Fr(997,1000)) if NEG else 1); row('proj',bool(v<=l*l),float(1-(v/(l*l)).upper()),value=v)
for nm,k_,lo,hi in (('gb00',('R1','R1'),C.gp00lo,C.gp00hi),('gb01',('R1','R2'),C.gp01lo,C.gp01hi),('gb11',('R2','R2'),C.gp11lo,C.gp11hi)):
    v=I_[k_]; lo,hi=Q(lo),Q(hi)
    if NEG: lo,hi=hi,hi+(hi-lo)
    row(nm,bool(lo<=v) and bool(v<=hi),float((min((v-lo).lower(),(hi-v).lower(),key=float)/abs(v)).lower()),value=v)
M11,M12,M22=I_['f1','f1'],I_['f1','f2'],I_['f2','f2']
def lead(nm,d,q0,G11,G12,G22):
    """A = -4 q sym(P M) - Gram(T) positive definite: A11>=0, A22>=0, A12^2<=A11 A22"""
    P=[[q_(z) for z in r] for r in d['P']]
    a=-4*q0*(P[0][0]*M11+P[0][1]*M12)-G11; c=-4*q0*(P[1][0]*M12+P[1][1]*M22)-G22; b=-2*q0*(P[0][0]*M12+P[0][1]*M22+P[1][0]*M11+P[1][1]*M12)-G12
    det=a*c-b*b; row(nm,bool(a>0) and bool(c>0) and bool(det>0),float((det/(a*c)).lower()),A11=a,A12=b,A22=c,det=det)
lead('q2',J['q2'],Q(C2.MODE2)*(Q(Fr(9995,10000)) if NEG else 1),I_['S1','S1'],I_['S1','S2'],I_['S2','S2'])
for n,d in enumerate(J['qf']): lead('qf%d'%n,d,Q(C.Qfull)*(Q(Fr(1,2)) if NEG else 1),*[I_['A%d%d'%(n,i),'A%d%d'%(n,j)] for i,j in ((1,1),(1,2),(2,2))])
bad=sum(r['status']!='PASS' for r in ROW)
sha=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
inp={os.path.relpath(os.path.realpath(m.__file__),TK):sha(m.__file__) for n,m in sorted(sys.modules.items()) if getattr(m,'__file__',None) and '/S1FINE/scripts/' in os.path.realpath(m.__file__)}
inp['HULL45/theta7/out/coef.json']=sha(TK+'/HULL45/theta7/out/coef.json'); assert len(inp)>5; inp['REDUX3/scripts/cert7.py']=sha(os.path.abspath(__file__))
for n in (os.environ.get('INDEP_ADJ','adj_A.pkl'),os.environ.get('INDEP_PROF','prof_A.pkl')): inp['S1FINE/data/'+n]=sha(SCR+n)
LB='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
for n in ('ModM/Const.lean','E02S/Const.lean','E02S/Defs.lean'): inp['lean/CWFlow/Hairclip/'+n]=sha(LB+n)
json.dump(dict(rows=ROW,integrals={a+'.'+b:z.str(25) for (a,b),z in I_.items()},failures=bad,args=dict(argv=sys.argv[1:],prec=200,inputs=inp)),open(HERE+'/out/cert7_%s.json'%tag,'w'),indent=1)
print('rows',len(ROW),'failures',bad,'seconds',round(time.time()-t0),'maxrss_MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
