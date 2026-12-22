"""CellsCert: independent evaluator of Cells.totS, generated from the Lean text (EIS/Expr, EIS/DerivedSups, E02S/Expr, Cells/TotS), maximised by random search + coordinate/pattern ascent in float64.
NOT a certificate: it looks for violations of MarchCellBound/AnchorBound and reports the smallest margin (U Lam - totS - F0)/Lam found."""
import re,sys,json,os
import numpy as np
from fractions import Fraction
B='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
def lits(fn,mark):
    T=open(B+fn).read(); T=T[T.index(mark):]
    return {m[1]:float(Fraction(m[2])) for m in re.finditer(r'^\s*(\w+)\s*:=\s*(-?[0-9.eE+-]+)',T,re.M)}
class O: pass
CE=O(); CE.__dict__.update(lits('EIS/Const.lean','def eiC')); C=O(); C.__dict__.update(lits('E02S/Const.lean','def e02C'))
src=[]
for fn,ei in (('EIS/DerivedSups.lean',1),('EIS/Expr.lean',1),('E02S/Expr.lean',0)):
    T=open(B+fn).read(); T=re.sub(r'/-.*?-/','',T,flags=re.S); T=re.sub(r'--.*','',T)
    if ei: T=re.sub(r'\bC\b','CE',T)
    for m in re.finditer(r'^def (\w+)((?: \([^)]*\))*) : ℝ :=\s*(.*?)(?=\n\s*\n|\n(?:def|theorem|end|section|structure|variable)\b)',T,re.S|re.M): src.append((m[1],m[2],m[3]))
names={n for n,_,_ in src}|{'Kreg'}
def conv(e):
    e=e.replace('\n',' ').replace('Real.sqrt','SQ').replace('^','**').replace(' : ℝ','').replace('⁻¹','**(-1.)').replace('KR16','KR_')
    e=re.sub(r'\bR\.rs (\d) (\d)',r'RS[\1][\2]',e)
    e=re.sub(r'\(R\.rs (\d)\)',r'(RS[\1])',e); e=re.sub(r'\(sFar CE P\)','(sFar_())',e)
    e=re.sub(r'\bs(\d) (\d)',r's\1[\2]',e)
    for n in sorted(names,key=len,reverse=True):
        # extra args
        def r(m):
            a=re.sub(r'^(?:\s+(?:C|CE|al|N|P|R)\b(?!\.))*','',m[1]).strip(); return n+'('+a+')'
        e=re.sub(r'(?<![\w.])'+n+r'\b((?:\s+(?:C|CE|al|N|P|R)\b(?!\.))*(?:\s+(?:CE\.\w+|C\.\w+|KR_)(?=[\s)]|$)|\s*\((?:RS\[\d\]|sFar_\(\))\))?)',r,e)
    # max/min prefix
    return e
def prefix(e):
    """turn 'max a b' and 'SQ (..)' prefix application into python calls"""
    out='';i=0
    def atom(i):
        while e[i]==' ': i+=1
        if e[i]=='(':
            d=0;j=i
            while True:
                d+=(e[j]=='(')-(e[j]==')'); j+=1
                if d==0: break
            return prefix(e[i:j][1:-1]).join(['(',')']) if True else '',j
        m=re.match(r'[\w.\[\]]+',e[i:]); j=i+m.end(); s=m[0]
        if j<len(e) and e[j]=='(': a,j=atom(j); s+=a
        return s,j
    while i<len(e):
        m=re.match(r'(max|min)\b(?= )',e[i:])
        if m and (i==0 or not e[i-1].isalnum()):
            a,j=atom(i+3); b,j=atom(j); out+=('MX(' if m[1]=='max' else 'MN(')+a+','+b+')'; i=j
        else: out+=e[i]; i+=1
    return out
def fixsq(e): return re.sub(r'SQ \(','SQ(',e)
G=dict(CE=CE,C=C,SQ=lambda x:np.sqrt(x),MX=np.maximum,MN=np.minimum,KR_=float(np.exp((1+16.25**2)**(2/3)/4)))
code={}
for n,a,b in src:
    if n in('ndummy',): continue
    ex=re.findall(r'\((\w+) :',a); 
    p=prefix(fixsq(conv(b)))
    p=re.sub(r'\bprefix\b','',p); code[n]=(ex,p)
    try: exec('def %s(%s): return %s'%(n,','.join(ex),p.strip()),G)
    except SyntaxError as z: print('SYNTAX',n,p[:300]); raise
eps,mu,epI=1e-5,2/25,3e-5
def sset(K,j):
    N=G['N']; a,b,c=[(N.A,N.W1,None),(N.W1,N.B,None),(N.B,N.W3,None)][j]; return np.sqrt(a*(K*(CE.PHX*a+2*b)))
def totS(al,x):
    A,Bb,D4,V0,V2,V4=x; N=O(); N.A,N.B,N.D4,N.V0,N.V2,N.V4=x
    N.W1=np.sqrt(A*(Bb+CE.c1*A));N.W3=np.sqrt(Bb*(D4+CE.c1*Bb));N.V1=np.sqrt(V0*(V2+CE.C1W*V0));N.V3=np.sqrt(V2*(V4+CE.C1W*V2)); G['N']=N; G['al']=al
    P=O(); KR=G['KR_']; s=[[sset(K,j) for j in range(3)] for K in (CE.KREG01,CE.KREG12,CE.KREG24,CE.KREG48,CE.KREG812,KR)]; mid=[sset(CE.K12,j) for j in range(3)]
    P.S0r=np.maximum(mid[0],s[5][0]);P.S1r=np.maximum(mid[1],s[5][1]);P.S2r=np.maximum(mid[2],s[5][2]);P.sI1r=G['sI1V']();P.sI2r=G['sI2V']();P.sw16=s[5][0];P.S0s=G['S0sV']();P.supv2=G['supv2V'](); P.Sall34=np.maximum.reduce([s[i][0] for i in range(6)]+[P.S0s])
    R=O(); G['RS']=s; R.w2tip=np.maximum(sset(C.K2,2),mid[2]); G['P'],G['R']=P,R; G['sFar_']=lambda:[P.S0s,np.maximum(P.sI1r,CE.S0V),np.maximum(P.sI2r,CE.S1V/32)]
    g=G; H=g['R0p']()+eps*g['R2p']()+mu*(g['I0']()+epI*g['I2']()); Lf=g['forcE0']()+eps*g['forcE2']()+mu*(g['L0']()+epI*g['L2']())
    NEG=g['neg0']()+eps*g['neg2']()+mu*(CE.MU1*V0**2+.5*V2**2+epI*(.5*V4**2+CE.MU2*V2**2)); return H+Lf-NEG
def lyap(x): return x[0]**2+eps*x[1]**2+mu*(x[3]**2+epI*x[4]**2)
def scale(y,L): # y>=0 6-vector, normalise 4 lyap entries
    x=y.copy(); s=np.sqrt(L/lyap(x)); return x*s
def worst(aup,lo,hi,F0,rng,n=200000,rounds=60):
    w=np.array([1,1/np.sqrt(eps),1/np.sqrt(eps),1/np.sqrt(mu),1/np.sqrt(mu*epI),1/np.sqrt(mu*epI)])[:,None]
    def ev(lg,a,L): x=scale(np.exp(lg)*w,L); return (totS(a,x)+F0)/L
    lg=np.log(10)*rng.uniform(-5,0,(6,n)); lg[2]=np.log(10)*rng.uniform(-4,2.5,n);lg[5]=np.log(10)*rng.uniform(-4,2.5,n); a=aup*rng.choice([1.,1.,.5,0.],n); L=rng.choice([lo,hi],n)
    v=ev(lg,a,L); i=np.argsort(-v)[:200]; lg,a,L,v=lg[:,i],a[i],L[i],v[i]; st=1.
    for r in range(rounds*6):
        k=100; d=rng.normal(size=(6,len(a),k))*st*(rng.random((6,len(a),k))<.5); l2=(lg[:,:,None]+d).reshape(6,-1); a2=np.clip(np.repeat(a,k)*(1+st*.3*rng.normal(size=len(a)*k)),0,aup); L2=np.clip(np.repeat(L,k)*(1+st*.05*rng.normal(size=len(a)*k)),lo,hi)
        v2=ev(l2,a2,L2).reshape(-1,k); j=v2.argmax(1); q=np.arange(len(a)); m=v2[q,j]>v; ix=q*k+j
        lg[:,m]=l2[:,ix[m]];a[m]=a2[ix[m]];L[m]=L2[ix[m]];v[m]=v2[q,j][m]; st*=.96 if m.mean()<.5 else 1.
    i=v.argmax(); return v[i],a[i],L[i],scale(np.exp(lg[:,[i]])*w,L[i])[:,0]
if __name__=='__main__':
    T=open(B+'Cells/Table.lean').read(); rng=np.random.default_rng(1); F0=(1-1e-12)*mu*(1.64e-20+epI*8e-20); out={}
    for tb,part in zip(('A15','A125'),T[T.index('cell0'):] and [T[T.index('def alpha1 : ℚ := 1.5e-4'):T.index('def alpha1 : ℚ := 1.25e-4')],T[T.index('def alpha1 : ℚ := 1.25e-4'):]]):
        q={m[1]:float(m[2]) for m in re.finditer(r'def (\w+) : ℚ := (-?[0-9.e+-]+)',part)}
        i=0
        while 'c%d_aup'%i in q:
            r=worst(q['c%d_aup'%i],q['c%d_lo'%i],q['c%d_hi'%i],F0,rng,60000,25); U=q['c%d_U'%i]; out['%s c%d'%(tb,i)]=[r[0],U]; print(tb,'cell',i,'max (totS+F0)/Lam found %.12g  U %.12g  room %.2e'%(r[0],U,(U-r[0])/abs(U)),'OK' if r[0]<=U else 'FAIL','a/aup %.4f'%(r[1]/q['c%d_aup'%i]),flush=True); i+=1
        r=worst(q['an_astar'],q['an_lo'],q['an_hi'],0,rng,60000,25); U=q['an_Us']; out[tb+' anchor']=[r[0],U]; print(tb,'anchor max %.12g Us %.12g room %.2e'%(r[0],U,(U-r[0])/abs(U)),'OK' if r[0]<=U else 'FAIL',flush=True)
    # joint scaling on random states
    n=200000; bad=0
    x=np.exp(np.log(10)*rng.uniform(-14,-2,(6,n))); a=10**rng.uniform(-7,-3,n); l=10**rng.uniform(-4,0,n); t1=totS(l*a,x*l); t0=totS(a,x); sc=np.abs(t0)+1e-300
    # S0V,S1V are constants inside sups, so scaling uses the same constants
    r=(t1-l*l*t0)/(l*l*(np.abs(t0)+lyap(x))); print('JointScaling: max (totS(la,lx)-l^2 totS)/scale',r.max(),'(should be <= ~1e-14)'); out['joint']=float(r.max())
    json.dump(out,open(os.path.dirname(os.path.abspath('chk5.py'))+'/../out_chk5.json','w'),indent=1)
