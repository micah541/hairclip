"""NumD1 + NumD1L2: evaluator generated from the Lean text (basis polynomials, component lists, table shapes); dense t-grid + refinement. Sampled floats (long double)."""
import re,numpy as np,json
B='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
L=np.longdouble; ln2=np.log(L(2)); PI=L('3.14159265358979323846264338')
src={f:open(B+'SAD1/'+f+'.lean').read() for f in ('NumD1Basis','NumD1Comps','NumD1','NumD1L2Basis','NumD1L2Comps','NumD1L2')}
strip=lambda s: re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))
src={k:strip(v) for k,v in src.items()}
env={'np':np,'L':L,'ln2':ln2,'pi':PI}
env['sPoly']=lambda s:10*s**3-15*s**4+6*s**5; env['sPoly1']=lambda s:30*s**2*(1-s)**2; env['sPoly2']=lambda s:60*s*(1-s)*(1-2*s)
def conv(e):
    e=e.replace('LemmaO.','').replace('Real.log 2','ln2').replace('Real.log (7 / 5)','np.log(L(7)/5)').replace('Real.pi','pi').replace('Real.cos','np.cos').replace('Real.sin','np.sin').replace('^','**').replace('√','np.sqrt').replace('⁻¹','**(-1)')
    e=re.sub(r'\|([^|]*)\|',r'np.abs(\1)',e); 
    for f in ('sPoly2','sPoly1','sPoly','dS2','yR','yO','rhoR','rhoO','auxE1','auxTh2'): e=re.sub(r'\b%s t\b'%f,f+'(t)',e)
    e=re.sub(r'epsOmY \(','epsOmY(',e); e=re.sub(r'(?<![\w.])(\d+\.\d+(?:e-?\d+)?|\d{6,})',r"L('\1')",e); return ' '.join(e.split())
for f in ('NumD1Basis','NumD1L2Basis'):
    for m in re.finditer(r'^def (\w+) \(t : ℝ\) : ℝ :=\n?(.*?)(?=\n\n|\ndef|\nend|\Z)',src[f],re.S|re.M):
        try: env[m[1]]=eval('lambda t: '+conv(m[2]),env)
        except SyntaxError as x: print('skip',m[1],conv(m[2])[:100])
yS=L('2.2490776515'); env['yR']=lambda t:14*np.exp(t*ln2); env['yO']=lambda t:350*np.exp(t*ln2); env['epsOmY']=eps=lambda y:28/y**5
cy=lambda y,M:y**(2*M-1)*(1+(y+yS)**2)**2
fam={}
for f in ('NumD1Basis','NumD1L2Basis'):
    for m in re.finditer(r'def (\w+) : ℕ → ℕ → ℝ → ℝ\n(.*?)(?=\n\n|\Z)',src[f],re.S):
        fam[m[1]]={(int(a),int(b)):c for a,b,c in re.findall(r'\| (\d+), (\d+) => (\w+)',m[2])}
print({k:len(v) for k,v in fam.items()})
comps={}
for f in ('NumD1Comps','NumD1L2Comps'):
    for m in re.finditer(r'def (c_\w+) : Comps :=\s*\[(.*?)\]\n',src[f],re.S): comps[m[1]]=[(int(a),int(b),L(c)) for a,b,c in re.findall(r'\((\d+), (\d+), ([^)]*)\)',m[2])]
print(len(comps),'component lists')
prof=lambda Bn,l,t:sum(c*np.abs(env[fam[Bn][(m,q)]](t)) for m,q,c in comps[l])
P=lambda t:10-15*t+6*t*t; Q3=lambda t:1+3*t+6*t*t
two=lambda s:'2' if s else ''
def shape(tp):
    w=tp.split(); n=w[0]; l2=n.endswith('2') and n!='OuterT2' or n in('OuterT2b','OuterT3b','OuterEnv')
    R,R3,O,O3=('BR','BR3','BO','BO3') if l2 else ('DR','D3R','DO','DO3')
    c=w[1]; lit=L(w[-1])
    if n in('RampTab','RampTab2'): M=int(w[2]); return (lambda t:prof(R,c,t)*eps(env['yR'](t))*cy(env['yR'](t),M)),lit
    if n in('RampQ','RampQ2'):
        G,Y,M=L(w[2]),L(w[3]),int(w[4]); rr=env['rhoR']; return (lambda t:(prof(R,c,t)+G*env['sPoly'](t)**2+Y*np.abs(rr(t))/2)*eps(env['yR'](t))*cy(env['yR'](t),M)),lit
    if n in('RampYoung','RampYoung2'): M=int(w[2]); return (lambda t:(prof(R3,c,t)/P(t))**2*eps(env['yR'](t))*cy(env['yR'](t),M)),lit
    if n=='RampPlain2': return (lambda t:prof(R,c,t)),lit
    if n in('OuterT2','OuterT2b'): return (lambda t:prof(O,c,t)*eps(env['yO'](t))),lit
    if n in('OuterT3','OuterT3b'): return (lambda t:(prof(O3,c,t)/Q3(t))**2*eps(env['yO'](t))),lit
    if n=='OuterEnv': return (lambda t:prof('BOE',c,t)),lit
def sup(f,a=0,b=1):
    x=np.linspace(L(a),L(b),20001); 
    for _ in range(4):
        v=np.asarray(f(x),dtype=L)*np.ones_like(x); i=int(np.nanargmax(v)); best=v[i]; h=x[1]-x[0]; x=np.linspace(max(L(a),x[i]-h),min(L(b),x[i]+h),2001)
    return best
res={}
def rec(n,v,lit):
    r=float((lit-v)/lit); res[n]=(float(v),float(lit),r); print('OK  ' if r>=0 else 'FAIL',n,'%.12g %.12g room %.2e'%(v,lit,r))
# coefficient functions: a=(1+p^2)^-2, b=-3p(1+p^2)^-3; derivatives through exact rational recursion N/(1+p^2)^k
from numpy.polynomial import polynomial as pl
def dern(N,k,n):
    N=[L(x) for x in N]
    for _ in range(n): N=pl.polysub(pl.polymul(pl.polyder(N) if len(N)>1 else [L(0)],[1,0,1]),pl.polymul([0,2*k],N)); k+=1
    return lambda p,N=N,k=k: np.abs(pl.polyval(p,N))/(1+p*p)**k
box={'O':.5,'core':.11,'ramp':.05,'seg':.15}; idx={}
skipped=[]
for f in ('NumD1','NumD1L2'):
    cur=None
    for ln in re.sub(r'\n {4,}',' ',src[f]).split('\n'):
        m=re.match(r'structure (\w+)',ln); 
        if m: cur=m[1]
        m=re.match(r'  (\w+) : (.*)',ln)
        if not m or cur in('NumD1','NumD1L2',None): continue
        nm,tp=f+'.'+m[1],m[2].strip()
        if cur.startswith('NumFab'):
            z,ab=m[1].split('_'); n=int(ab[1]); fn=dern([1],2,n) if ab[0]=='a' else dern([0,-3],3,n); rec(nm,sup(fn,-box[z],box[z]),L(tp.split()[-1])); continue
        if tp.startswith(('Ramp','Outer')): g,lit=shape(tp); rec(cur+'.'+nm,sup(g),lit); continue
        if tp.startswith('∀ t ∈ Icc (0 : ℝ) 1, ') and 'Yz' not in tp:
            e,lit=tp[len('∀ t ∈ Icc (0 : ℝ) 1, '):].rsplit(' ≤ ',1); e=re.sub(r'convY \(yR t\) (\d)',r'cy(yR(t),\1)',e); env['cy']=cy
            try: g=eval('lambda t: '+conv(e),env); rec(cur+'.'+nm,sup(g),L(lit))
            except Exception as x: skipped.append((nm,repr(x)[:80],conv(e)[:120]))
            continue
        skipped.append((nm,tp[:90]))
U=lambda y:L('1.3056')*L('1.5e-4')*y**L('1.0246')
for y,l in ((350,'7.9168700929306e-2'),(60,'1.2995565173952e-2'),(700,'1.6106042926734e-1')): rec('U_%d'%y,U(L(y)),L(l))
q=2*L('1.0246')-1; rec('I_int',28*(L(700)**q-L(14)**q)/q,L('2.5360143297905e4'))
print('TOTAL',len(res),'FAIL',[n for n,v in res.items() if v[2]<0]); print('min rooms',sorted((v[2],n) for n,v in res.items())[:6]); print('SKIPPED',skipped)
json.dump(res,open('../out_chk8.json','w'),indent=1)
