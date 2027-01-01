"""R_REDUX2 F-3, expression check: every clause of Cert1I, Cert2I, Cert3I is read from the Lean export (EXPORT2/out/export_FI.txt) and its two sides are EVALUATED AT SAMPLE POINTS of the Lean domain.
samp.py OUT.jsonl [prefix,..]   env: NP points per real variable (default 41), TL seconds per clause (default 40), RESUME=1
Result per clause: the largest ratio left side / right side found, and where.  This is NOT a proof of the clause (points only): coverage_FJ.py compares the ratio with the certified
supremum / literal of the producing row.  A row that bounds another expression, another domain or another literal shows up as a different ratio.
Evaluator: unchanged copies of EXPORT2/scripts in x2/, with two edits in ev.py (hypotheses are evaluated as conditions, not recorded); quantifiers and comparisons are replaced here."""
import sys,os,json,time
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/x2'); sys.dont_write_bytecode=True; sys.pycache_prefix='/tmp/none_samp'
T=D+'/../../'; EXP=T+'EXPORT2/out/export_FI.txt'; OUT=sys.argv[1]; WANT=sys.argv[2].split(',') if len(sys.argv)>2 else []
sys.argv=['x',EXP,OUT]; NP=int(os.environ.get('NP',41)); TL=float(os.environ.get('TL',40))
import ev; from flint import fmpq,arb
M={}; AT=[]
class Stop(BaseException): pass
import signal
def al(*a): raise Stop()
signal.signal(signal.SIGALRM,al)
def fl(z): return float(ev.A(ev.lo_up(ev.plain(ev.val0(z)))).mid())
def rec(a,b):
    """the certified lower end of |left side| and upper end of |right side| at the point (a value known only as a wide ball counts as small, never as large)"""
    u,w=[ev.A(ev.lo_up(ev.plain(ev.val0(z)))) for z in (a,b)]; x=float(u.mid()); y=float(w.mid())
    if x>=0 and y>=0: x=max(0.0,float(u.lower())); y=float(w.upper())
    if float(u.rad())>1e-3*abs(x): M['wide']=M.get('wide',0)+1
    r=abs(x)/abs(y) if y else (0.0 if x<=0 else 9e99); 
    if x<0 and y>0: r=-r
    if x<0 and y<0: r=abs(y)/abs(x) if x else 9e99       # -u <= -v : v <= u
    M['n']=M.get('n',0)+1
    if x!=0 or y!=0:
        k='%.11e'%(y if y>0 else -x if x<0 else y); d=M.setdefault('by',{})       # largest ratio for every right side (literal) separately
        if k in d: d[k]=max(d[k],r)
        elif len(d)<400: d[k]=r
        else: M['more']=True
        if r>M.get('r',-9e99): M.update(r=r,lhs=x,rhs=y,at=[str(z)[:60] for z in AT])
def le(a,b,strict=False):
    if isinstance(a,ev.Hole) or isinstance(b,ev.Hole): return ORI(a,b,strict)
    rec(a,b); return True
ORI=ev._le
def absle(a,b,strict=False):
    if isinstance(a,ev.Hole) or isinstance(b,ev.Hole): return ORI(ev.fabs(a),b,strict)
    rec(ev.fabs(a),b); return True
def pts(a,b,ca,cb):
    n=NP if len(AT)==0 else max(5,NP//4)
    if os.environ.get('OFF'):        # rational points off the joints j/16 of S1, two of them close to the ends
        import math; u,v=[float(ev.A(ev.plain(z)).mid()) for z in (a,b)]; w=v-u; g=2**max(4,math.ceil(math.log2(4*n/w))) if w>0 else 1
        P=[fmpq(math.floor((u+w*i/(n-1))*g),g)+fmpq(1,3001*g) for i in range(1,n-1)]+[fmpq(math.ceil(u*2**40),2**40)+fmpq(1,2**24),fmpq(math.floor(v*2**40),2**40)-fmpq(1,2**24)]
        return ([a] if ca else [])+[x for x in P if u<float(x.p)/float(x.q)<v]+([b] if cb else [])
    return ([a] if ca else [])+[ev.between(a,b,fmpq(i,n-1)) for i in range(1,n-1)]+([b] if cb else [])
def each(l,body,alt=None):
    """alt: points used instead when the value at a point is not decided (a point that lies, as an enclosure, on a joint of two pieces)"""
    for i,x in enumerate(l):
        for z in [x]+([alt[i]] if alt else []):
            AT.append(z)
            try: body(z); break
            except ev.Undecided as e:
                if not alt or z is not x: M['und']=M.get('und',0)+1; M['ue']=str(e)[:100]
            finally: AT.pop()
    return True
def q_(z): return z if isinstance(z,ev.Q+(ev.LN,)) else ev.exlo(ev.A(ev.lo_up(ev.plain(z))).mid())
def allreal(v,a,b,ca,cb,body): M.setdefault('dom',set()).add((v,float(a),float(b),ca,cb) if isinstance(a,ev.Q) and isinstance(b,ev.Q) else (v,fl(a),fl(b),ca,cb)); a,b=q_(a),q_(b); l=pts(a,b,ca,cb); n=len(l); return each(l,body,[ev.between(a,b,(fmpq(i)+fmpq(1,1000)*(1 if 2*i<n else -1)+(0 if ca else 1))/(n-1+(not ca)+(not cb))) for i in range(n)])
DENSE=int(os.environ.get('DENSE',0))      # number of points for |x| <= r (default: 3 points)
def sym(v,r,body):
    r=q_(r)
    if DENSE and not AT: return each([r*fmpq(2*i-DENSE,DENSE) for i in range(DENSE+1)],body)
    return each([-r,r*fmpq(1,3),r],body)
def absreal(v,c,r,body): c,r=q_(c),q_(r); return each([c-r,c,c+r],body)
def near(c,r,body): c,r=q_(c),q_(r); return each([c-r,c,c+r],body)
GX=[(-0.9324695142031521,0.1713244923791704),(-0.6612093864662645,0.3607615730481386),(-0.2386191860831969,0.4679139345726910)]; GX+=[(-x,w) for x,w in GX[::-1]]
def integ(f,a,b):
    """NOT certified: Gauss rule with 6 points on panels of length <= H at exact dyadic points (estimate; used only to compare the ratio with the certified row)"""
    if isinstance(a,ev.Jet) or isinstance(b,ev.Jet): return ev.jinteg(f,a,b)
    x,y=fl(a),fl(b)
    if x==y: return 0
    k=(f.key,round(x,13),round(y,13)) if hasattr(f,'key') else None
    if k and k in ev.CUM: return ev.CUM[k]
    n=max(1,int(abs(y-x)/H)+1); r=arb(0); ed=[x+(y-x)*i/n for i in range(n+1)]
    if os.environ.get('ALIGN'): import math; G_=int(os.environ['ALIGN']); u_,v_=min(x,y),max(x,y); ed=[u_]+[j/G_ for j in range(math.floor(u_*G_)+1,math.ceil(v_*G_))]+[v_]; ed=ed if x<y else ed[::-1]       # panels end at the joints j/16 of the S1 polynomials
    for i in range(len(ed)-1):
        h=ed[i+1]-ed[i]
        for t,w in GX:
            z=ed[i]+h*(.5+t/2); m,e=z.as_integer_ratio(); v=ev.plain(f(fmpq(m,e)))
            if isinstance(v,ev.TM): v=ev.lo_up(v)
            r=r+(v*fmpq(*(w*h/2).as_integer_ratio()) if isinstance(v,(ev.CX,ev.Jet)) else arb(ev.A(v).mid())*(w*h/2))
    if k: ev.CUM[k]=r
    return r
H=float(os.environ.get('H',0.125))
if os.environ.get('QUAD'): ev.integ=integ
ev.le=le; ev.absle=absle; ev.allreal=allreal; ev.sym=sym; ev.absreal=absreal; ev.near=near
import cert; from cert import *
def chk(tag,f,out=None,**i):
    if tag in DN: return
    M.clear(); AT.clear(); ev.MEMO.clear(); ev.CUM.clear(); t0=time.time(); signal.setitimer(signal.ITIMER_REAL,TL,1)
    try:
        try: r=f()
        finally: signal.setitimer(signal.ITIMER_REAL,0)
        st='ok' if r is True else repr(r)[:60]
    except Stop: st='time'
    except Exception as e: st=type(e).__name__+': '+str(e)[:160]
    finally: signal.setitimer(signal.ITIMER_REAL,0)
    if 'dom' in M: M['dom']=sorted(M['dom'])[:60]
    open(OUT,'a').write(json.dumps(dict(clause=tag,st=st,t=round(time.time()-t0,1),**M))+'\n')
cert.check=chk
DN=set()
if os.environ.get('RESUME') and os.path.exists(OUT): DN={json.loads(l)['clause'] for l in open(OUT)}
import num; num.LOGAT[0]=num.SHARP[0]=True
Conf.cert=True; Conf.corner=False; L=Lx(EXP); Wit.w={}; Conf.prime=None; Conf.quant={}; ctx.prec=int(os.environ.get('PREC',128)); degrees(16); Conf.maxcells=20000; Conf.depth=30; wits(L)
for h in ('Cert1I','Cert2I','Cert3I'):
    if not WANT or any(w.startswith(h) for w in WANT): walk(L,h,NS+'Main.'+h,[],OUT,WANT)
print('done')
