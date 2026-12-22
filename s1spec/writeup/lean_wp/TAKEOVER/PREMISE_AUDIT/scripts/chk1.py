"""Sampled sups for NumEIT zone tables and NumEIW against the Lean literals (parsed from EIS/Const.lean)."""
from lib import *
import re,json,itertools,time
T=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/EIS/Const.lean').read()
L={m[1]:Fraction(m[2]) for m in re.finditer(r'^\s*(\w+)\s*:=\s*([0-9.eE+-]+)\s*--',T,re.M)}
res={}
def rec(name,val,lit=None,sense='up'):
    lit=L[name] if lit is None else lit; l=arb(fmpq(lit.numerator,lit.denominator)); val=arb(val)
    room=(l-val)/abs(l) if sense=='up' else (val-l)/abs(l)
    r=float(room); res[name]=(float(val),float(l),r); print(('OK  ' if r>=0 else 'FAIL'),name,'sampled %.10g lit %.10g room %.3g'%(float(val),float(l),r),flush=True)
def supx(f,a,b,n=121,brk=()):
    """max over grid, then golden refinement around best"""
    a=arb(a);b=arb(b); xs=[a+(b-a)*i/(n-1) for i in range(n)]+[arb(z)+s for z in brk for s in (-arb(2)**-60,arb(2)**-60) if a<=arb(z)+s and arb(z)+s<=b]
    v=[(float(f(x.mid())),i) for i,x in enumerate(xs)]; bv,i=max(v); 
    if i>=n: return f(xs[i].mid())
    lo=xs[max(i-1,0)];hi=xs[min(i+1,n-1)]; g=(arb(5).sqrt()-1)/2; best=f(xs[i].mid())
    c=hi-g*(hi-lo);d=lo+g*(hi-lo);fc=f(c.mid());fd=f(d.mid())
    for _ in range(45):
        if fc>fd: hi,d,fd=d,c,fc; c=hi-g*(hi-lo);fc=f(c.mid())
        else: lo,c,fc=c,d,fd; d=lo+g*(hi-lo);fd=f(d.mid())
        for z in (fc,fd):
            if z>best: best=z
    return best
if __name__=='__main__':
    AL=arb(fmpq(1,4000)); t0=time.time()
    print('sigma_tip',STIP.str(20,radius=False))
    names=['c','d010','d100','d200','d110','d300']; C9={n:coef9(n) for n in names}
    Z={'IR':(fmpq(41,4),fmpq(65,4),arb(1)/1000,arb(1)/1000),'ZA':(fmpq(65,4),fmpq(137,4),None,arb(1)/50),'ZB':(fmpq(137,4),fmpq(60),arb(1)/2,arb(1)/50)}
    corners=list(itertools.product((-1,1),(-1,0,1),(-1,0,1)))
    def table(z):
        a,b,e0,e1=Z[z]; keys=[k[3:] for k in L if k.startswith(z+'_')]
        def E0(x): return e0 if e0 is not None else (arb(1)/50 if x<26 else arb(1)/2)
        def allv(x,s,t,r):
            v,aa,th=vec(x,s*AL,t*E0(x),r*e1); o={}
            for n in names:
                o[n]=abs(atB(C9[n],v,aa)); o[n+'_a']=abs(atBa(C9[n],v,aa)); o[n+'_b']=abs(atBb(C9[n],v,aa))
            o['A0'],o['A1'],o['B0'],o['B1']=[abs(g(v,aa)) for g in (A0,A1,B0,B1)]
            o['DQ0'],o['DQ1'],o['EA0'],o['EA1']=dQC(v,aa,th); o['kU']=abs(v[0]*v[4]); return o
        best={}
        n=41; xs=[arb(a)+(arb(b)-arb(a))*i/(n-1) for i in range(n)]+([arb(26)] if z=='ZA' else [])
        for x in xs:
            for c in corners:
                o=allv(x.mid(),*c)
                for k in keys:
                    fv=float(o[k])
                    if fv>best.get(k,(-1,))[0]: best[k]=(fv,x,c,o[k])
        for k in keys:
            fv,x,c,val=best[k]; h=(arb(b)-arb(a))/(n-1); lo=max(arb(a),x-h);hi=min(arb(b),x+h)
            if z=='ZA' and k in('x',): pass
            f=lambda y:allv(y,*c)[k]; g=(arb(5).sqrt()-1)/2
            for _ in range(28):
                p=hi-g*(hi-lo);q=lo+g*(hi-lo);fp=f(p.mid());fq=f(q.mid())
                val=max(val,fp,fq,key=float)
                if fp>fq: hi=q
                else: lo=p
            rec(z+'_'+k,val)
    for z in sys.argv[1:] or ['IR','ZA','ZB']: table(z); print('t',time.time()-t0)
    json.dump(res,open(HERE+'/../out_chk1_%s.json'%'_'.join(sys.argv[1:]),'w'),indent=1)
