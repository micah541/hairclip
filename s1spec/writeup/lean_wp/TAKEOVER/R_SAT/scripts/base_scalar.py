"""Scalar clauses of CertForH read literally from the exact base (T/R_WITN6/scripts/dx.py = own reader). arb, whole s-interval by 32 pieces."""
import sys,re; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
sys.path.insert(0,T+'R_WITN6/scripts'); import dx
from flint import arb,fmpq,ctx; ctx.prec=200
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
dt0=fmpq(5404319552844595,2**55); sA=fmpq(982986695892350,2**50)
s=open(L+'P2W2/RowData.lean').read(); rows=[[int(a) for a in m.split(',')[:2]] for m in re.findall(r'^\s*\[(\d[\d, ]*)\],?\s*$',s,re.M)]
if len(rows)!=179: rows=[[int(a) for a in m.split(',')[:2]] for m in re.findall(r'\[(\d+(?:, *\d+){20,})\]',s)]
print('rows',len(rows))
def iv(a,b): return arb((a+b)/2, ) + arb(0,(b-a)/2) if False else arb(fmpq(a+b)/2)+arb(0,1)*arb(fmpq(b-a)/2)
def pol(c,x):
    r=arb(0)
    for a in reversed(c): r=r*x+arb(a)
    return r
def dpol(c): return [c[k]*k for k in range(1,len(c))]
P=32; out={}; clock=arb(0); prev=None; worst={'ratio':0,'jlam':0,'rate':0}
bad=[]; lamlow=None; lo_hi=[]
for i in range(179):
    d=dx.exact(i+2); lc,gc=d['lc'],d['gc']; s0=(sA if i==0 else fmpq(-1))
    # mesh: hull on [-1,1]
    H=[pol(lc,iv(fmpq(-1)+fmpq(2*k,P),fmpq(-1)+fmpq(2*k+2,P))) for k in range(P)]
    lo=min(h.lower() for h in H); hi=max(h.upper() for h in H); lo_hi.append((lo,hi))
    ra=arb(hi)/arb(lo); worst['ratio']=max(worst['ratio'],float(ra.upper()))
    if not arb(19)/10*hi<=2*arb(lo): bad.append(('mesh',i))
    # rows on used s range
    a0=max(s0,fmpq(-1)); Hu=[pol(lc,iv(a0+(1-a0)*k/P,a0+(1-a0)*(k+1)/P)) for k in range(P)]
    l0,l1=fmpq(rows[i][0],10**6),fmpq(rows[i][1],10**6)
    if not all(h>=arb(l0) and h<=arb(l1) for h in Hu): bad.append(('row l0/l1',i,float(l0),float(l1),float(min(h.lower() for h in Hu)),float(max(h.upper() for h in Hu))))
    # lam
    for k in range(P):
        lam=pol(gc,iv(a0+(1-a0)*k/P,a0+(1-a0)*(k+1)/P)).exp(); lamlow=lam.lower() if lamlow is None else min(lamlow,lam.lower())
        clock+=lam**4*arb((1-a0)/P*dt0/2)
    if prev is not None: 
        j=abs(pol(gc,arb(-1))-prev[1]); worst['jlam']=max(worst['jlam'],float(j.upper()))
        if not j<=arb('1e-29'): bad.append(('jointLam',i))
    prev=(pol(lc,arb(1)),pol(gc,arb(1)),max(pol(lc,arb(1)),pol(lc,arb(1))))
for i in range(178):
    a,b=dx.exact(i+2) if i in(0,) else None,None
print(worst,'bad',bad[:5],len(bad)); print('lamLow',lamlow,'clock',clock)
d=dx.exact(180); l1=pol(d['lc'],arb(1)); lam=pol(d['gc'],arb(1)).exp()
print('finL', l1.str(15), bool(377000<=arb(51)/50*l1), bool((1+arb(5)/10**5)*l1<=370100),'finLam',lam.str(15),bool(lam*(1+arb('1e-9'))<=arb('6.49201905343e-5')))
# jointX: choose X i = hi*19/10 ; need 19/10*max(l_i(end),l_{i+1}(start)) <= X i , X(i+1): start l of i+1 vs end l of i must be <= X_i/1.9 allowed up to 2/1.9*lo
for i in range(178):
    a=pol(dx.exact(i+2)['lc'],arb(1)); b=pol(dx.exact(i+3)['lc'],arb(-1)); m=a if a>b else b
    for k in(i,i+1):
        lo,hi=lo_hi[k]
        if not arb(19)/10*arb(m.upper())<=2*arb(lo): print('jointX',i,k)
print('done')
