"""R_REDUX2 F-4: SweepList clauses (NumUFin.SW_inn, SW_E, SW_X, SW_rs) in ball arithmetic only (python-flint arb, no numpy, no float factor).
(Box ends are rounded outward to exact dyadic numbers: numu.bnb repeats a collapsed box for ever when an end point carries a radius.)
Clause (LemmaU/NumUHairBasis.lean:32-40): for every i, all Y in [grid_i, grid_(i+1)], all y in [28,56]: f(y) WU(ln(y/Y)) <= G_i.
y = 28 2^t, t in [0,1]; WU(ln z) = z^4/(EE + z^4 + BB z^8) (KerMisc.lean WU_log).  Branch and bound over (t,Y) per entry (numu.bnb: value, mean value form, monotone collapse).
argument: list name; second argument FACTOR multiplies the literals (control)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts')); A=sys.argv[1:]; sys.argv=sys.argv[:1]
from numu import *
nm=A[0]; F=Fr(A[1]) if len(A)>1 else Fr(1); src=strip_comments(open(ROOT+'LemmaU/NumUHairSweeps.lean',encoding='utf-8').read())
txt=lambda n:[Fr(z) for z in re.findall(r'[-\d.e]+',re.search(r'def '+n+r' : List ℝ := \[(.*?)\]',src,re.S)[1])]
st=dict(rows('Redux2/NumUFin.lean','NumUFin'))['SW_'+nm]; print('clause',st); m=re.fullmatch(r'SweepList \(?(fInn|fE|fX|fRs)(?: ([\d.e]+)\))? (\w+) (\w+)',st); grid=txt(m[3]); G=txt(m[4])
ab=Eu.get('CWFlow.Hairclip.Step3.SA.abar'); ab=Q(ab) if not isinstance(ab,arb) else ab; assert len(G)+1==len(grid) and all(a<b for a,b in zip(grid,grid[1:]))
def base(t): y=(t*L2).exp()*28; return y,(GU/sq(sq(y))+1),(KB/y).exp()
def ps(u): return u*u*u*(10+u*(6*u-15))                     # smoothstep of KerMisc/NumUHairBasis (uS), increasing on [0,1]
def dS(u): z=u*(1-u); z=z if not u.rad()>0 else (Q(Fr(1,4))-sqb(u-Q(Fr(1,2)))); return 30*z*z         # uS' = 30 (t(1-t))^2, t(1-t)=1/4-(t-1/2)^2
def sqb(z): h=abs(z); return hull((h.lower()**2).lower(),(h.upper()**2).upper())
def uS_(t): a,b=arb(t.v.lower()),arb(t.v.upper()); return J(hull(ps(a).lower(),ps(b).upper()),[dS(t.v)*x for x in t.g])
def uS1_(t): z=t.v; return J(dS(z),[60*z*(1-z)*(1-2*z)*x for x in t.g])
def fInn(t): y,d,p=base(t); return uS_(t)*uS1_(t)*(2/L2)*d*p*y/28            # S, S1 >= 0 on [0,1]
def fE(t): y,d,p=base(t); z=28/y; return z*z*z*d*p
def fX(t): y,d,p=base(t); return d*p*y/28
def fRs(t):
    y,d,p=base(t); u=d*Q(Fr(m[2]))-(1-4*ab)*GU
    if not bool(u.v>=0): u=J(u.v.union(Z0) if not bool(u.v<=0) else Z0,[x.union(Z0) for x in u.g])      # max(0,u)
    return u*sq(uS_(t))*p*y/28/sq(sq(y))
f=dict(fInn=fInn,fE=fE,fX=fX,fRs=fRs)[m[1]]
def W(z): z4=sq(sq(z)); return z4*(sq(z4)*BB+z4+EE).inv()
for u in (Fr(1,7),Fr(5,8)): a=uS_(J(Q(u),[arb(1)])); b=uS1_(J(Q(u),[arb(1)])); assert a.v.overlaps(S(Q(u))) and b.v.overlaps(S1(Q(u))) and a.g[0].overlaps(S1(Q(u))) and b.g[0].overlaps(S2(Q(u)))
R=Rep('sweepb_'+nm+('_neg' if F!=1 else '')); worst=(9,None); box=0; fail=[]; und=[]
for i,g in enumerate(G):
    C=Q(g*F); r=bnb(lambda x:f(x[0])*W((x[0]*L2).exp()*28*x[1].inv()),[(0,1),(arb(Q(grid[i]).lower()),arb(Q(grid[i+1]).upper()))],C,20000); box+=r[2]
    if r[1] is None: (fail if bool(r[0]>C) else und).append(i); continue
    rel=float((C-r[0])/C); worst=min(worst,(rel,i))
    if i%400==0: print(nm,i,box,worst,round(time.time()-R.t,1),flush=True)
R.row('NumUFin.SW_'+nm,None,None,None,status='FAIL' if fail else 'UNDECIDED' if und else 'PASS',note='%d entries, all Y in [%s, %s], y in [28,56]; failed %d, undecided %d %s; smallest (literal - value found)/literal %.3e at entry %s; boxes %d; factor %s'%(len(G),grid[0],float(grid[-1]),len(fail),len(und),und[:5],worst[0],worst[1],box,F)); print('done')
