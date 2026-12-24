"""M-1: the recomputed step-4 f3 (f3orig.py, adj4.pkl) against every CAPD row of step3/outA5.txt (the boxes that step 4 reads through agent_mod/ibp/ibp_boxes.py).
For each row: rigorous Taylor-form range of W^(j)/rho, j=0..3, over the whole x-interval of the row, compared with the box ws_j."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import f3 as F3m; from f3 import *
R=Rep('f3cmp'); assert not F3m.OWN; W=lambda x:Adj.__call__(AD,x); T0=Q(Fr(2884857583980813,281474976710656)); n=0; bad=[]; dis=[]; mx=[0.]*4; wid=[0.]*4
def f(x):
    r=1/rho(x); s=W(arb_series([const(x),1],(x.prec if isinstance(x,arb_series) else 1)+3)); o=[]; m_=x.prec if isinstance(x,arb_series) else 1
    for j in range(4):
        d=s
        for _ in range(j): d=arb_series([d[i+1]*(i+1) for i in range(d.prec-1)],d.prec-1)
        o.append(arb_series([d[i] for i in range(m_)],m_)*r)
    return o
def rng(u,w):
    """ranges of ws_j, j=0..3, on [u,w]: end points when the derivative ws_j' = ws_{j+1}+phi' ws_j has a sign, else Taylor form; the last derivative from the series"""
    A,B=f(arb_series([u,1],1)),f(arb_series([w,1],1)); T_=tm(f,u,w,5); d=[D_(lambda x,j=j:f(x)[j]) for j in range(4)]; o=[]
    for j in range(4):
        g=tm(d[j],u,w,5)
        if bool(g>0) or bool(g<0): a,b=(A[j][0],B[j][0]); o.append((arb(a.lower()),arb(b.upper())) if bool(g>0) else (arb(b.lower()),arb(a.upper())))
        else:
            # interior extremum: 64 sub-cells, first order form
            lo=hi=None
            for i in range(64):
                y,z=u+(w-u)*i/64,u+(w-u)*(i+1)/64; v=tm(f,y,z,4)[j]; lo=arb(v.lower()) if lo is None else lo.min(arb(v.lower())); hi=arb(v.upper()) if hi is None else hi.max(arb(v.upper()))
            o.append((lo,hi))
    return o
for line in open('/home/claude/s1spec/step3/outA5.txt'):
    t_=line[:2]
    if t_ not in('MB','MC'): continue
    v=list(map(float,line.split()[1:])); h=[(v[2+2*i],v[3+2*i]) for i in range((len(v)-2)//2)]; st_=h[0] if t_=='MB' else h[4]; ws=h[5:9] if t_=='MB' else h[9:13]
    if t_=='MB': a,b=32-Q(v[1])-sig,32-Q(v[0])-sig
    else: c=(8-sig)/T0; a,b=c*(T0-Q(v[1])),c*(T0-Q(v[0]))
    assert bool(Q(st_[0])<sig) and bool(sig<Q(st_[1])); n+=1
    if not bool(a>=0): a=arb(0)
    # split at the 1/16 pieces of the representation
    pts=[a]+[Q(Fr(i,16)) for i in range(int(float(a)*16),int(float(b)*16)+2) if bool(a<Q(Fr(i,16))) and bool(Q(Fr(i,16))<b)]+[b]
    for u,w in zip(pts,pts[1:]):
        if not bool(u<w): continue
        V=rng(u,w)
        for j in range(4):
            lo,hi=Q(ws[j][0]),Q(ws[j][1]); L,H=V[j]
            if not(bool(L>=lo) and bool(H<=hi)): bad.append((n,t_,j,float(u),float(L-lo),float(hi-H)))
            if bool(H<lo) or bool(L>hi): dis.append((n,j))
            mx[j]=max(mx[j],float((abs(L-(lo+hi)/2).max(abs(H-(lo+hi)/2))*2/(hi-lo)).upper())); wid[j]=max(wid[j],float(hi-lo))
    if n%500==0: print(n,len(bad),len(dis),[round(z,4) for z in mx],round(time.time()-R.t),flush=True)
print(bad[:10])
R.row('M-1: ws0..3 of the recomputed solution over %d CAPD rows'%n,None,None,None,status='PASS' if n==3425 and not bad else 'UNDECIDED' if not dis else 'FAIL',note='rows with a range not inside: %d, disjoint: %d; max |own-mid|/rad per component %s (1 = box edge)'%(len(bad),len(dis),['%.6f'%z for z in mx]))
R.row('M-1: normalisation, <g0,f3> in [g33Plo,g33Phi]',F3m.g33u.lower(),F3m.g33u.upper(),C.g33Phi,status='PASS' if bool(F3m.g33u>=Q(C.g33Plo)) and bool(F3m.g33u<=Q(C.g33Phi)) else 'FAIL',note="no scale freedom left: a=%s, b=%s, F'(0), F'''(0) nonzero but tiny, bumps included"%(AD.a.str(8),AD.b.str(8)))
