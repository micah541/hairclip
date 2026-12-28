"""REDUX item 3: the S1 of Lean (S1LINK chain, radii < 1e-100) against EVERY stored S1 profile row that a step-4 program reads.
 prof_tight.txt  sigma in [tip,8]   (s1chart.py, s1chart2.py)   rows: tau0 tau1 tc, 5 centre enclosures at tc, 5 hulls on [tau0,tau1]; components p q k m th; tau=8-sigma
 ext813_prof.txt sigma in [8,13]    (s1chart2.py)
 hstail.profile_bounds: |k|<=kb,|m|<=mb,|p|<=pb,|q-sigma|<=qs for sigma>=s1; at every s1 the step-4 programs can ask for (8..90, grid 1/8)
 tip ball TT / SIG_TIP of s1chart.py.
argument: tag of the output file; option neg = shift the profile by 1e-9 in k (must fail)"""
import sys,os
SL=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','S1LINK','scripts'); sys.path.insert(0,SL)
import base; from base import *
import json,time
from fractions import Fraction as Fr
NEG='neg' in sys.argv; tag=sys.argv[1]; t0=time.time(); out={}
sh=arb('1e-9') if NEG else arb(0)
def comp(x): return [p(x),q(x),k(x)+sh,m(x)]
def inside(v,lo,hi): return bool(v>=Q(lo)) and bool(v<=Q(hi))
F=Fr
def run(path,name):
    n=0;bad=[];hdef=[0.]*5;nh=0;row1=None;sl=[1.]*4; clo=None;chi=None; cov=[]; wmax=0; worst=0
    for line in open(path):
        if line.startswith('END'): break
        r=list(map(float,line.split())); n+=1
        a,b,c=[Q(F(z)) for z in r[:3]]; cov.append((r[0],r[1]))
        # centre
        x=8-sig-c; ov=None
        v=[z[0] for z in comp(arb_series([x,1],1))]
        for j in range(4):
            if not inside(v[j],r[3+2*j],r[4+2*j]): bad.append((n,'c',j,float(v[j]-Q(r[3+2*j])),float(Q(r[4+2*j])-v[j])))
            w=r[4+2*j]-r[3+2*j]; d=min(float(v[j]-Q(r[3+2*j])),float(Q(r[4+2*j])-v[j]))/w; sl[j]=min(sl[j],d)
        th=S.theta(x); lo=Q(r[11])-(-0*th)-th; hi=Q(r[12])-th      # stored th - own theta = const
        clo=lo if clo is None else clo.max(lo); chi=hi if chi is None else chi.min(hi)
        # hull: the row starts at the tip (x>=0) or passes it
        xa,xb=8-sig-b,8-sig-a
        if not bool(xa>=0): xa=arb(0)
        if bool(xa<xb):
            pts=[xa]+[Q(F(i,16)) for i in range(int(float(xa)*16),int(float(xb)*16)+2) if bool(xa<Q(F(i,16))) and bool(Q(F(i,16))<xb)]+[xb]
            for u,w in zip(pts,pts[1:]):
                V=tm(lambda z:comp(z)+[S.theta(z)],u,w,3)
                for j in range(4):
                    e_=max(float(Q(r[13+2*j])-arb(V[j].lower())),float(arb(V[j].upper())-Q(r[14+2*j]))); hdef[j]=max(hdef[j],e_); nh+=e_>0
                # theta hull against the constant fixed by the centres (interval clo..chi)
                e_=max(float(Q(r[21])-arb(V[4].lower())-clo),float(arb(V[4].upper())+chi-Q(r[22]))); hdef[4]=max(hdef[4],e_)
        if n%5000==0: print(name,n,len(bad),nh,['%.2e'%z for z in hdef],[round(z,4) for z in sl],float(clo),float(chi-clo),round(time.time()-t0),flush=True)
    gaps=sum(1 for (a,b),(c,d) in zip(cov,cov[1:]) if not (max(a,c)<=min(b,d)))
    out[name]=dict(rows=n,hull_entries_not_covering=nh,hull_max_deficit_p_q_k_m_th=hdef,bad=len(bad),first_bad=bad[:5],min_rel_dist_to_edge_centre=sl,theta_const=[clo.str(20),chi.str(20)],theta_ok=bool(clo<=chi),range=[min(z[0] for z in cov),max(z[1] for z in cov)],gaps=gaps)
    print(name,out[name],flush=True)
TIP='tip' in sys.argv   # the profile that the coherent H1 runs read (S1PROF=ext_tip/prof_tip.txt, S1TT)
if TIP:
    tt=Q(8)-sig; out['S1TT']=dict(own=tt.str(20),inside=inside(tt+sh*100,10.249077651120778,10.249077651121361)); run('/home/claude/s1_tight/ext_tip/prof_tip.txt','prof_tip')
    json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','s4prof_%s_tip.json'%tag),'w'),indent=1); print(out['S1TT']); sys.exit()
if 'tail' not in sys.argv: run('/home/claude/s1_tight/prof/prof_tight.txt','prof_tight')
if 'tail' not in sys.argv: run('/home/claude/s1_tight/ext813/ext813_prof.txt','ext813')
# tail envelopes: own sup of |.| over [s1,oo): cells of 1/8 to sigma=76 plus the exponential bounds of S1Facts (sigma>=3375/128) for the rest
ONLY='tail' in sys.argv; sys.path.insert(0,'/home/claude/s1spec/step3'); pr=ctx.prec; import hstail as HT; ctx.prec=pr
cells=[]; 
for i in range(8*8,76*8): 
    a,b=Q(F(i,8))-sig,Q(F(i+1,8))-sig      # sub-cells: the pieces of the profile are the 1/16 cells in x
    pts=[a]+[Q(F(j,16)) for j in range(int(float(a)*16),int(float(b)*16)+2) if bool(a<Q(F(j,16))) and bool(Q(F(j,16))<b)]+[b]; W=[arb(0)]*4
    for u,w in zip(pts,pts[1:]):
        V=tm(lambda z:[k(z)+sh,m(z),p(z),q(z)-z-sig],u,w,8); W=[z.max(arb(abs(v).upper())) for z,v in zip(W,V)]
    cells.append(W)
# S1Facts field mem, Tube.bd, Tube.r at sigma>=76: |k|<=HH en, |m|<=15/8 HH en, |p|<=4 mu 15/8 HH en, |q-sigma|<=vr en^2, all decreasing
import s1facts; FT=s1facts.facts(); HH,vr=[Q(F(FT[n].numerator,FT[n].denominator)) for n in ('HH','vr')]
mu=(arb(76)/4).root(3); en=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); tail=[HH*en,HH*en*15/8,4*mu*HH*en*15/8,vr*en*en]
sup=tail[:]; badt=[]; mr=[0.]*4
for i in range(len(cells)-1,-1,-1):
    sup=[a.max(b) for a,b in zip(sup,cells[i])]; s1=F(i+64,8)
    B=HT.profile_bounds(Q(s1))
    if s1>=27:       # S1Facts at s1 itself (needed for q-sigma, where the own enclosure is limited by the radius of sigmaTip)
        mu=(Q(s1)/4).root(3); en=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); sf=[HH*en,HH*en*15/8,4*mu*HH*en*15/8,vr*en*en]
    else: sf=sup
    for j in range(4):
        w=sup[j] if bool(sup[j]<=B[j]) else sf[j]
        if not bool(w<=B[j]): badt.append((float(s1),j,float(w),float(B[j])))
        mr[j]=max(mr[j],float((w/B[j]).upper()))
out['profile_bounds']=dict(bad=badt[:8],nbad=len(badt),max_ratio_own_over_bound=mr,grid='s1 = 8, 8+1/8, .., 76')
lo,hi=[8-Q(z) for z in (10.249077651519443,10.249077650575472)]
out['sig_tip']=dict(inside=bool(sig>lo) and bool(sig<hi),own=sig.str(25),k_tip=(k(arb(0))+sh).str(20),p_tip=p(arb(0)).str(20))
print(out['profile_bounds'],out['sig_tip'])
out['versions']={'prof_tight':hashlib_sha('/home/claude/s1_tight/prof/prof_tight.txt'),'ext813':hashlib_sha('/home/claude/s1_tight/ext813/ext813_prof.txt'),'script':hashlib_sha(os.path.abspath(__file__))} if 'hashlib_sha' in globals() else {}
import hashlib
H=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest()
out['sha256']={f:H(f) for f in ('/home/claude/s1_tight/prof/prof_tight.txt','/home/claude/s1_tight/ext813/ext813_prof.txt','/home/claude/s1spec/step3/hstail.py',os.path.abspath(__file__),base.SCR+'prof_sf1.pkl')}
del out['versions']
json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','s4prof_%s%s.json'%(tag,'_tail' if 'tail' in sys.argv else '')),'w'),indent=1)
