"""Item 1. (a) own Lean evaluator lb.Base (R_WITN3): one-sided values of theta, kappa..kappa'''' at every joint (Lean jump is exactly 0: el_left/el_right; here only a check of the evaluator);
kappa^(5) jump; (b) the polynomials of the PROGRAMS (c6base.End, slabc.std_element) against the Lean base: at the joints from both sides and at 9 interior points per element: is the Lean value inside the program ball,
upper bound of |program - Lean|; (c) overhang: |p_(e-1)-p_e| of the Lean polynomials at distance r beyond the joint."""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts')
from lb import *
sys.argv=['x']; sys.path.insert(0,T+'WITN3/scripts')
import c6base as C6; from quad import TCA; import slabc as SC
z1=arb(0,1); up=lambda v:abs(v).upper(); out={}
def shift(p,h,x,hs): return p(arb_poly([x,1/hs]))      # polynomial in (y-xj)
def run(tag,i,s,EL,kx):
    """EL[e]=(xl,h,{j:poly in s in [-1,1]})  program"""
    B=Base(i,s,320); n=B.n; o={}; J=[arb(0)]*7; 
    for e in range(1,n+1):
        for j in range(6):
            d=B.th(j,B.x[e],e-1)-B.th(j,B.x[e],e); 
            if j<=4 and not d.contains(0): raise SystemExit(('jump not containing 0',e,j,d))
            J[j]=J[j].max(up(d))
        a=B.S5=[B.D[f][5](arb(1) if f==e-1 else arb(0))/B.h[f]**5 for f in (e-1,e)]; J[6]=J[6].max(up(a[0]-a[1]))
    # last joint: reflection at l
    sy=[up(B.th(j,B.l,n)) for j in (2,4)]
    o['joints']=n; o['lean_onesided_difference_th0..4 (ball radius only)']=[v.str(3) for v in J[:5]]; o['jump_kappa4_upper(0 in Lean)']=J[5].str(3); o['jump_kappa5']=J[6].str(4); o['odd_derivs_at_l']=[v.str(3) for v in sy]
    # program vs Lean
    M={j:arb(0) for j in kx}; Mj={j:arb(0) for j in kx}; nc={j:0 for j in kx}; tot=0; xd=arb(0)
    for e in range(n+1):
        xl,h,P=EL[e]; xd=xd.max(up(xl-B.x[e])).max(up(h-B.h[e]))
        for u in [arb(0)]+[Q(k,9) for k in range(1,9)]+[arb(1)]:
            y=B.x[e]+B.h[e]*u; tot+=1
            for j in kx:
                v=P[j](2*u-1); w_=B.th(j,y,e)-(arb.pi()/2 if j==0 else 0); d=v-w_; 
                if not d.contains(0): nc[j]+=1
                M[j]=M[j].max(up(d)); 
                if float(u) in (0.,1.): Mj[j]=Mj[j].max(up(d))
    o['program_minus_lean']=dict(points=tot,node_difference=xd.str(3),sup={j:M[j].str(3) for j in kx},sup_at_joints={j:Mj[j].str(3) for j in kx},lean_value_outside_program_ball=nc)
    # program's own neighbouring balls at joints
    o['program_onesided']={j:max((up(EL[e-1][2][j](arb(1))-EL[e][2][j](arb(-1))) for e in range(1,n+1)),key=float).str(3) for j in kx}
    ov={}
    for r in ('1e-25','2e-10','1e-6','1.7e-4','1e-2'):
        r_=arb(r); S=[arb(0)]*6
        for e in range(1,n+1):
            ps=[]
            for f,u0 in ((e-1,arb(1)),(e,arb(0))): t0=B.th0[f]+B.h[f]*B.I[f](arb_poly([u0,1/B.h[f]])); ps.append(t0)
            d=(ps[0]-ps[1]).coeffs(); d=[up(v) if k>=6 else arb(0) for k,v in enumerate(d)]      # coefficients 0..5 vanish exactly in Lean
            for j in range(6):
                v=arb(0); 
                for k in range(max(j,6),len(d)):
                    c=1
                    for z in range(j): c*=k-z
                    v+=d[k]*c*r_**(k-j)
                S[j]=S[j].max(v.upper())
        ov[r]=[v.str(3) for v in S]
    o['overhang_error_theta,k,k1,k2,k3,k4']=ov; out[tag]=o; print(tag,json.dumps(o,indent=0),flush=True)
E=C6.End(); EL=[]
for (xl,h,th,kap) in E.el:
    P={0:th,1:kap}
    for j in (2,3,4): P[j]=P[j-1].derivative()*(2/h)
    EL.append((xl,h,P))
run('slab180_tc1',180,arb(1),EL,(0,1,2,3,4))
from common import base,st0,nxt
ctx.prec=160; B2=base(2); st=st0(); EL=[]
for e in range(B2.N):
    A=SC.std_element(B2,e,st); st=nxt(A); EL.append((B2.x[e](TCA),B2.h[e](TCA),{j:sum((q*TCA**m for m,q in enumerate(A[nm].P)),arb_poly([0])) for j,nm in ((0,'th'),(4,'kxxx'))}))
print('TCA',TCA.str(30)); run('slab2_sA',2,arb(982986695892350)/arb(2)**50,EL,(0,4))
json.dump(out,open(T+'R_WITN4/out/joint.json','w'),indent=1)
