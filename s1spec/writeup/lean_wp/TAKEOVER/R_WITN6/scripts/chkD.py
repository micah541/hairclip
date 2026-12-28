"""L-1 check, exact: for every slab 2..180: (a) data_baseD file = centres of the pickle, C; (b) balls of the 128-bit loader (lean_link.lean_data) contain my exact D; (c) balls of mybase.Tip (reader of C2, elements 0..37, l, ln lam, c) contain the same D; (d) exbase 320 bit contains D, radius"""
import sys,gzip,os,time,hashlib,json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from dx import *
a,b=int(sys.argv[1]),int(sys.argv[2]); sys.argv=['x']; sys.path.insert(0,T+'P2CERT/scripts'); import common as C_, lean_link as LL
sys.path.insert(0,T+'STEP4_RECHECK'); import mybase as MB
from flint import arb,arb_poly,ctx
assert dq(float(C_.rep.K0))==dq(1.5398206378719341)==dq(float(MB.K0.mid())) and MB.K0.rad()==0 and [dq(float(v)) for v in C_.XT]==TK and [dq(float(v.mid())) for v in MB.XT]==TK and all(v.rad()==0 for v in MB.XT)
ns=[2*v-1 for v in C_.BM.radau_nodes(8)]; print('nodes equal to t6/base.py:',ns==SN,'nrm equal',NRM==[dq(float(v)) for v in C_.base(2).nrm],flush=True)
CT=lambda B,q:bool(B.contains(q)); bad={}; cnt={}; mr={}
def t(nm,B,q,w):
    B=arb(B); cnt[nm]=cnt.get(nm,0)+1; mr[nm]=max(mr.get(nm,0.),float(B.rad()))
    if not B.is_finite() or not CT(B,q): bad.setdefault(nm,[]).append((w,float(q.p)/float(q.q)))
def pc(p,k): c=p.coeffs(); return c[k] if k<len(c) else arb(0)
t0=time.time(); ctx.prec=128
for i in range(a,b+1):
    E=exact(i); tx=gzip.open(T+'WITN3/data_baseD/D_%03d.txt.gz'%i,'rt').read().split('\n'); assert tx[0]=='slab %d'%i and [float.fromhex(v) for v in tx[1].split()[1:]]==E['C']
    for k,row in enumerate(tx[2:-1]):
        h,r=row.split(': '); assert int(h)==k; v=[tuple(map(int,z.split())) for z in r.split('; ')]; assert len(v)==9
        for j in range(9):
            if dy(*v[j])!=dy(*E['Y'][j][k][:2]): bad.setdefault('file',[]).append((i,k,j))
    ctx.prec=128; B=C_.base(i); D=LL.lean_data(B); N=E['N']; assert B.N==N and [float(v) for v in B.mesh.C]==E['C'] and [float(v) for v in B.mesh.xtip]==[float(v) for v in C_.XT]
    for q in range(9):
        t('128',D.lc(q),E['lc'][q],(i,'lc',q)); t('128',D.gc(q),E['gc'][q],(i,'gc',q))
        for j in range(N+1):
            for m in range(5): t('128',D.nd(j)(m)(q),E['nd'][j,m][q],(i,'nd',j,m,q))
        for e in range(N):
            for k in (0,1): t('128',D.bb(e)(k)(q),E['bb'][e,k][q],(i,'bb',e,k,q))
    # C2 reader: nodal values kappa^(m)(x_j)=nd/H^m; elements via Hermite+bubbles built from exact D with ec (300 bit)
    MT=MB.Tip(i); ctx.prec=300; A=lambda q:arb(q)
    h=[A(TK[j+1]-TK[j]) for j in range(40)]; H=[h[0]]+[(h[j-1]*h[j]).sqrt() for j in range(1,40)]
    def ov(nm,B,X,w):   # B contains X (X a tiny ball)
        cnt[nm]=cnt.get(nm,0)+1; mr[nm]=max(mr.get(nm,0.),float(B.rad()))
        if not B.contains(X): bad.setdefault(nm,[]).append((w,float((B-X).abs_upper())))
    for q in range(9): ov('C2.l',pc(MT.ell,q),A(E['lc'][q]),(i,q)); ov('C2.lnlam',pc(MT.lnlam,q),A(E['gc'][q]),(i,q))
    V={}
    for j in range(39):
        for m in range(5):
            V[j,m]=[(A(MB_K0) if m==0 and q==0 else arb(0)) if j==0 and m in(0,1,3) else A(E['nd'][j,m][q])/H[j]**m for q in range(9)] if (MB_K0:=dq(1.5398206378719341)) else None
            for q in range(9): ov('C2.nod',pc(MT.nod[j,m],q),V[j,m][q],(i,j,m,q))
    K0=A(dq(1.5398206378719341))
    for q in range(9): ov('C2.c',pc(MT.c,q),-(V[0,4][q]+K0*K0*V[0,2][q])/K0,(i,q))
    from ecx import ec
    for e in range(38):
        for q in range(9):
            cf=ec([h[e]**m*V[e,m][q] for m in range(5)],[h[e]**m*V[e+1,m][q] for m in range(5)],A(E['bb'][e,0][q]),A(E['bb'][e,1][q])); 
            for k in range(12): ov('C2.K',pc(MT.K[e][q],k),cf[k],(i,e,q,k))
    ctx.prec=128
    if i%20==0 or i in(a,b): print(i,{k:len(v) for k,v in bad.items()},cnt,round(time.time()-t0),flush=True)
o=dict(slabs=[a,b],count=cnt,maxrad=mr,nbad={k:len(v) for k,v in bad.items()},bad={k:v[:8] for k,v in bad.items()}); json.dump(o,open(T+'R_WITN6/out/chkD.json','w'),indent=0,default=str); print(o)
