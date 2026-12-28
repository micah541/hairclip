"""Own evaluation of the U-dependent clauses of P2W.BaseCertN at fixed s, from the Lean text of P2W/Major.lean (Uc, slk, ksE, UE) and P2/{Boot,Slab0,BootAt}.lean.
[cert, s fixed]: arb cell suprema and upper sums (no sampling); compared with the numbers printed by c4n.py / c1.py (Lean fields).   usage: w2_sup.py slab s"""
import sys, json
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,H+'R_GROUPB/scripts')
i=int(sys.argv[1]); s=sys.argv[2]; sys.argv=['x']
import r2_norms as N
from r2_norms import arb, arb_poly, Q, sg
from fractions import Fraction as F
q_=lambda v:N.f2a(F(v)); C4=json.load(open(H+'WITN/out/c4n.json')); row=next(r for r in C4['rows'] if r['slab']==i)
C1=next(d for d in (json.loads(l) for l in open(H+'P2CERT/out/c1_run1.jsonl')) if d['slab']==i)
A=[q_(C4['box'][f'A{j}']) for j in range(5)]; W=q_(C4['box']['W']); de=q_(C4['box']['de']); kp=[None,Q(195,100),Q(263,100),Q(292,100)]
CU=[None]+[kp[a]*A[a]**2+2*A[a]*A[a+1] for a in (1,2,3)]; slk=[Q(11,10000),Q(5,2),Q(7000)]
o=N.S(i,arb(s) if s!='sA' else Q(982986695892350,2**50)); l=o.l[0]; l1=q_(C1['l'][1]); km=Q(189,10)/l1; mub=q_(row['mub'])
def wt(x):                     # weight at a point
    b=7 if x>=16 else max(p for p in range(7) if x>=N.ND[p]); return N.w(N.acb(x),b).real
def hullb(a,b): m=arb(((a+b)/2).mid()); return m+arb(0,1)*((b-a)/2+abs(m-(a+b)/2)).upper()
up=lambda v:arb(v.upper()); lo=lambda v:arb(v.lower()); mx=lambda *v:max(v,key=lambda z:float(z.upper()))
def Ucell(a,x0,x1): return up((CU[a]/(lo(wt(x1))*lo(sg(x0))**a*lo(sg(x0)).sqrt())).sqrt())    # w decreasing, sg increasing
# cells of y in [0,l]
NS=48; cells=[]
for e in range(o.n+1):
    xe,h=o.x[e][0],o.h[e][0]; cut=[(xe+h*Q(m,NS)) for m in range(NS+1)]
    for nd in N.ND:
        if nd and xe<nd and xe+h>nd: cut.append(arb(nd))
    cut.sort(key=lambda v:float(v.mid()))
    for a,b in zip(cut,cut[1:]):
        if not b>a: continue
        u=hullb((a-xe)/h,(b-xe)/h); m=arb(u.mid()); r=arb(u.rad()).upper(); K=[]
        for j in range(5):
            p=o.k[e][j](arb_poly([m,1])); c=p.coeffs(); K.append(up(sum((abs(c[t])*arb(r)**t for t in range(1,len(c))),abs(c[0]))))
        for P in (2*o.k[e][1]*o.k[e][1]+4*o.k[e][0]*o.k[e][2],4*o.k[e][1]*o.k[e][2]+2*o.k[e][0]*o.k[e][3]):      # K[5], K[6]: the signed combinations of g2, g1
            c=P(arb_poly([m,1])).coeffs(); K.append(up(sum((abs(c[t])*arb(r)**t for t in range(1,len(c))),abs(c[0]))))
        cells.append((a,b,K))
wl=wt(l); win=2*W*l; Lb=(mub+1000*de)*wl.sqrt(); res={}; bad=[]
fl=[(float(a.lower()),float(b.upper())) for a,b,_ in cells]; wf=float(win)*(1+1e-9)
def ksE(n,j):                  # sup over the window around cell n
    a,b=fl[n]; v=arb(0); k=n
    while k>=0 and fl[k][1]>=a-wf: v=mx(v,cells[k][2][j]); k-=1
    k=n
    while k<len(cells) and fl[k][0]<=b+wf: v=mx(v,cells[k][2][j]); k+=1
    return v+slk[j]/l**(j+1)
def req(nm,v,b):
    v=up(v); ok=bool(v<=b); res[nm]=(float(v),float(b),round(float(b)/float(v),4) if float(v)>0 else None); 
    if not ok: bad.append(nm)
G={k:q_(v) for k,v in row['G'].items()}
# mu, Lambda, pos, hkappa, slack
req('mu',2/l*A[0]**2+2*A[0]*A[1],lo(wl)*mub**2); req('pos',de+mub,lo(km*W/2*l))
kmin=None
for a,b,K in cells:
    if float(b)<float(l*(1-W))*(1-1e-12): continue
    e=next(e for e in range(o.n,-1,-1) if o.x[e][0]<=a or e==0); xe,h=o.x[e][0],o.h[e][0]; u=hullb((a-xe)/h,(b-xe)/h); v=abs(o.k[e][0](u)).lower(); kmin=v if kmin is None or v<kmin else kmin
req('hkappa(km+U1<=|th1|)',km+Ucell(1,l*(1-W),l*(1+W)),arb(kmin))
yl,yh=l/10-win,Q(49,50)*l+win
for m in range(3): 
    v=arb(0); n=400
    for t in range(n): v=mx(v,Ucell(m+1,yl+(yh-yl)*Q(t,n),yl+(yh-yl)*Q(t+1,n)))
    req(f'slack{m}',v*l**(m+1),slk[m])
# sweep
S={k:arb(0) for k in ('g4','g3','g2','g1','a2','m')}; I={k:arb(0) for k in ('rm','iq','H0','H1','H2','e1','e2','u2','f')}; swf=[]; Hw=[arb(0)]*3
def fields(x0,x1,K,U):
    s_=up(sg(x1)); r=s_.sqrt()
    v=dict(g4=s_*(K[0]+U[1])**2,g3=s_*r*(4*K[0]+6*U[1])*(K[1]+U[2]),g2=s_**2*(K[5]+4*K[1]*U[2]+2*U[2]**2+6*U[1]*K[2]),g1=s_**2*(K[6]+2*K[1]*U[3]+2*U[2]*K[2]+2*U[2]*U[3]+U[1]*K[3]),a2=s_**2*r*2*(K[1]+U[2])*(K[2]+U[3]),m=U[1])
    for k in v: S[k]=mx(S[k],up(v[k]))
    ln=up(x1-x0); w1=up(wt(x0)); I['rm']+=up((2*K[1]*U[2]+U[2]**2)*ln); I['iq']+=up(U[2]**2/lo(wt(x1))*ln); I['u2']+=up(U[2]**2*ln); I['f']+=up(w1*(K[0]*I['u2'])**2*ln)
X0=Q(51,50)*l; X1=Q(19,10)*l
for a,b,K in cells: fields(a,b,K,[None]+[Ucell(j,a,b) for j in (1,2,3)])
clampz=lambda t:max(0.0,min(1.0,t))
def zeta(t): t=arb(t); return 1-t**3*(10-15*t+6*t*t)
for n in range(len(cells)-1,-1,-1):
    a,b,K=cells[n]; x0,x1=2*l-b,2*l-a
    if x0>=X1: break
    if x1>X1: x1=X1+arb(0)
    if x0<X0: fields(x0,x1 if x1<X0 else X0,K,[None]+[Ucell(j,x0,x1) for j in (1,2,3)])
    if not x1>X0: continue
    if x0<X0: x0=X0
    y0,y1=2*l-x1,2*l-x0; ks=[ksE(n,j) for j in range(3)]; hh=[up((2*ks[m]/km+(Q(2,1000) if m==0 else 0))/lo(wl).sqrt()) for m in range(3)]
    U=[None]+[mx(Ucell(j,x0,x1),up(Ucell(j,y0,y1)+hh[j]*Lb)) for j in (1,2)]+[Ucell(3,x0,x1)]; fields(x0,x1,K,U); ln=up(x1-x0); w1=up(wt(x0))
    for m in range(3): I[f'H{m}']+=up(w1*hh[m]**2*ln)
    z0,z1=up(zeta(clampz(float(((x0/l-Q(51,50))/Q(22,25)).lower())))),lo(zeta(clampz(float(((x1/l-Q(51,50))/Q(22,25)).upper()))))      # decreasing
    fe=up(w1*z0*(1-z1)*x1*K[0]); I['e1']+=up(fe**2/lo(wt(y1))*ln); I['e2']+=up(fe*hh[0]*ln)
for k in ('g4','g3','g2','g1','a2'): req(k,S[k],G[k])
req('m',S['m'],q_(row['m'])*Q(1001,1000)); req('rm',I['rm'],q_(row['rm'])); req('q2',I['iq'].sqrt(),q_(row['q2'])); req('f',I['f'].sqrt(),arb(row['f'])*(1+arb('1e-9')))
nm={k:q_(v)*(Q(100000001,100000000)) for k,v in C1['norms'].items()}
for m in range(3): req(f'H{m}',I[f'H{m}'].sqrt(),nm[f'H{m}'])
req('e1',I['e1'].sqrt(),nm['e1']); req('e2',I['e2'],nm['e2'])
print(json.dumps(dict(slab=i,s=s,l=l.str(10),l1_over_l=(l1/l).str(12),the=abs(o.the+arb.pi()).str(5),bad=bad,res=res)),flush=True)
