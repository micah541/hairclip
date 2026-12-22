"""Own check of the v43 closure. (1) coefficients of all pairs rebuilt from (E0),(E2),(I0),(I2) as derived by hand (REVIEW s.1) from t7/constants.json,
nl_terms43, lin43 (floats, compare); (2) exact-rational LDL of the quadratic form on the published term lists (exact given the lists)."""
import json, math
from fractions import Fraction as F
S='/home/claude/s1spec/step4/'; V=S+'p2/v43/out/'
C=json.load(open(S+'t7/constants.json')); R=json.load(open(V+'closure43.json')); N={r['id']:r for r in json.load(open(V+'nl_terms43.json'))['intervals']}
N0={r['id']:r for r in json.load(open(S+'t7/run_v2se/nl_terms.json'))['intervals']}; L=json.load(open(V+'lin43.json'))['per_slab']
W=C['meta']['weight_consts']; P1=W['Psi1']; cW=W['c1W']; mu=C['meta']['closure']['mu_e']; e=1e-5; eI=3e-5; m2=mu*eI
mn=1e9; worst=0
for r in R['rows']:
    lo,hi=r['slabs']; sl=[str(s) for s in range(max(lo,2),hi+1)]; sa=[str(s) for s in range(lo,hi+1)]; T=C['slabs']; cc=[c for c in C['certificates'] if c['id']==r['id']][0]
    mx=lambda f,ss=sa:max(f(T[s]) for s in ss); lx=lambda k:max(L[s][k] for s in sl); qx=[max(L[s]['q'][j] for s in sl) for j in range(4)]
    D={}
    def add(k,a,b):
        t=tuple(sorted((a,b))); D[t]=D.get(t,0)+k
    st=lambda k:mx(lambda x:x['strip'][k])
    add(-cc['c_I'],'A','A'); add(-cc['theta']+.025/4,'B','B'); add(mx(lambda x:x['strip']['sA']+x['strip']['sB']),'V0','V0')
    add(1.083*st('sA0'),'A','A'); add(2*st('sA0'),'A','W1')
    De=(('D4',1),('W3',2*1.083),('B',1.3)); Th=(('V4',1),('V3',2*P1),('V2',2*cW))
    add(-e/2+e/8,'D4','D4'); add(e*mx(lambda x:x['E2']['G22']),'B','B'); add(e*mx(lambda x:x['E2']['G12']),'B','W1'); add(e*(mx(lambda x:x['E2']['G02'])+mx(lambda x:x['modulation']['Gx'])),'A','B')
    for a,f in De:
        for v,d in (('V2','d3'),('V1','d2'),('V0','d1')): add(e*f*st(d),a,v)
    mu1=min(T[s]['E_I']['mu1'] for s in sa); mu2=min(T[s]['E_I']['mu2'] for s in sa); rp=lambda k:mx(lambda x:x['ramp'][k])
    add(-mu*mu1,'V0','V0'); add(-mu/2+mu/8,'V2','V2'); add(mu*rp('a_f'),'W1','W1'); add(mu*rp('b_f'),'B','B'); add(mu*mx(lambda x:x['modulation']['Cgamma0']),'A','V0')
    add(-m2/2+m2/8,'V4','V4'); add(-m2*mu2,'V2','V2')
    for a,f in Th:
        for k,b in (('c3','D4'),('c2','W3'),('c1','B'),('c0','W1')): add(m2*f*rp(k),a,b)
        add(m2*f*mx(lambda x:x['modulation']['Cgamma2']),a,'A')
    lin={}
    base=dict(D)
    for k,a,b in N[r['id']]['terms']: add(float(k),a,b)
    # new linear terms; SL products are not AM-GM'd here: collected separately and compared through the diagonal split below
    SLc={}
    def SL(k,X): SLc[X]=SLc.get(X,0)+k
    for a,f in De: SL(e*lx('G1')*f,a)
    SL(mu*lx('G3'),'V0')
    for a,f in Th: SL(m2*lx('G3')*f,a)
    add(m2*lx('cc'),'V1','V2'); add(m2*lx('c0pp'),'V0','V2')
    mb=max(T[s]['C3']['mbar'] for s in sl)*3**.5*1.001; fg=lambda k:max(T[s]['farg'][k] for s in sl)
    for Y,k in [('A',3**.5),('B',e*fg('sqrt_lmax_G2E')),('V0',mu*fg('sqrt_lmax_G0'))]+[(a,m2*fg('sqrt_lmax_G2')*f) for a,f in Th]:
        SL(mb*qx[0]*k,Y)
        for a,j in (('V0',1),('V1',2),('V2',3)): add(mb*qx[j]*k,a,Y)
    CAP=dict(A=.01,B=.0125,V0=.0027,V2=.009,D4=2.5e-6,V4=2.7e-7); CAP['W3']=(CAP['B']*CAP['D4'])**.5; CAP['V3']=(CAP['V2']*CAP['V4'])**.5
    for X,k in SLc.items():
        t=math.sqrt(.01/CAP[X]); h=k*t/2
        for a,w in (('A',1),('B',e),('V0',mu),('V2',m2)): add(h*w,a,a)
        add(k/2/t,X,X)
    G={}
    for k,a,b in r['terms']: G[tuple(sorted((a,b)))]=G.get(tuple(sorted((a,b))),0)+k
    miss=set(D)^set(G); rel=max(abs(D[k]-G[k])/abs(D[k]) for k in D if k in G)
    low=min((G[k]-D[k])/abs(D[k]) for k in D if k in G)
    worst=max(worst,rel); assert not miss,miss
    # exact LDL
    IX={n:i for i,n in enumerate(['A','B','D4','V0','V2','V4'])}; c1=F('0.5804'); cw=F(cW)*(1+F(1,10**12))
    SQ=dict(W1=('A','B',c1),W3=('B','D4',c1),V1=('V0','V2',cw),V3=('V2','V4',cw)); M=[[F(0)]*6 for _ in range(6)]
    def sq(k,a):
        if a in SQ:
            assert k>=0; u,v,w=SQ[a]; i,j=IX[u],IX[v]; M[i][i]+=k*w; M[i][j]+=k/2; M[j][i]+=k/2
        else: M[IX[a]][IX[a]]+=k
    tl={tuple(p):F(t) for p,t in zip(r['pairs'],r['amgm_t'])}
    for k,a,b in r['terms']:
        k=F(k)
        if a==b: sq(k,a)
        elif a in SQ or b in SQ: t=tl[(a,b)]; assert k>=0; sq(k*t/2,a); sq(k/2/t,b)
        else: assert k>=0; i,j=IX[a],IX[b]; M[i][j]+=k/2; M[j][i]+=k/2
    Lw=[F(1),F('1e-5'),F(0),F('0.036'),F('0.036')*F('3e-5'),F(0)]; A=[[-M[i][j]-(F(r['rho_c'])*Lw[i] if i==j else 0) for j in range(6)] for i in range(6)]
    ok=True
    for p in range(6):
        if A[p][p]<=0: ok=False;break
        for i in range(p+1,6):
            f=A[i][p]/A[p][p]
            for j in range(p,6): A[i][j]-=f*A[p][j]
    assert ok,r['id']; mn=min(mn,r['rho_c'])
    # NL list compare
print('coef max rel diff (own rebuild vs script)',worst,'; exact LDL positive on all',len(R['rows']),'min rho',mn)
d=0
for i in N:
    a={(x,y):float(k) for k,x,y in N[i]['terms']}; b={(x,y):float(k) for k,x,y in N0[i]['terms']}
    d=max(d,max(abs(a.get(k,0)-b.get(k,0)) for k in set(a)|set(b)))
print('nl_terms43 vs pinned nl_terms: max abs diff',d, 'nterms',{len(N[i]['terms']) for i in N})
