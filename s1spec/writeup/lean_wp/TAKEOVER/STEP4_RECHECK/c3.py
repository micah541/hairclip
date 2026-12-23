"""(C3) recheck: Mhat=<chi g_i,phi_j>/(|chi g_i||phi_j|); mbar=|Mhat^-1|, C_x=sup|xhat|/|u| on Z and on all u (full), lbar, n_V, c_phi. Uses coer.py's phase-1 enclosures on tc sub-balls; c_phi from the late base."""
import sys,json,time,os;sys.path.insert(0,'.');src=open('coer.py').read().split("if __name__=='__main__'")[0]
i=src.index("    # phase 2: assemble"); j=src.index("# ---------------------------------------------------------------- mesh") if 0 else 0
src=src[:i]+"    return dict(rows=rows,dg=dg,Mm=Mm,MDm=MDm,s=s)\n"; exec(src)
def L2(p0,p1,r):   # int over subcell of product series (centre,ball)
    pc,pb=p0.coeffs(),p1.coeffs(); return sum((2*r**(k+1)/(k+1)*pc[k] for k in range(0,min(N,len(pc)),2)),arb(0))+(pb[N] if len(pb)>N else arb(0))*arb(0,1)*r**N*2*r
def specn(A):      # upper bound of the 2-norm of an arb 3x3 matrix
    m=np.array([[float(A[i,j].mid()) for j in range(3)] for i in range(3)]); e=sum(float(A[i,j].rad())**2 for i in range(3) for j in range(3))**.5; return float(np.linalg.norm(m,2))*(1+1e-13)+e*1.0000001
def lam(G): return max(0,float(np.linalg.eigvalsh(np.array([[float((G[i,j]+G[j,i]).mid())/2 for j in range(3)] for i in range(3)]))[-1]))+sum(float(G[i,j].rad())**2 for i in range(3) for j in range(3))**.5+1e-14
cap3=lambda:cap(N+1)
fixed(); FF=[[arb(0)]*3 for _ in range(3)]; CP=[arb(0)]*3
for S in SUB:
    cap(N+1)
    for a in range(3):
        for b in range(3): FF[a][b]+=L2(S.F[0]['f'][a]*S.F[0]['f'][b],S.F[1]['f'][a]*S.F[1]['f'][b],S.r)
        CP[a]+=L2(S.F[0]['L'][a][2]*S.F[0]['L'][a][2],S.F[1]['L'][a][2]*S.F[1]['L'][a][2],S.r)
nf=[FF[a][a].sqrt() for a in range(3)]; cphi=[up(CP[a].sqrt()/nf[a]) for a in range(3)]
Fh=arb_mat([[FF[a][b]/(nf[a]*nf[b]) for b in range(3)] for a in range(3)]); Fi=Fh.inv()
def ball(SL,tc,hw):
    o=run(SL,tc,hw,.05); s=o['s']; rows,dg=o['rows'],o['dg']; Gb=[[arb(0)]*3 for _ in range(3)]; Bf=[[arb(0)]*3 for _ in range(3)]; ng=[arb(0)]*3; db=[arb(0)]*3; dn=[arb(0)]*3; dn2=[arb(0)]*3
    for i,S in enumerate(SUB):
        cap(N+1); o0,o1=rows[i]; r=S.r
        for a in range(3):
            ng[a]+=L2(o0[2][a]*o0[2][a],o1[2][a]*o1[2][a],r)
            for b in range(3):
                if b>=a: Gb[a][b]+=L2(o0[3][a]*o0[3][b],o1[3][a]*o1[3][b],r)
                Bf[a][b]+=L2(o0[3][a]*S.F[0]['f'][b],o1[3][a]*S.F[1]['f'][b],r)
        dv=lambda k0,k1:(k0.coeffs() or [arb(0)])[0]+((k1.coeffs()+[arb(0)]*2)[1])*arb(0,1)*r
        for a in range(3):
            D=dv(dg[i][0][0][a],dg[i][1][0][a]); db[a]+=2*r*ipw(s*dv(dg[i][0][1][2][a],dg[i][1][1][2][a]),2); dn2[a]+=2*r*ipw(D,2)
            c0,c1=o0[2][a].coeffs(),o1[2][a].coeffs(); g=(c0 or [arb(0)])[0]+(c1[1] if len(c1)>1 else 0)*arb(0,1)*r; dn[a]+=2*r*g*D
    for a in range(3):
        for b in range(a): Gb[a][b]=Gb[b][a]
    sg=[arb((dn[a]/ng[a]).mid()) for a in range(3)]; fa=[1/(1+s*z) for z in sg]      # common factor 1+s*sigma_a removed from g_a
    n2=[ng[a]+fa[a]*fa[a]*(2*s*(dn[a]-sg[a]*ng[a])+ipw(s,2)*(dn2[a]-sg[a]**2*ng[a])) for a in range(3)]; nh=[x.sqrt() for x in n2]; ngh=[nh[a]/fa[a] for a in range(3)]
    M0,M1=o['Mm'],o['MDm']; Mh=arb_mat([[(M0[a,b]+s*(M1[a,b]-sg[a]*M0[a,b])*fa[a])/(nh[a]*nf[b]) for b in range(3)] for a in range(3)]); Mi=Mh.inv()
    # Gram of the normalised l_j (perturbed by db), and projected on f^perp
    e=[arb(float(abs(x).upper())).sqrt()/nf[a] for a,x in enumerate(db)]; nb=[Gb[a][a].sqrt()/nf[a] for a in range(3)]
    pert=arb_mat([[arb(0,float((e[a]*nb[b]+e[b]*nb[a]+e[a]*e[b]).upper())) for b in range(3)] for a in range(3)])
    G=arb_mat([[Gb[a][b]/(nf[a]*nf[b]) for b in range(3)] for a in range(3)]); Bh=arb_mat([[Bf[a][b]/(nf[a]*nf[b]) for b in range(3)] for a in range(3)]); Gp=G-Bh*Fi*Bh.transpose()
    T=Mi.transpose()        # xhat = -M^-T <u,l>
    T0=T.mid(); dT=specn(T-T0); nT=specn(T0); dB=float((e[0]**2+e[1]**2+e[2]**2).sqrt().upper()); lF=lam(G)**.5; XF=T0*G*T0.transpose(); XP=T0*Gp*T0.transpose(); ex=(dT*(lF+dB)+nT*dB)*1.0000001
    return dict(mbar=specn(Mi),lbar=lam(Gp+pert)**.5,lbar_full=lam(G+pert)**.5,Cx=lam(XP)**.5+ex,Cx_full=lam(XF)**.5+ex,Cxi=[float((XP[a,a]).upper())**.5+ex for a in range(3)],nV=float(ngh[2].lower()),np=float(ngh[0].lower()),nn=float(ngh[1].lower()))
def slab(sl,k):
    SL=Slab(sl); R=None
    for i in range(k):
        r=ball(SL,(2*i+1)/k-1,1/k*(1+1e-12)); R=r if R is None else {q:([max(a,b) for a,b in zip(R[q],r[q])] if q=='Cxi' else (min if q in('nV','np','nn') else max)(R[q],r[q])) for q in r}
    P=json.load(open(S4+'t7/constants.json'))['slabs'][str(sl)]['C3']; return R,{'mbar':R['mbar']/P['mbar']-1,'lbar':R['lbar']/P['lbar']-1,'Cx':R['Cx']/P['Cx']-1,'Cx_full':R['Cx_full']/P['Cx_full']-1,'nV':1-R['nV']/P['nV_min']}
if __name__=='__main__':
    print('c_phi',cphi,flush=True)
    for a in sys.argv[1:]:
        sl,k=map(int,a.split(',')); t=time.time(); R,c=slab(sl,k); print(sl,k,round(time.time()-t,1),R,{q:float('%.2g'%v) for q,v in c.items()},flush=True)
