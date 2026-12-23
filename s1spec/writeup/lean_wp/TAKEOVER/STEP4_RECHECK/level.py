"""Recomputation of the level lev_m=a_c/rho+Xi'/sqrt(rho) for all slabs 2..180, written from tex Lemma res / ss:Y (system with 28-digit outward arb). Inputs: residual norms R2,Rs,R1,RIs (T6), rho_c (closure43),
modulation constants (pinned, confirmed separately by c3.py/farg.py). Weight constants recomputed here by interval subdivision."""
import sys,json; from flint import arb,ctx; ctx.prec=100
S4='/home/claude/s1spec/step4/'; J=lambda p:json.load(open(S4+p)); U=lambda v:arb(float(v)); up=lambda a:float(arb(a).upper())
T7=J('t7/constants.json'); T6={r['slab']:r['norms'] for r in J('p2/t6c/residuals.json')['per_slab']}; RHO=J('p2/v43/out/closure43.json')['rho_c']; LIN=J('p2/v43/out/lin43.json')['per_slab']; Y={r['slab']:r for r in J('p2/v43/out/ycomp43.json')['rows']}
# weight constants: rho'/rho=-(1/3)x(1+x^2)^(-1/3), rho''/rho=(rho'/rho)^2-(1/3)(1+x^2)^(-1/3)+(2/9)x^2(1+x^2)^(-4/3) on [0,34.25]
def sup(f,a,b,n):
    m=0
    for i in range(n): m=max(m,up(abs(f(arb(a)+(arb(b)-a)*(arb(i)+arb(.5,.5))/n))))
    return m
c3=lambda x:((1+x*x).log()*(-arb(1)/3)).exp()
r1=lambda x:-x*c3(x)/3
r2=lambda x:r1(x)**2-c3(x)/3+arb(2)/9*x*x*c3(x)/(1+x*x)
s1=lambda z:140*(z*(1-z))**3; s2=lambda z:420*(z*(1-z))**2*(1-2*z)
P1,P2=sup(r1,0,34.25,40000),sup(r2,0,34.25,40000); S1x,S2x=sup(s1,0,1,20000),sup(s2,0,1,20000)
w1=lambda x:4*x/(1+x*x); 
print('sup|rho1| %.5f<=1.083 sup|rho2| %.5f<=1.3 S1 %.6f<=2.1875(+) S2 %.5f<=7.53; chi1 %.5f<=.73 chi2 %.5f<=.84; W1/W at 10.25 %.6f<=%.8f W2/W %.6f<=%.8f'%(P1,P2,S1x,S2x,S1x/3,S2x/9,up(w1(arb(10.25))),T7['meta']['weight_consts']['Psi1'],up(max((20*arb(x)**2-4)/(1+arb(x)**2)**2 for x in (10.25,))),2*T7['meta']['weight_consts']['c1W']))
eps,ei,mu,th=arb('1e-5'),arb('3e-5'),arb('.036'),arb('.025'); c1=arb('.5804'); cW=U(T7['meta']['weight_consts']['c1W']); p1=U(T7['meta']['weight_consts']['Psi1']); kA=arb(.5)+c1.sqrt(); kV=arb(.5)+cW.sqrt(); F1,F2,X1,X2=map(arb,('1.083','1.3','.73','.84')); z1=arb('2.1875')/6; z2=arb('7.53')/36
cph=[max(c['c_phi'][i] for c in T7['certificates']) for i in range(3)]; CP=sum(U(v)**2 for v in cph).sqrt()
import numpy as np,os
def loc(m):   # ||r||_{L2(9.25,17.25)} from the T6 hulls of r (as the code does; the tex sentence uses rho(17.25)^(-1/2) Rs instead)
    J_=np.load(S4+'p2/t6c/jets/jets_%03d.npz'%m); X=J_['x'].reshape(-1,2); R=np.abs(J_['r'].reshape(-1,2)).max(1); k=(X[:,1]>9.25)&(X[:,0]<17.25); return float(((X[k,1]-X[k,0])*R[k]**2).sum()**.5)*(1+1e-12)
MODE=sys.argv[1:]==['tex']; print('S_r with','rho^-1/2 Rs (tex wording)' if MODE else 'local ||r||')
rows=[]
for m in range(2,181):
    n=T6[m]; s=T7['slabs'][str(m)]; g=s['farg']; f=arb('1.001'); R2,Rs=f*U(n['R2']),f*U(n['Rs']); ph=1/(arb(113)/128)**2; R1,RI=f*ph*U(n['R1']),f*ph*U(n['RIs'])
    x=f*U(s['C3']['mbar'])*CP*R2; rw=((1+arb('17.25')**2).log()*arb(2)/3).exp()/8; S2l=R2/f*rw.exp(); rl=Rs/f*rw.exp() if MODE else arb(loc(m)); Sr=f*(2*rl*S2l+4*S2l**2).sqrt()/(1+arb('10.25')**2); Se=f*U(LIN[str(m)]['Send'])
    rB=(1+X1+F1)*R2+eps*Rs*(2*F1*kA+F2)+eps*U(g['sqrt_lmax_G2E'])*x; rD=eps*Rs*(1+F1); r2_=mu*ei*(RI+U(g['sqrt_lmax_G2'])*x)
    rV2=mu*(R1*(1+p1)+Sr*z1+Se*arb(1.5))+r2_*(2*p1*kV+2*cW); rV4=r2_*(1+p1); rA=(X2+2*X1*F1+F2+2*(X1+F1)*kA)*R2+arb(3).sqrt()*x
    rV0=mu*(R1*(2*p1*kV+2*cW)+Sr*(2*z1*(kV+p1)+z2)+Se*kV+U(g['sqrt_lmax_G0'])*x)
    Xi=(rB**2/(th/2)+rD**2/(eps*(arb(1)/4-arb('1.2e-8')))+rV2**2/(mu/4)+rV4**2/(mu*ei/4)).sqrt(); a=rA+rV0/mu.sqrt(); cid=str(s['cert']['id']); r=U(RHO[cid])-U(T7['meta']['T6_sensitivity']['per_interval'][cid])-arb('1e-6'); L=up(a/r+Xi/r.sqrt()); rows.append((L,m,float((Sr/f).mid()),LIN[str(m)]['S1ramp'],L/Y[m]['level']))
rows.sort(reverse=True); print('max level %.6e at slab %d (pinned 4.174167e-14); own/pinned ratio range %.7f..%.7f'%(rows[0][0],rows[0][1],min(r[4] for r in rows),max(r[4] for r in rows)),'S1ramp own/pinned',rows[0][2:4]); r=[z for z in rows if z[1]==2][0]
print('comparison with Ybar=1e-12: room x%.1f; with 6.21e-13: x%.1f'%(1e-12/rows[0][0],6.21e-13/rows[0][0]))
