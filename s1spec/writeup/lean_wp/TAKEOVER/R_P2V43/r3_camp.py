"""Own float implementation of Lemma J', the e''' excess (Lemma L4, constants rederived) and Corollary C (A_j part only), slabs 2..m; compared with amp43.json."""
import json,math
from math import sqrt,exp
S='/home/claude/s1spec/step4/'; V=S+'p2/v43/out/'; T8=S+'p2/t8se/constants/'
amp=json.load(open(V+'amp43.json')); C=json.load(open(T8+'constants_b1.json')); N3=json.load(open(T8+'n3_b1.json'))['per_slab']; per=C['per_slab']; g=C['t7']
NL={r['id']:r for r in json.load(open(V+'nl_terms43.json'))['intervals']}; LIN=json.load(open(V+'lin43.json'))['per_slab']; T7=json.load(open(S+'t7/constants.json')); R6={r['slab']:r['norms'] for r in json.load(open(S+'p2/t6c/residuals.json'))['per_slab']}
mu,eps,eI,th0=.036,1e-5,3e-5,.025; c1=.5804; cW=g['c1W']; P1=g['Psi1']; rho=amp['v43']['rho']; Y=1e-12
sl=range(2,181); mx=lambda f:max(f(s) for s in sl)
def part(nm,div):
    o={}
    for r in NL.values():
        d={}
        for c,a,b in r['part_terms'][nm]: k=tuple(sorted((a,b))); d[k]=d.get(k,0)+float(c)/div
        for k,v in d.items(): o[k]=max(o.get(k,0),v)
    return o
PI0,PI2=part('I0',mu),part('I2',mu*eI)
v0=1/sqrt(mu); v2=1/sqrt(mu*eI); v1=sqrt(v0*v2+cW*v0*v0)
mb=mx(lambda s:T7['slabs'][str(s)]['C3']['mbar'])*sqrt(3)*1.001; q=[mx(lambda s:LIN[str(s)]['q'][j]) for j in range(4)]
xex=mb*(q[0]+q[1]*v0+q[2]*v1+q[3]*v2)+max(r['M']['xNL_box']+1.001*r['M']['xr'] for r in NL.values())/Y
G3=mx(lambda s:LIN[str(s)]['G3']); cc=mx(lambda s:LIN[str(s)]['cc']); cp=mx(lambda s:LIN[str(s)]['c0pp']); g0=mx(lambda s:T7['slabs'][str(s)]['farg']['sqrt_lmax_G0']); g2=mx(lambda s:T7['slabs'][str(s)]['farg']['sqrt_lmax_G2'])
Sr=1.001*mx(lambda s:LIN[str(s)]['S1ramp']); Se=1.001*mx(lambda s:LIN[str(s)]['Send']); R1=1.001*mx(lambda s:R6[s]['R1'])/.8828125**2; RI=1.001*mx(lambda s:R6[s]['RIs'])/.8828125**2
def J(lam,t):   # lam rate, t time since the switch
    w0=exp(-lam*t); BB=2*(.5+max(rho-lam/2,0)/lam); JA=1/lam; JB=min(4*BB/th0,1/lam/eps); JD=8*BB/eps
    JW1=sqrt(JA*JB)+c1*JA; JW3=sqrt(JB*JD)+c1*JB
    r=dict(A=JA,B=JB,D4=JD,V0=1/lam/mu,V2=8*BB/mu,V4=8*BB/mu/eI,W1=JW1,W3=JW3); r['V1']=sqrt(r['V0']*r['V2'])+cW*r['V0']; r['V3']=sqrt(r['V2']*r['V4'])+cW*r['V2']
    E0=sum(c*sqrt(r[a]*r[b]) for (a,b),c in PI0.items()); E2=sum(c*sqrt(r[a]*r[b]) for (a,b),c in PI2.items())+cc*sqrt(r['V1']*r['V2'])+cp*sqrt(r['V0']*r['V2'])
    k=.5+sqrt(cW); z1=2.1875/6; z2=7.53/36; d=1e-3
    a=R1*(1+P1)+Sr*z1+1.5*Se; b=R1*(2*P1*k+2*cW)+Sr*(2*z1*(k+P1)+z2)+Se*k
    K=w0/2/mu+g['af']*JW1+g['bf']*JB+(a*a+b*b)/Y**2/4/d/lam+E0; m=(g['Cg0']+G3+g0*xex)*sqrt(JA); al=g['mu1']-d-lam/2
    s=(m+sqrt(m*m+4*al*K))/2/al; J0=min(1/lam/mu,s*s); J2=min((K+m*sqrt(J0)+max(lam/2+d-g['mu1'],0)*J0)/(.5-d),8*BB/mu)
    X=g['cI'][3]*sqrt(JD)+g['cI'][2]*sqrt(JW3)+g['cI'][1]*sqrt(JB)+g['cI'][0]*sqrt(JW1)+g['Cg2']*sqrt(JA)+RI/Y/sqrt(lam)+(G3+g2*xex)/sqrt(lam)
    den=g['mu2']-lam/2; M=min(4*((1+P1/h)**2+(P1*h+2*P1*sqrt(cW)+2*cW)**2/4/den) for h in [exp(-3+6*i/2000) for i in range(2001)])
    J4=min(2*w0/mu/eI+M*X*X+4*E2,8*BB/mu/eI)
    o={0:J0,2:J2,4:J4}; o[1]=sqrt(J0*J2)+cW*J0; o[3]=sqrt(J2*J4)+cW*J2; return o
def exc(o,k,dF):   # int om (t^2-1)+ [sum k_m V_m^2 + dF] / Y^2 ; second value int om (t-1)+
    Ws=(1+26.2501**2)**-2; Zb=1e-2/16.2502**2; a=.5+2*sqrt(cW); f=lambda m:v2**2 if m==3 else 0
    I=lambda pw: None
    j24=sqrt(o[2]*o[4]); P=Y**4*v2**2*(a*a*o[2]+4*j24); G=1/(4*Ws**2*Zb**4)*2
    s=dF*P
    for m,kk in k.items(): s+=kk*({0:v0,1:v1,2:v2}[m]**2*Y*Y*P if m<3 else v2**4*Y**6*(a*a*(j24+cW*o[2])+4*(o[4]+cW*j24)))
    return G*s/Y/Y,G*P/2
SWF=(982986695892350/2**50+1)/2; lam={j:[p['lev'][str(j)]['lam']-N3[str(p['slab'])]['lev'][str(j)]['dsigma']-(2*p['lev']['0']['A2'] if j==0 else 0) for p in per] for j in range(4)}
A={}; ratio=[]; res={}
for j in range(4):
    A[j]=[]; ls=9
    kk={}; rr={}; re=0; inc=dict(k={},c={},d={},hf=0)
    HA=0; GA=0
    for m,p in enumerate(per):
        lv=p['lev'][str(j)]; n=N3[str(p['slab'])]['lev'][str(j)]; ls=min(ls,lam[j][m])
        for a in range(j+1): kk[a]=max(kk.get(a,0),lv['k'].get(str(a),0)+(n['dk'] if a==j else n['k'].get(str(a),0))); 
        inc['k'][j]=max(inc['k'].get(j,0),n['dk'])
        for a in range(j):
            rr[a]=max(rr.get(a,0),lv['r'].get(str(a),0)); inc['k'][a]=max(inc['k'].get(a,0),n['k'].get(str(a),0)); inc['c'][a]=max(inc['c'].get(a,0),n['c'].get(str(a),0)); inc['d'][a]=max(inc['d'].get(a,0),n['d'].get(str(a),0))
        inc['hf']=max(inc['hf'],n['hf']); re=max(re,lv['re'])
        o=J(ls,max(0,.15*m-.15*SWF)); infl=sum(kk[a]*o[a] for a in kk)+sum(rr[a]*sqrt(o[j]*o[a]) for a in rr)+re*sqrt(o[j]/ls)
        bF=amp['per_slab']; dF=sum(inc['d'][a]*(Y*A[a][m]+bF[str(a)]['bF'][m])**2 for a in range(j))+inc['hf']; x,_=exc(o,inc['k'],dF); infl+=x
        gA=sum((lv['c'].get(str(a),0)+n['c'].get(str(a),0))/2*A[a][m] for a in range(j))+g['Cx']*lv['gam']+lv['A1']/2
        def s_(a): return min(1e3,max(1e-3,bF[str(a)]['bF'][m]/(Y*A[a][m])))
        hA=sum(1.001*lv['d'].get(str(a),0)*A[a][m]**2+(1+s_(a))*n['d'].get(str(a),0)*A[a][m]**2 for a in range(j))+lv['eq']+1.001*g['Cx']**2*(lv['gr']**2/C['design']['dS'][j]+800*lv['gha']**2+1000*lv['ghb']**2)
        A[j].append(sqrt(infl+HA+.15*hA)+GA+.15*gA)
        f=exp(-lam[j][m]*.15); HA=f*(HA+.15*hA); GA=sqrt(f)*(GA+.15*gA)
        ratio.append(amp['per_slab'][str(j)]['aF'][m]/A[j][-1])
    res[j]=(A[j][-1],amp['per_slab'][str(j)]['aF'][-1],x,amp['v43']['excess_h'][str(j)],x/infl)
print('j: own A_j(180), script, own excess, script, share'); [print(j,['%.6e'%v for v in res[j]]) for j in res]
print('script/own over all slabs and levels: min %.8f max %.8f'%(min(ratio),max(ratio))); print('xex own',xex,'J own',{k:round(v,3) for k,v in o.items()},'script',amp['J_end'])
