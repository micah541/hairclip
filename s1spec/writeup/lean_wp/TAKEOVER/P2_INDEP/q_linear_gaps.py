# Quantify linear-closure omissions G1-G6 against the certified room, per certificate interval, by adding them to
# T7's own nonlinear closure (closure_cert.optimise/certify) and recomputing the (Y) level.
# Inputs: T6 jet hulls (certified, widened by reader); double arithmetic with a 1.001 safety factor -> label [num, from certified hulls].
import sys, os, json, math, time
S4='/home/claude/s1spec/step4'; sys.dont_write_bytecode=True
sys.path[:0]=[S4+'/t7',S4+'/t6']
import numpy as np, importlib.util
import closure_cert as CC
spec=importlib.util.spec_from_file_location('t6reader',S4+'/t6/reader.py'); RD=importlib.util.module_from_spec(spec); spec.loader.exec_module(RD)
C=json.load(open(S4+'/t7/constants.json')); NL={r['id']:r for r in json.load(open(S4+'/t7/nl_terms.json'))['intervals']}
R6={r['slab']:r for r in json.load(open(S4+'/p2/t6c/residuals.json'))['per_slab']}
MU=C['meta']['closure']['mu_e']; EPS,EPSI,C1=1e-5,3e-5,.5804; PHI1=1.0823; PHI2=1.3
Psi1,c1W=C['meta']['weight_consts']['Psi1'],C['meta']['weight_consts']['c1W']
STIP=-2.249077651121112
rho=lambda x: np.exp(-.25*(1+x*x)**(2/3)); W=lambda x:(1+x*x)**-2.
s_=math.sqrt(1/(2*math.sqrt(EPS))+C1)
H2=lambda x:(x+2*x**3/3+x**5/5)-(16.25+2*16.25**3/3+16.25**5/5)
KS2=(PHI1+2*s_)/rho(16.25)
ce2=lambda x: np.where(x<=16.25,(PHI1+2*s_)/rho(np.minimum(x,16.25)),KS2+np.maximum(H2(x),0)/MU)   # increasing in x
P=np.poly1d([-20,70,-84,35,0,0,0,0])
def chiabs(xa,xb,n=60):        # sup |chi^(m)| on [xa,xb], m=1..4 (sampled fine + safety)
    x=np.linspace(xa,xb,n); u=np.clip((32-(x+STIP))/3,0,1); out=[]
    Q=P
    for m in range(1,5): Q=Q.deriv(); out.append(np.max(np.abs(Q(u)))/3**m)
    return out
def ab(h): return np.maximum(np.abs(h[...,0]),np.abs(h[...,1]))
def slab(s):
    J=RD.jets(s,S4+'/p2/t6c/jets'); xa=J['x'][...,0].ravel(); xb=J['x'][...,1].ravel(); o=np.argsort(xa,kind='stable'); xa,xb=xa[o],xb[o]
    K=[ab(J[f'k{m}']).ravel()[o] for m in range(6)]; b1=ab(J['b1']).ravel()[o]; r=ab(J['r']).ravel()[o]
    g={}
    b0p=10*K[1]*K[2]+4*K[0]*K[3]; cc=22*K[1]*K[2]+8*K[0]*K[3]+2*(26*K[1]*K[2]+10*K[0]*K[3]); c0pp=26*K[2]**2+36*K[1]*K[3]+10*K[0]*K[4]
    f=xb>=10.25; a=np.maximum(xa,10.25); dx=np.maximum(xb-a,0)*f
    X=np.minimum(a,1e9); Wf=W(a)*1.647                        # flattened weight <= (1/.8828)^4 W
    g['G3']=math.sqrt(np.sum(dx*Wf*b0p**2*ce2(xb)))           # ||zeta b0' e||_W <= G3 sqrt(Lambda)
    rr=f&(xa<16.25); g['G3ramp']=math.sqrt(np.sum((dx*Wf*b0p**2*ce2(xb))[rr]))
    g['cc']=np.max(cc[f]); g['c0pp']=np.max(c0pp[f]); g['b0p']=np.max(b0p[f]); g['b0ps']=float(np.max((xb*b0p)[xb>=16.25]))
    # strip coef_0 e, coef_1 e' ...
    t=0.; T=[0.]*2; x0,x1=29-STIP-1e-9,32-STIP; g1=0.; q=[0.,0.,0.]
    for i in np.where((xb>x0-4.6)&(xa<x1))[0]:
        for u0 in np.linspace(max(xa[i],29+(-STIP)),min(xb[i],x1),9)[:-1]:
            h=(min(xb[i],x1)-max(xa[i],29-STIP))/8
            if h<=0: break
            k=chiabs(u0,u0+h); c0=k[3]+K[0][i]**2*k[1]+b1[i]*k[0]; c1=4*k[2]+2*K[0][i]**2*k[0]; c2=6*k[1]; c3=4*k[0]; rh=rho(u0)
            E=math.sqrt(float(ce2(np.array(u0+h))))
            t+=h*rh*c0**2*E**2
            q[0]+=h*rh*c0*E; q[1]+=h*rh**2*c1**2/W(u0+h); q[2]+=h*rh**2*(c2**2/W(u0+h)); T[1]+=h*rh**2*c3**2/W(u0+h)
    g['G1']=math.sqrt(t)                                       # ||coef0 e||_rho <= G1 sqrt(Lambda)
    SPHI=81.0                                                  # sup |phi^_j| (nlterms7 phi_sups)
    # |<[L,chi]e,phi^_j>_rho| <= SPHI*(q0 SL + sqrt(q1)V0+sqrt(q2)V1+sqrt(T1)V2)
    g['G2']=[SPHI*q[0],SPHI*math.sqrt(q[1]),SPHI*math.sqrt(q[2]),SPHI*math.sqrt(T[1])]
    # ||S1||_{L2(ramp)}^2 <= 2 ||S2|| ||r|| + 4 ||S2||^2 on [9.25,17.25] (cutoff of slope 1), ||S2|| <= R2/rho(17.25)^(1/2)
    m=(xb>=9.25)&(xa<=17.25); a2=R6[s]['norms']['R2']/math.sqrt(rho(17.25)); b2_=math.sqrt(np.sum((r**2*(xb-xa))[m]))
    g['S1ramp']=math.sqrt(W(10.25)*(2*a2*b2_+4*a2**2))
    return g
G={}
t0=time.time()
for s in range(2,181): G[s]=slab(s)
print('jets done %.0fs'%(time.time()-t0))
for s in (2,10,30,60,100,152,180): print(s,{k:(['%.2e'%z for z in v] if isinstance(v,list) else '%.3e'%v) for k,v in G[s].items()})
capX=dict(A=.01,B=.0125,V0=.0027,V2=.009,D4=2.5e-6,V4=2.7e-7); capX.update(W1=(capX['A']*capX['B'])**.5,W3=(capX['B']*capX['D4'])**.5,V1=(capX['V0']*capX['V2'])**.5,V3=(capX['V2']*capX['V4'])**.5)
def SLx(c,X):
    t=math.sqrt(.01/capX[X]); L=c*t/2
    return [(L,'A','A'),(L*EPS,'B','B'),(L*MU,'V0','V0'),(L*MU*EPSI,'V2','V2'),(c/(2*t),X,X)]
rows=[]
only=os.environ.get('IDS'); ids=[int(v) for v in only.split(',')] if only else range(1,26)
lev=0
for cert in C['certificates']:
    i=cert['id']
    if i not in ids: continue
    sl=[s for s in range(cert['slabs'][0],cert['slabs'][1]+1) if s>=2]; mx=lambda f:1.001*max(f(s) for s in sl)
    c=CC.interval_constants(C,cert); ex=[]
    Del=(('D4',1.),('W3',2*PHI1),('B',PHI2)); Th=(('V4',1.),('V3',2*Psi1),('V2',2*c1W))
    g1=mx(lambda s:G[s]['G1'])
    for X,k in Del: ex+=SLx(EPS*g1*k,X)
    g3=mx(lambda s:G[s]['G3']); ex+=SLx(MU*g3,'V0')
    for X,k in Th: ex+=SLx(MU*EPSI*g3*k,X)
    ex+=[(MU*EPSI*mx(lambda s:G[s]['cc']),'V1','V2'),(MU*EPSI*mx(lambda s:G[s]['c0pp']),'V0','V2')]
    mb=max(C['slabs'][str(s)]['C3']['mbar'] for s in sl)*math.sqrt(3)
    q=[mb*mx(lambda s:G[s]['G2'][j]) for j in range(4)]
    F=lambda k:max(C['slabs'][str(s)]['farg'][k] for s in sl)
    for Y,k in [('A',math.sqrt(3)),('B',EPS*F('sqrt_lmax_G2E')),('V0',MU*F('sqrt_lmax_G0'))]+[(X,MU*EPSI*F('sqrt_lmax_G2')*k) for X,k in Th]:
        ex+=SLx(q[0]*k,Y)
        for a,qq in (('V0',q[1]),('V1',q[2]),('V2',q[3])): ex.append((qq*k,a,Y))
    ex+=[(.083*c['sA0'],'A','A')]
    nl=[(float(k),a,b) for k,a,b in NL[i]['terms']]
    r,lt,T,idx=CC.optimise(c,MU,None,nl+ex); rc=math.floor(r*.995*1e5)/1e5; ok=CC.certify(c,MU,lt,T,idx,rc)
    # (Y) level with corrected R1: flattening 1.2831, ramp zeta-terms, end boundary term
    L=0
    for s in sl:
        n=R6[s]['norms']; sc=R6[s]['scalars']; f=C['slabs'][str(s)]['farg']; e=C['slabs'][str(s)]['C3']
        R2,Rs,R1,RI=[1.001*n[k] for k in ('R2','Rs','R1','RIs')]; R1*=1.2831; RI*=1.2831
        Sr=1.001*G[s]['S1ramp']; l=sc['range_ell'][0]; Se=1.001*sc['sup_S1_end']*1.2831/l**2     # |S1(l)| W(l)^1/2
        # end: Se * W^1/2|v'(l)| <= Se*2*(V1+V2)  (trace on [l/2,l], W>=W(l) there, 2/l<=.005)
        cphi=2.459; sq=math.sqrt; xr=e['mbar']*cphi*R2; k_=.5+sq(C1); kV=.5+sq(c1W); X1=.73; X2=.84
        z1=.3646; z2=.2092
        rV2=MU*(R1*(1+Psi1)+Sr*z1+Se*3)+MU*EPSI*(RI+f['sqrt_lmax_G2']*xr)*(2*Psi1*kV+2*c1W)
        rV0=MU*(R1*(2*Psi1*kV+2*c1W)+f['sqrt_lmax_G0']*xr+Sr*(2*z1*kV+z2+2*z1*Psi1)+Se*2*kV)
        rB=(1+(X1+1.083))*R2+EPS*Rs*(2*1.083*k_+1.3)+EPS*f['sqrt_lmax_G2E']*xr; rD=EPS*Rs*2.083; rV4=MU*EPSI*(RI+f['sqrt_lmax_G2']*xr)*(1+Psi1)
        rA=(X2+2*X1*1.083+1.3+2*(X1+1.083)*k_)*R2+sq(3)*xr
        Xi=sq(rB**2/(4*.025/8)+rD**2/(4*EPS/16)+rV2**2/(4*MU/16)+rV4**2/(4*MU*EPSI/16)); rh=rc-1.1e-6
        L=max(L,(rA+rV0/sq(MU))/rh+Xi/sq(rh))
    rows.append(dict(id=i,rho_old=cert['rho_c'],rho_new=rc,certified=bool(ok),level_new=L,G1=g1,G3=g3,q=q)); lev=max(lev,L)
    print(i,sl[0],sl[-1],'rho',cert['rho_c'],'->',rc,ok,'level %.3e'%L,'G1 %.3f G3 %.2e xstrip %s'%(g1,g3,['%.1e'%v for v in q]),flush=True)
json.dump(rows,open('q_linear_gaps.json','w'),indent=1)
print('min rho',min(r['rho_new'] for r in rows),'max level',lev,'all cert',all(r['certified'] for r in rows))
