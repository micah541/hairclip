"""Lemma F constants (cconst): own cells (0.02 in the ramp, geometric in the core), own forms (far_sym.py), base from outer.py on tc balls.
sup lam_j (core rate), c_ji, r_ji, k_jj(at the pinned lam), A1, A2, re, eq, d30, gr_j. Residual part A(x) of beta enters as the T6 hull (cited, ~1e-12)."""
import sys;sys.path.insert(0,'.');exec(open('garding.py').read().split("\nif __name__")[0])
from math import comb
PC={r['slab']:r for r in json.load(open(S4+'p2/t8se/constants/constants_b1.json'))['per_slab']}; TC=json.load(open(S4+'t7/constants.json')); T6R={r['slab']:r for r in json.load(open(S4+'p2/t6c/residuals.json'))['per_slab']}
ctx.prec=128; KE=arb(PC[4]['Ke']) if 'Ke' in PC[4] else arb(TC['meta']['K_e']['value']); MUE_=arb('.036'); SX=arb('2.2490776515'); LN=(arb(22)/14).log(); DP=[arb(1)/4]*3+[arb(3)/2]; a_=arb('.01'); nu=arb('.001')
hu=lambda a,b:arb(a).union(arb(b)); pos=lambda a:hu(max(lo(a),0.),up(a)) if up(a)>0 else arb(0); sq=lambda a:ipw(abs(a),2); msq=lambda a:arb(max(0.,lo(a))).union(arb(up(a))).sqrt()
def lp(l):   # l: list of factor jet lists -> product jets
    r=l[0]
    for b in l[1:]: r=[sum((comb(m,i)*r[i]*b[m-i] for i in range(m+1)),arb(0)) for m in range(min(len(r),len(b)))]
    return r
def base(C,rA):
    cc=C.el.ser(float(C.um.mid()),float(C.r.mid()),0,12); r=C.r; ih=1/C.h; ks=[]; hw=C.h*r*arb(0,1); f=1
    for m in range(6):
        v=cc[m]*factorial(m); w=arb(0); rp=arb(1)
        for n in range(m+1,12): rp=rp*r; w=w+abs(cc[n])*(factorial(n)//factorial(n-m))*rp
        ks.append((v+w*arb(0,1))*ih**m)
    b2=[-z for z in lp([ks[:5],ks[:5]])]; kk=lp([ks[:5],ks[1:6]]); k1k1=lp([ks[1:5],ks[1:5]]); kk2=lp([ks[:4],ks[2:6]]); c0=[-3*u-4*v for u,v in zip(k1k1,kk2)]
    Q=pad(C.S[0]['Q'].coeffs(),1)[0]+hw*k1k1[0]; Am=[z+arb(0,1e-40) for z in lp([ks[:4],rA[1][C.e]])]; be=[Q-C.B.c*XSH-6*kk[0]+rA[0]]+[k1k1[m-1]-6*kk[m]+Am[m-1] for m in range(1,5)]; return ks,b2,c0,be
XSH=SX; MINR=float(os.environ.get('MINR','6e-4')); MINW=float(os.environ.get("MINW","4e-3"))
def ipw(a,k):
    a=a if k%2 else abs(a); r=a
    for _ in range(k-1): r=r*a
    return r
def P_(j,i,T,be,b2,c0):
    if j==3 and (j,i)==(3,-1): return -2*T[1]*c0[3]
    p=2*comb(j+1,j-i)*T[0]*c0[j-i]
    if i>=0 and j+1-i>=2: p=p+2*comb(j+1,j+1-i)*T[0]*be[j+1-i]
    if 1<=i<=j-1: p=p+2*comb(j+1,j+2-i)*T[0]*b2[j+2-i]
    if j==3 and i==0: p=p-2*T[0]*c0[3]
    return p
def core(y,yl,p):
    br=[]; sl_,sh_=lo(y/yl),min(1.,up(y/yl))
    if sl_<.5: br.append((y,[1/y,arb(0),arb(0),arb(0)],arb(0)))
    if sh_>.5:
        s=hu(max(sl_,.5),max(sh_,.5)); u=2*s-1; u=hu(max(0.,lo(u)),max(0.,up(u))); ps=arb_poly([0]*5+PS); f=[ps(u),ps.derivative()(u),ps.derivative().derivative()(u),ps.derivative().derivative().derivative()(u)]; Ph=(u-ps.integral()(u)+1)/2; Y=yl*Ph; br.append((Y,[(1-f[0])/Y,-2*f[1]/(yl*Y),-4*f[2]/(yl*yl*Y),-8*f[3]/(yl**3*Y)],(Ph-s*(1-f[0]))/Y))
    o=[]
    for Y,(L1,L2,L3,L4),xi in br:
        F=lambda k:arb(int(np.prod([p-i for i in range(k)])) if k else 1); l12=L1*L1
        o.append(([arb(1),F(1)*L1,F(2)*l12+F(1)*L2,F(3)*l12*L1+3*F(2)*L1*L2+F(1)*L3,F(4)*l12*l12+6*F(3)*l12*L2+F(2)*(3*L2*L2+4*L1*L3)+F(1)*L4],Y,xi))
    if len(o)==1: return o[0]
    return [a.union(b) for a,b in zip(o[0][0],o[1][0])],o[0][1].union(o[1][1]),o[0][2].union(o[1][2])
S0P=arb_poly([35,-84,70,-20]); SGP=[S0P]
for l in range(4): # S^(l)=u^(4-l) s_l -> s_{l+1}=(4-l)s_l+u s_l'
    q0=SGP[-1]; SGP.append((4-l)*q0+arb_poly([0,1])*q0.derivative())
def ramp(y,p):
    t=(y/14).log()/LN; t=hu(max(0.,lo(t)),min(1.,max(0.,up(t)))); sg=[P(t) for P in SGP]; s0=S0P(arb(up(t))).union(S0P(arb(lo(t)))); sg[0]=s0      # sigma0 decreasing on [0,1]
    i=1/(y*LN); t1,t2,t3,t4=i,-i/y,2*i/y**2,-6*i/y**3; tp=lambda k:ipw(t,k) if k else arb(1)
    ch=[{0:arb(1)},{1:t1},{2:t1*t1,1:t2},{3:t1**3,2:3*t1*t2,1:t3},{4:t1**4,3:6*t1*t1*t2,2:3*t2*t2+4*t1*t3,1:t4}]
    et=[sum((c*tp(4-l)*sg[l] for l,c in d.items()),arb(0)) for d in ch]
    def E(m,n):   # eta^(m)eta^(n)/eta
        if not m or not n: return et[m+n]
        return sum((ca*cb*tp(4-la-lb)*sg[la]*sg[lb]/s0 if la+lb<=4 else ca*cb*sg[la]*sg[lb]/(s0*tp(la+lb-4)) for la,ca in ch[m].items() for lb,cb in ch[n].items()),arb(0))
    e2=[sum((comb(m,k)*E(k,m-k) for k in range(m+1)),arb(0)) for m in range(5)]; Z=[int(np.prod([p-i for i in range(k)])) if k else 1 for k in range(5)]; Z=[z*y**(p-k) for k,z in enumerate(Z)]
    Tt=[28*sum((comb(m,k)*e2[k]*Z[m-k] for k in range(m+1)),arb(0)) for m in range(5)]; return et[0],Tt,Z[0]
FF_=lambda x:x+2*x**3/3+x**5/5
def RJ(sl):   # cited: T6 hulls of the residual jets r..r''' per element (tiny)
    z=np.load(S4+'p2/t6c/jets/jets_%03d.npz'%sl); return [[arb(0,float(np.abs(z[n][e]).max())*1.0001) for n in('r','r1','r2','r3')] for e in range(z['r'].shape[0])]
def slab(sl,tc,hw,W,fine=1.):
    B=W.at(arb(tc,hw)); pc=PC[sl]; sca=T6R[sl]['scalars']; rA=(arb(0,10*sca['sup_A_end']+1e-13),RJ(sl)); yl=B.ell-SX; Dabs=arb(sca['sup_A_end']+sca['sup_eps_ell']); xa=14+SX; xb=22+SX; Fa=FF_(xa); eps0=KE+((FF_(xb)-Fa)/MUE_).sqrt(); R={}; lev=[]
    nV=arb(pc['norms']['nV'])
    for j in range(4):
        n=2 if j==3 else 1; p=2*j-2; mj=(arb('.5')/arb('.8828125'))**p if p>0 else arb(1); ej=Dabs/mj; n3=pc['lev'][str(j)].get('n3') or {}; kN=arb(n3.get('kN',0)); kF=arb(n3.get('kF',0)); lev.append(dict(p=p,n=n,ej=ej,dF=a_*n/8+ej*(2/yl+arb(5)/4)+kF+kN/4,kN=kN,S=-9.,c={},r={},k=0.,I=[arb(0)]*4,pe=0.,Ir=arb(0),Irn=arb(0),g=arb(0),lam=arb(pc['lev'][str(j)]['lam'])))
    dD=(B.dlnl-B.c)*yl+B.dlnl*SX       # l_tau - c y_l
    st=list(cellsof(B,float(xa.mid()),float(xb.mid()),lambda x:.02*fine))
    while st:
        e,ua,ub=st.pop()
        C=Cell(B.els[e],B,ua,ub); C.el=B.els[e]; C.e=e; x0,h=B.els[e].x,B.els[e].h; x=x0+h*(C.um+C.r*arb(0,1)); y=x-SX; ks,b2,c0,be=base(C,rA); ln=h*(ub-ua); Wi=ipw(1+x*x,2); eh=KE+msq((FF_(x0+h*(C.um+C.r))-Fa)/MUE_)
        bad=False; new=[]
        for j,L in enumerate(lev):
            PJ=pc['lev'][str(j)]; eta,Tt,Z=ramp(y,L['p']); T=[eta*z for z in Tt]; Tb=lp([T,b2]); Tbp=lp([T[:4],b2[1:]]); q_=-T[4]+(B.c*y-be[0])*T[1]+(1-2*j)*B.c*T[0]+(2*j+1)*be[1]*T[0]+Tb[2]-(j+1)*Tbp[1]+j*(j+1)*T[0]*b2[2]+2*c0[0]*T[0]
            P2=4*T[4]-2*Tb[2]; PT=ipw(4*Tt[2]-2*b2[0]*Tt[0],2)/(28*Z); qh=q_+P2/2+PT/(4*DP[j])+(a_*L['n']/4+L['ej']/2+L['kN']/2)*pos(T[2])+nu*abs(T[2]); kv=up((qh+(L['lam']+L['dF'])*T[0])*Wi); bad|=kv>.9999*(PJ['k'][str(j)]-(PJ.get('n3') or {}).get('k33_add',0)); new.append(kv)
            for i in range(-1,j):
                pr=abs(P_(j,i,T,be,b2,c0))
                if i>=0: rv=up(pr*Wi); bad|=rv>PJ['r'][str(i)]; new.append((i,rv))
                else: new.append((-1,up(pr*Wi),ln*pr*eh*eh))
            new.append((ln*ipw(2*Tt[0]*c0[3],2)/(28*Z)*eh*eh if j==3 else arb(0),ln*T[0]*ipw(ks[1] if j==0 else ks[j+1],2)))
        if bad and ub-ua>MINR: m_=(ua+ub)/2; st+=[(e,ua,m_),(e,m_,ub)]; continue
        it=iter(new)
        for j,L in enumerate(lev):
            L['k']=max(L['k'],next(it))
            for i in range(-1,j):
                v=next(it)
                if i>=0: L['r'][i]=max(L['r'].get(i,0.),v[1])
                else: L['pe']=max(L['pe'],v[1]); L['Ir']+=v[2]
            v=next(it); L['Irn']+=v[0]; L['g']+=v[1]
    st=list(cellsof(B,float(xb.mid()),float(B.ell.mid()),lambda x:(.006*x if x>30 else .05)*fine))
    while st:
        e,ua,ub=st.pop()
        C=Cell(B.els[e],B,ua,ub); C.el=B.els[e]; C.e=e; x0,h=B.els[e].x,B.els[e].h; x=x0+h*(C.um+C.r*arb(0,1)); y=x-SX; ks,b2,c0,be=base(C,rA); ln=h*(ub-ua); H2=pos((y**3-22**3)/84)
        bad=False; new=[]
        for j,L in enumerate(lev):
            PJ=pc['lev'][str(j)]; t,Y,xi=core(y,yl,L['p']); Tb=lp([t,b2]); Tbp=lp([t[:4],b2[1:]]); rate=L['p']*dD*xi-be[0]*t[1]-t[4]+(2*j+1)*be[1]+Tb[2]-(j+1)*Tbp[1]+j*(j+1)*b2[2]+2*c0[0]+(4*t[4]-2*Tb[2])/2+ipw(4*t[2]-2*b2[0],2)/(4*DP[j])+(a_*L['n']/4+L['ej']/2+L['kN']/2)*pos(t[2])+nu*abs(t[2]); rv=up(rate); bad|=lo(B.c-rv-L['dF'])<PJ['lam']; T0=28*Y**L['p']; cv=[up(abs(P_(j,i,t,be,b2,c0))*Y**(j-i)) for i in range(j)]; bad|=any(v>PJ['c'][str(i)]-(2*PJ['A2'] if i==0 else 0) for i,v in enumerate(cv)); new.append((rv,cv))
        if bad and ub-ua>MINW: m_=(ua+ub)/2; st+=[(e,ua,m_),(e,m_,ub)]; continue
        for j,L in enumerate(lev):
            rv,cv=new[j]; L['S']=max(L['S'],rv); t,Y,xi=core(y,yl,L['p']); T0=28*Y**L['p']
            for i in range(j): L['c'][i]=max(L['c'].get(i,0.),cv[i])
            pe=ipw(P_(j,-1,t,be,b2,c0),2)*T0; L['I'][0]+=ln*pe; L['I'][1]+=ln*pe*H2
            if j==3: pn=ipw(2*c0[3],2)*T0; L['I'][2]+=ln*pn; L['I'][3]+=ln*pn*H2
            L['g']+=ln*T0*ipw(ks[1] if j==0 else ks[j+1],2)
    out={}
    for j,L in enumerate(lev):
        P=pc['lev'][str(j)]; A2=L['I'][1].sqrt(); lam=lo(B.c-L['S']-L['dF']); o={'lam':(lam,P['lam']),'k':(L['k'],P['k'][str(j)]-(P.get('n3') or {}).get('k33_add',0)),'A1':(up(eps0*L['I'][0].sqrt()),P['A1']),'A2':(up(A2),P['A2']),'re':(up((arb(L['pe'])*L['Ir']).sqrt()),P['re']),'gr':(up(L['g'].sqrt()/nV),P['gr'])}
        for i in range(j): o['c%d'%i]=(up(arb(L['c'][i])+(2*A2 if i==0 else 0)),P['c'][str(i)]); o['r%d'%i]=(L['r'][i],P['r'][str(i)])
        if j==3: o['eq']=(up((2*eps0**2*L['I'][2]+L['Irn'])/(2*a_)),P['eq']); o['d0']=(up(L['I'][3]/a_),P['d']['0'])
        out[j]=o
    return out
def rel(o): return {j:{k:float('%.2g'%((1-v[0]/v[1]) if k=='lam' else v[0]/v[1]-1)) for k,v in d.items()} for j,d in o.items()}
if __name__=='__main__':
    for a in sys.argv[1:]:
        sl,k=map(int,a.split(',')); t0=time.time(); W=Whole(sl); M=None
        for i in range(k):
            o=slab(sl,(2*i+1)/k-1,1/k*(1+1e-12),W); M=o if M is None else {j:{q:((min if q=='lam' else max)(M[j][q][0],v[0]),v[1]) for q,v in d.items()} for j,d in o.items()}
        print(sl,k,round(time.time()-t0,1)); [print('  ',j,d) for j,d in rel(M).items()]; print('   lam',[M[j]['lam'][0] for j in M],flush=True)
