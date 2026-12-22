from handoff import *
res={}
def ev(tc,verbose=True):
    B=Base(f'{OUT}/base_180_{tc}.npz'); (xc,L,al),f=solve_frame(B); sc=np.exp(B.lnlam); lam=sc*L; R=[]
    def add(n,v,th,ok=None): R.append((n,v,th,bool(v<=th) if ok is None else bool(ok)))
    add('lam<=6.75e-5',lam,6.75e-5); add('|alpha|<=1.5e-4',abs(al),1.5e-4)
    for i in range(3): add(f'h1_constr {i+1} (|<wt,f_i>|)',abs(f[i]),1e-14)
    l,u,u1,u2,u3,r=chart_u(B,xc,L,Xq); E=energies(wjets([u,u1,u2,u3],al,Xq)); add('sqrt(LamOf)<=5e-8',E[3]**.5,5e-8)
    # tip chart on the whole [-60,60], literal two-arm evaluation
    x=np.linspace(-60,60,4801); l,u,u1,u2,u3,r=chart_u(B,xc,L,x); s=S.st(x); th=np.pi-np.pi*l/B.ell; dl=(1-s['k']*u)
    add('tip chart residual',r,1e-9); add('theta strictly decreasing: max dtheta/dx',float(np.max(np.diff(th))),0.); add('evenness u(-x)=u(x)',float(np.max(abs(u-u[::-1]))),1e-9)
    add('theta(-x)=2pi-theta(x)',float(np.max(abs(th+th[::-1]-2*np.pi))),1e-12); add('theta(0)=pi',abs(th[2400]-np.pi),1e-12)
    add('gs_ku',float(np.max(abs(s['k']*u))),.5); add('gs_du',float(np.max(abs(u1))),1.)
    y=np.concatenate([np.geomspace(14,700,1500)]); ly,h,F,ang,yr=chart_h(B,xc,L,y); vt=np.pi-np.pi*ly/B.ell
    add('ray chart residual |y|',float(np.max(abs(yr-y)/y)),1e-12); add('ray angle max',float(np.max(abs(ang))),np.pi/2); add('vartheta strictly decreasing: max',float(np.max(np.diff(vt))),0.)
    x0=np.interp(-vt[0],-th,x); add('link x0 in [0,60]',x0,60.,0<=x0<=60)
    l0=chart_u(B,xc,L,np.array([x0]))[0][0]; add('link mismatch (interp)',abs(l0-ly[0]),1e-5)
    d=(th[-1]-th[2400])*(vt[-1]-vt[0]); add('dir >=0',d,0.,d>=0)
    d=(0-np.pi)*(th[-1]-np.pi); add('far_end sign, thetaEnd=pi-pi=0',d,0.,d>=0)
    yy,ww=geo(14,60); fj=sD(chart_h(B,xc,L,yy)[2],yy); U=U1D(al,yy)
    for j,t in enumerate((1e-8,1e-6,1e-3)): add(f'h2 j={j}',shellE(fj[j]-U[j],yy,ww),t)
    yy,ww=geo(60,700,40); fj=sD(chart_h(B,xc,L,yy)[2],yy); U=U1D(al,yy)
    for j,t in enumerate((1e-6,5e-6,1e-5)): add(f'h2f j={j}',shellE(fj[j]-U[j],yy,ww),t)
    m=np.zeros(4)
    for yw in np.linspace(50,253.125,42):
        yy,ww=geo(yw,1.5*yw,4); fj=sD(chart_h(B,xc,L,yy)[2],yy); U=U1D(al,yy); m=np.maximum(m,[shellE(fj[j]-U[j],yy,ww) for j in range(4)])
    for j,t in enumerate((2e-7,1e-5,1e-5,1e-5)): add(f'h3 j={j}',m[j],t)
    lc=chart_h(B,xc,L,np.array([200.]))[0][0]; c=cyl(B,xc,L,lc,50,3,sc); add('K4 centre vartheta 200',c['sup'][3],.06); add('K4 graph arc',0 if c['mono'] else 1,0)
    def fam(name,ls,LL,X,M,K,s0,m2,n3):
        w=dict(M=0,K=0,s=0,m=0,n=0); mono=True; lo=1e99;hi=-1e99; arg=None
        for a in ls:
            c=cyl(B,xc,L,a,LL,X,sc); mono&=c['mono']; j=c['sup']; q=max(j)
            if q>w['M']: arg=a
            w=dict(M=max(w['M'],q),K=max(w['K'],c['I5']**.5),s=max(w['s'],j[0]),m=max(w['m'],j[1]),n=max(w['n'],c['I3']**.5)); lo=min(lo,c['lr'][0]);hi=max(hi,c['lr'][1])
        add(name+' graph arcs',0 if mono else 1,0); add(name+' max|h^(1..4)|<=M',w['M'],M); add(name+' ||h5||<=M',w['K'],M); add(name+' slope',w['s'],s0); add(name+" |h''|",w['m'],m2); add(name+" ||h'''||",w['n'],n3)
        print('  ',name,len(ls),'centres, l-range covered',lo,hi,'worst centre l',arg)
    fam('H5 cone',chart_h(B,xc,L,np.linspace(300,380,17))[0],50,3,.12,.18,.08,.03,.004)
    l49=chart_h(B,xc,L,np.array([490.]))[0][0]; fam('H5 far',np.concatenate([np.geomspace(l49,B.ell,220),B.ell-np.linspace(0,300,13)]),113,2,.15,.3,.08,.04,.004)
    v7=vt[-1]; v4=np.pi-np.pi*l49/B.ell; add('HandOffFar: 0<=vartheta(700)<=vartheta(490)',v7,v4,0<=v7<=v4)
    res[tc]=dict(P1=dict(lam=lam,alpha=al,xc_rescaled=xc,L=L),clauses=[(n,float(v),float(t),o) for n,v,t,o in R],
      witness=dict(ell=B.ell,x=x[2400::200].tolist(),u=u[2400::200].tolist(),theta_label=th[2400::200].tolist(),l=l[2400::200].tolist(),
      y=[14,60,200,490,700],l_y=np.interp([14,60,200,490,700],y,ly).tolist(),h=np.interp([14,60,200,490,700],y,h).tolist(),vartheta=np.interp([14,60,200,490,700],y,vt).tolist(),thetaEnd=0.0))
    print('=== tc',tc,'P1: lam',lam,'alpha',al,'xc',xc,'E',E)
    for n,v,t,o in R: print(f"{'ok  ' if o else 'FAIL'} {n:45s} {v: .6e}  thr {t: .4e}")
    print('u(0..60 step5)',u[2400::200]); print('l(y=14,60,200,490,700)',res[tc]['witness']['l_y'],'h',res[tc]['witness']['h'])
for tc in('-1','+0','+1'): ev(tc)
json.dump(res,open(OUT+'/clauses.json','w'),indent=1)
