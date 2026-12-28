"""make tipg.py, raycylg.py, c7g.py from my round-4 scripts by explicit replacements (each must hit)"""
import sys,os
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; O=T+'R_WITN5/scripts/'
def mk(src,dst,rep):
    s=open(T+'R_WITN4/scripts/'+src).read()
    for a,b,*n in rep:
        assert s.count(a)>=1,(dst,a[:80]); assert not n or s.count(a)==n[0],(a[:60],s.count(a)); s=s.replace(a,b)
    open(O+dst,'w').write(s)
IMP="sys.path.insert(0,'%s'); from s1 import *\nfrom chain import Chain\n"%O
mk('tipz.py','tipg.py',[("from s1 import *\n",IMP,1),('c6tipE_table','c6tipG_table'),('R_WITN4/out/tipz','R_WITN5/out/tipg'),
 ("tk=[kn(c)","CH=Chain(F_,B,2,le,used); CC=CH.c; print('chain',CH.N,len(bad),bad[:3],round(time.time()-t0),flush=True)\nif CH.N!=n: bad.append(('N',CH.N))\ntk=[kn(c)",1),
 ("    if c not in (424,450,536,549,584,752,754): continue\n","",1),
 ("    # --- finite clauses, exact\n","    zc=CC[c]; ej=zc['eps']; eL=zc['eg']/Lm; Dr,Vmx=G_('Dr'),G_('Vm'); le('dist',ep+(ep_+Vmx)+(Dr+dg)/Lm,de,c); le('mcP',ej[0],mc,c,True)\n",1),
 ("le('sx',ep*Lp,mc*sx,c)","le('sx',ep*Lp,(mc-ej[0])*sx,c)",1),("le('dd',D[i]+K[i]*sx,dd[i],c)","le('dd',D[i]+K[i]*sx+ej[i],dd[i],c)",1),
 ("le('P3',Du+(ep_+ms*sx/Lm),Pv[3],c)","le('P3',Du+(ep_+(ms+ej[0])*sx/Lm),Pv[3],c)",1),
 ("le('tan_b',D[0],Fr(1,1000),c); le('tan_c',(1+(ta+2*D[0])**2)*D[0]*Fr(1001,1000),dt,c)","le('tan_b',D[0]+ej[0],Fr(1,1000),c); le('tan_c',(1+(ta+2*(D[0]+ej[0]))**2)*(D[0]+ej[0])*Fr(1001,1000),dt,c)",1),
 # residuals: explicit gP
 ("    g0=gpos(e,Xs[0]); gI=","    def footP(x,q,pr): re,im=CH.gs(c,x); sn,co=pr[4].sin(),pr[4].cos(); return ((re-q[0])*sn-im*co)/q[1]-pr[3],((re-q[0])*co+im*sn)/q[1]-pr[2]\n    if not CH.inJ(c,Xa-A_(sx),Xb_+A_(sx)): bad.append(('XJ',c))\n    g0=gpos(e,Xs[0]); posd=g0-CH.g(c,Xs[0]); le('posind',up(posd.real)+up(posd.imag),A_(zc['eg']),c); gI=",1),
 ("fm,fI=foot(Xm,e,g0,None,q,prof[0],M),foot(XI,e,None,gI,q,prof[1],M+1); le(tag+'F',PAD+","fm,fI=footP(Xm,q,prof[0]),footP(XI,q,prof[1]); le(tag+'F',A_(eL)+",1),("le(tag+'V',PAD+","le(tag+'V',A_(eL)+",1),
 ("    gr=gpos(er,rm); f1=" if False else "gr=gpos(er,rm); f1=foot(rs,er,gr,None,QB,prof[0],M); f2=foot(rI,er,None,gr+acb(z1,z1)*up(rI[0]-rm),QB,prof[1],M+1)\n","le('Dr',supP(rs-Xm,rI-XI,aA-mA,bA-mA,r),A_(Dr),c); le('Vm',supP(Vm,VI,aA-mA,bA-mA,r),A_(Vmx),c)\n",1),
 ("    le('dist',(sup8(f1[0],f2[0],r)**2+sup8(f1[1],f2[1],r)**2).sqrt()+PR+A_(dg)/A_(Lm),A_(de),c)\n","",1),
 ("dm,dI=thx(Xm,e)-prof[0][4],thx(XI,e)-prof[1][4]","dm,dI=CH.ths(c,Xm)+arb.pi()/2-prof[0][4],CH.ths(c,XI)+arb.pi()/2-prof[1][4]",1),
 ("le('tan',sup8(tm,tI,r)+PAD","le('tan',supP(tm,tI,aA-mA,bA-mA,r)",1),("pI[i],r)+PAD,A_(nm)","pI[i],r),A_(nm)",1),
 ("Kx=[[kj(x,e,j) for j in (0,1)] for x in (Xm,XI)]","Kx=[[CH.ths(c,x,j+1) for j in (0,1)] for x in (Xm,XI)]",1),
 ("supt=sup8(tm,tI,r)","supt=supP(tm,tI,aA-mA,bA-mA,r)",1),
 ("to=(B.th(0,xo,e)-(TH","to=(CH.tha(c,xo)+arb.pi()/2-(TH",1),("QB[1]*B.th(1,xo,e),QB[1]**2*B.th(2,xo,e)","QB[1]*CH.tha(c,xo,1),QB[1]**2*CH.tha(c,xo,2)",1),
 ("SP=60","SP=24",1),("B=Base(180,arb(1));","B=Base(180,arb(1)); ctx.prec=256;",1),
])
s=open(O+'tipg.py').read(); i=s.index("    # exact foot of the frames q0"); j=s.index("    # BoxG, lamB: pieces"); 
new='''    # LamG.foot: ANY solution (x,u): x(s) in X(s)+-sx (near), |fF(gP(x))|<=el, |u-fV(gP(x))|<=el, all q in the cube.  Centre value from the foot equation by the mean value theorem, coefficients < M from the two ODEs, coefficient M on the cell from the box.
    el=A_(eL); sb_=z1*sxA; fc=[v[0] for v in footP(Xm,QB,prof[0])]; ang=CH.tha(c,Xs[0]+sb_)+arb.pi()/2-prof[0][4][0]
    # d/dx fF(gP x) = Re-part of Q' in the frame: enclosure through e^{i thP} and tau
    ta_=A_(zc['tau']); dF,dV=(ang.cos()+z1*ta_)/QB[1],(ang.sin()+z1*ta_)/QB[1]
    if not dF>0: bad.append(('slope',c))
    dx_=(-(fc[0]+z1*el))/dF; x0_=Xs[0]+dx_; u0_=fc[1]+dV*dx_+z1*el
    def ode(x0,u0,pr,NN):
        x,u=arb_series([x0],NN),arb_series([u0],NN)
        for _ in range(NN+1): d=CH.ths(c,x)+arb.pi()/2-pr[4]; a=1-pr[0]*u; x,u=intser(a/d.cos()*QB[1],x0,NN),intser(a*d.sin()/d.cos(),u0,NN)
        return x,u
    MO=12; tr=lambda s,N:arb_series([s[i] for i in range(N)],N); pm_,pI_=[tr(v,MO) for v in prof[0]],[tr(v,MO+1) for v in prof[1]]; xs_,us_=ode(x0_,u0_,pm_,MO)
    xR=arb(Xs[0].mid())+z1*(supP(Xm-Xs[0],XI-Xs[0],aA-mA,bA-mA,r)+sxA); uR=arb(Vs[0].mid())+z1*(supP(Vm-Vs[0],VI-Vs[0],aA-mA,bA-mA,r)+A_(ep_+(ms+ej[0])*sx/Lm)); xT,uT=ode(xR,uR,pI_,MO+1)
    P5=[[f(arb_series([v,1],MO+q)) for q,v in ((0,mA),(1,I))] for f in (sb.psi3,sb.h2)]; al2=QB[2]; wc_=us_-P5[0][0]*al2-P5[1][0]*(al2*al2); wT=uT-P5[0][1]*al2-P5[1][1]*(al2*al2); hz=up(bA-aA)*Q(1000001,2000000*16)
    for j in range(4):
        dq=arb_poly([wc_[i+j]*perm(i+j,j) for i in range(MO-j)]); v=arb(0)
        for z in range(16): v=v.max(sum((up(y)*hz**i for i,y in enumerate(dq(arb_poly([aA-mA+(bA-aA)*Q(2*z+1,32),1])).coeffs())),arb(0)).upper())
        v+=up(wT[MO])*perm(MO,j)*r**(MO-j); W0r[j]=max(W0r[j],float(v/A_(W0[j]))); le('W0',v,A_(W0[j]),c)
'''
s=s[:i]+new+s[j:]; s=s.replace("from math import comb,factorial","from math import comb,factorial,perm")
assert s.count("dDt=(1+(supt+kk[0]*sxA*2)**2)*kk[0]*sxA")==1 and s.count("DL=[dDt,QB[1].upper()*kk[1]*sxA,QB[1].upper()**2*kk[2]*sxA,A_(ep_+ms*sx/Lm)]")==1
s=s.replace("dDt=(1+(supt+kk[0]*sxA*2)**2)*kk[0]*sxA","kp=[CH.supth(c,j,Xa-sxA,Xb_+sxA) for j in (1,2,3)]; dDt=(1+(supt+kp[0]*sxA*2)**2)*kp[0]*sxA").replace("DL=[dDt,QB[1].upper()*kk[1]*sxA,QB[1].upper()**2*kk[2]*sxA,A_(ep_+ms*sx/Lm)]","DL=[dDt,QB[1].upper()*kp[1]*sxA,QB[1].upper()**2*kp[2]*sxA,A_(ep_+(ms+ej[0])*sx/Lm)]")
open(O+'tipg.py','w').write(s)
mk('raycyl60.py','raycylg.py',[("from s1 import *\n","sys.path.insert(0,'%s'); from s1 import *\nfrom chain import Chain\n"%O,1),('c6cyl_table','c6cylG_table'),('c6ray_table','c6rayG_table'),('c6tipE_table','c6tipG_table'),('R_WITN4/out/raycyl60','R_WITN5/out/raycylg'),
 ("C=LD('c6cylG_table.json');","ctx.prec=256; C=LD('c6cylG_table.json');",1),
 ("X0,XL,X1=[P(Y_[k]) for k in ('X0','XL','X1')]","X0,XL,X1=[P(Y_[k]) for k in ('X0','XL','X1')]; used=set(); CH=Chain(Y_,B,3,le,used); NB=CH.N; OF=int(Y_['o']); ck('oN',int(Y_['n'])+OF<=NB); print('chain',NB,OF,len(bad),bad[:3],flush=True)\ndef yP(x):\n    k=[k for k,z in enumerate(CH.c) if z['lo']<=x<=z['hi']][0]; return ((CH.g(k,A_(x))-A_(q0[0]))*er).real,A_(CH.c[k]['eg'])\ndef YU(x): a,e=yP(x); return a+e\ndef YLO(x): a,e=yP(x); return a-e",1),
 ("yB(A_(a))+DG","YU(a)+DG",1),("yB(A_(X0))+DG","YU(X0)+DG",1),("yB(A_(XL))-DG","YLO(XL)-DG",1),("yB(A_(X1))-DG","YLO(X1)-DG",1),
 ("le('lo',yB(aA)+","ck('xJ',CH.c[i+OF]['lo']<=a and b<=CH.c[i+OF]['hi'],i); zz=CH.c[i+OF]; k=i+OF; eps=[A_(v) for v in zz['eps']]; eL=A_(zz['eg'])/A_(LmA)\n    le('lo',YU(a)+",1),("yB(bA)-A_(dgm+R),i,True)","YLO(b)-A_(dgm+R),i,True)",1),
 ("us=(s-B.x[e])/B.h[e]; th=comp(B.I[e],us)*B.h[e]+B.th0[e]-arb.pi()/2-beta","th=CH.ths(k,s)-beta",1),
 ("((gpos(m)-QB[0])*er/QB[1]).real","((CH.g(k,m)-QB[0])*er/QB[1]).real",1),
 ("Ks=[comp(B.D[e][j],us)/B.h[e]**j*QB[1]**(j+1) for j in range(3)]","Ks=[CH.ths(k,s,j+1)*QB[1]**(j+1) for j in range(3)]",1),
 ("PD=[A_(d[0])]+[QB[1].upper()**j*A_(d[j]) for j in (1,2,3)]","PD=[A_(d[0])+eps[0]]+[QB[1].upper()**j*(A_(d[j])+eps[j]) for j in (1,2,3)]",1),
 ("yy=pl[0]+z1*(","yy=pl[0]+z1*(eL+",1),
 ("+up(f[1][0][j][N])*r**N+arb('1e-22'); v4","+up(f[1][0][j][N])*r**N+arb('1e-22')+dyB*eL; v4",1),
 ("; v4[j]=v4[j].max((s_+","; v4[j]=v4[j].max((s_+",1),
 ("        for j in range(4):\n            pl=arb_poly([f[0][0][j][q]","        for j in range(4):\n            dyB=up(Z4(arb_series([yy,1],2),*[arb_series([bx],2) for bx in box])[j][1]); pl=arb_poly([f[0][0][j][q]",1),
])
mk('c7x.py','c7g.py',[("from lb import *\n","sys.path.insert(0,'%s'); from lb import *\n"%O,1),('c7_table.json','c7G_table.json')])
s=open(O+'c7g.py').read().replace('R_WITN4/out/c7x','R_WITN5/out/c7g'); assert 'R_WITN4' not in s; open(O+'c7g.py','w').write(s)
