"""M-1: the f3 of the original chain (steps 3 and 4), recomputed with my own integrator from its defining data.
Original object (read from step3/gen_hs3.py build_A2, step3/inA5.txt; step 4 reads it through agent_mod/ibp/ibp_boxes.py <- step3/outA5.txt):
  W'''' = -k^2 W'' + (km+q/4) W' + (1/2-lamt) W,  lamt the exact double slowLAMT;  W^(j)(x0) = rho(x0) ws_j,  x0 = 32-sigma_tip,  ws_j the four doubles of inA5.txt.
  F = W/rho;  f3 = chi F - a eta1 - b eta3 (Lean f3Of S F).
Own work: backward rigorous Taylor integration (order N+1 remainder) to x=0; then every CAPD box row (ws0..3 over its sub-interval) is compared."""
import sys,os,pickle,time,json,hashlib; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb,arb_series,arb_poly,ctx,fmpq
import adj; from adj import rec,coeffs,N,HX
import base; from base import S,Q,SCR,rho,sig,LAMT,ser,tm,hull
ST3='/home/claude/s1spec/step3/'
def initdata():
    L=open(ST3+'inA5.txt').read().splitlines(); i=[j for j,l in enumerate(L) if l.startswith('24 6 kk')][0]+25
    par=dict((l.split()[0],l.split()[1:]) for l in L[1:10]); nB=int(L[0].split()[0]); rows=[tuple(map(float,l.split())) for l in L[i:i+nB]]
    names=L[10].split('var:')[1].split(';')[0].split(','); st=rows[names.index('st')]; ws=[rows[names.index('ws%d'%j)] for j in range(4)]
    assert all(a==b for a,b in ws); nc=int(L[i+nB]); o=i+nB+1+nB; r0=[tuple(map(float,l.split())) for l in L[o:o+nc]]; bx=[tuple(map(float,l.split())) for l in L[o+nc:o+nc+nB]]
    C=[list(map(float,l.split())) for l in L[i+nB+1:o]]
    assert all(bx[names.index('ws%d'%j)]==(0.0,0.0) and all(c==0 for c in C[names.index('ws%d'%j)]) for j in range(4))   # no box: exact initial data
    assert par['lamt'][0]==par['lamt'][1] and Q(float(par['lamt'][0]))==Q(LAMT),'lamt'
    return [a for a,b in ws],float(par['T0'][0]),st,r0[0]
def advance(d,i,tb,h,a0,out=False):
    """state d=(W,W',W'',W''') at x_i+tb; step h (ball point, may be negative) with rigorous remainder; optional Taylor coefficients"""
    A2,A1=coeffs(tb,i); w=rec([d[0],d[1],d[2]/2,d[3]/6],A2,A1,a0,N); h=arb(h); I=arb(0).union(h); B2,B1=coeffs(tb+I,i)
    f=lambda u:[u[1],u[2],u[3],B2[0]*u[2]+B1[0]*u[1]+a0*u[0]]
    U=[x+I*y for x,y in zip(d,f(d))]
    for it in range(80):
        T=[x+I*y for x,y in zip(d,f(U))]
        if all(u.contains(t) for u,t in zip(U,T)): break
        U=[arb(t.mid(),t.rad()*arb('1.2')+u.rad()*arb('0.1')+arb('1e-200')) for t,u in zip(T,U)]
    else: raise RuntimeError('apriori')
    w.append(rec([U[0],U[1],U[2]/2,U[3]/6],B2,B1,a0,N+1)[N+1]); r=[]
    for e in range(4):
        s=arb(0)
        for j in range(len(w)-1,e-1,-1):
            b=1
            for t in range(e): b*=(j-t)
            s=s*h+w[j]*b
        r.append(s)      # derivative values
    return (r,w) if out else r
def build():
    t=time.time(); ctx.prec=700; ctx.cap=N+4; ws,T0,_,_=initdata(); a0=arb(1)/2-Q(LAMT); x0=32-sig; h=arb(HX); i=547
    print('init ws',ws,'x0',x0.str(20),'T0',T0,flush=True); r0=(-(1+x0*x0).log()*2/3).exp(); r0=(-(((1+x0*x0).log()*2/3).exp())/4).exp()
    d=[r0*Q(z) for z in ws]; tb=x0-arb(fmpq(i,16)); keep=[None]*548
    d=advance(d,i,tb,-tb,a0)
    for i in range(547,-1,-1):
        if i<547: d=advance(d,i,h,-h,a0)
        chk,w=advance(d,i,arb(0),h,a0,True); keep[i]=w
        if i%80==0: print(i/16,[float(z) for z in d],float(d[0].rad()),round(time.time()-t),flush=True)
    F1=d[1]; F3=d[3]+d[1]              # F=W e^phi: F'(0)=W'(0) e^{1/4}, F'''(0)=(W'''+3 phi''(0) W')e^{1/4}, phi''(0)=1/3
    e=(arb(1)/4).exp(); F1=F1*e; F3=F3*e; print('F(0),F1,F3',(d[0]*e).str(15),F1.str(12),F3.str(12))
    op=260; ctx.prec=op; st=lambda z:(z.mid().str(70,radius=False),float(z.rad().upper())*(1+1e-9)+float(abs(z).upper())*1e-68+1e-300)
    pickle.dump(dict(lam=LAMT,kind='step4',T0=T0,F1=st(F1),F3=st(F3),pieces=[[st(z) for z in w] for w in keep]),open(SCR+os.environ.get('INDEP_ADJ','adj4.pkl'),'wb')); print('saved',round(time.time()-t),flush=True)
if __name__=='__main__': build()
