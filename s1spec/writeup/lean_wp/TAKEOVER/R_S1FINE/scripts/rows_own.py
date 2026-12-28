"""own certified values of thin rows; profile = own.py (Lean polynomials directly, no Taylor steps); psi3,h2 = base.py's reader of the Lean text (not S1 dependent)"""
import sys,os; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'R_S1FINE/scripts')
import own; from own import *
os.environ['INDEP_PROF']='prof_A.pkl'; os.environ['INDEP_ADJ']='adj_A.pkl'; sys.path.insert(0,T+'R_S1FINE/tmp/re/scripts')
import base; from base import psi3,h2,ser
ctx.prec=250; ctx.cap=40
sg=own.SIG; X1=32-sg
def rep(n,v,lit,sense='<='): l=Q(lit); print(n,v.str(22),'lit',lit,'PASS' if bool(v<=l if sense=='<=' else v>=l) else 'NOT','room %.3e'%float((l-v if sense=='<=' else v-l)/abs(l)),flush=True)
# ---- drift CA1: f=q/(1-|k|(|u0|+0.02)), |u0|<=al|psi3|+al^2|h2|
al=Q(Fr(1,4000))
def u0b(X,j=0):
    a=psi3(ser(X,j+1)); b=h2(ser(X,j+1)); return al*abs(a[j])+al*al*abs(b[j])
def P(x): return prof(x+sg)
def val(X):
    k,m,p,q=prof_ball(X); return abs(q)/(1-abs(k)*(u0b(X)+Q(Fr(1,50))))
def prof_ball(X):
    """enclosure over a ball of x: value at the midpoint + mean value with k'=m,m'=p/4,p'=-kq,q'=1+kp and crude Lipschitz bounds |m|<=3,|p/4|<=1,|kq|<=20,|1+kp|<=7 (checked below)"""
    m_=arb(X.mid()); r=X.rad(); v=P(m_); L=[3,1,20,7]; return [a+arb(0,(arb(r)*l).upper()) for a,l in zip(v,L)]
# Lipschitz constants: check on a grid with their own Lipschitz margins
g=0; 
for i in range(0,3440):
    x=arb(fmpq(i,100))+arb(fmpq(1,1000))
    k,m,p,q=P(x); g=max(g,float(abs(m)),float(abs(p/4)),float(abs(k*q))/20*3,float(abs(1+k*p))/7*3)
    assert float(abs(m))<2 and float(abs(p/4))<.95 and float(abs(k*q))<15 and float(abs(1+k*p))<6
hi=0
for i in range(0,3300):          # x<=33: crude cells of width 0.01
    X=arb(fmpq(2*i+1,200),0)+arb(0,Fr(1,200).numerator/200*1.0000001); v=val(X); hi=max(hi,float(v.upper()))
print('CA1 crude sup on x<=33:',hi,'(must be <32)')
# [33,X1]: f'>0. f=q/D, D>=1-1e-10; q'=1+kp>=1-1e-30; |D'|<=|m|(..)+|k||u0'| -> f'>=q'/D-q|D'|/D^2
k,m,p,q=P(arb(33)); b=[abs(z).upper() for z in (k,m,p)]
U=max(float(u0b(arb(fmpq(33*16+i,16))+arb(fmpq(1,32))+arb(0,1/32)).upper()) for i in range(0,21)); U1=max(float(u0b(arb(fmpq(33*16+i,16))+arb(fmpq(1,32))+arb(0,1/32),1).upper()) for i in range(0,21))
print('at 33: |k|,|m|,|p|',[float(z) for z in b],'sup|u0|,|u0p|',U,U1,'max |D\'| q',(float(b[1])*(U+.02)+float(b[0])*U1)*33)
rep('NumE0T.drift CA1 (at x_chi1, monotone)',val0:=(lambda x:(lambda v:abs(v[3])/(1-abs(v[0])*(u0b(x)+Q(Fr(1,50)))))(P(x)))(X1),Fr('32.00000000001086'))
# ---- Gram of f1,f2: integrals over sigma, x=sigma-sigtip; acb.integral with exact polynomials, radii added
def rho_(x): return (-(((1+x*x).log()*2/3).exp())/4).exp()
def s7(t): return t**4*(35-84*t+70*t*t-20*t**3)
def gram():
    I=[acb(0)]*3; err=[arb(0)]*3
    aco=lambda n,j:POL[n][j]
    for n in range(115):
        hi_=arb(1) if n<114 else Q(Fr(T0,2**80))+arb(0,Q(Fr(DT,2**100)).upper())
        kp=[POL[n][2],AK[n]]; 
        def F(j):
            def f(t,_):
                x=acb(Q(Sx))-(t+(2*n+1))/8-acb(sg); 
                c=lambda pl:acb_poly_eval(pl,t)
                p=c(POL[n][2]); th=TH[n].mid()-(c(AK[n])-AK[n](arb(-1)))/8; ps=th.cos()
                return (p*p,p*ps,ps*ps)[j]*rho_c(x)/8
            return f
        for j in range(3):
            I[j]+=acb.integral(F(j),acb(-1),acb(arb(hi_.mid())),rel_tol=arb(2)**-90,abs_tol=arb(2)**-90)
        rp=Q(RAD[n][2]); rt=arb(TH[n].rad())+Q(RAD[n][0])/4
        w=arb(1)/4; Pm=arb(3); err[0]+=w*(2*Pm*rp+rp*rp); err[1]+=w*(rp+Pm*rt+rp*rt); err[2]+=w*2*rt; 
        if n==114: err=[e+arb(hi_.rad())*10 for e in err]
    # tail sigma in [Sx,32], chi^2: |p|<=2.21e-16 (S1Facts.hp); f2 part: psi2=cos theta, theta=thinf+-1e-15
    a,b=Q(Sx),arb(32); 
    def chi(s): t=(32-s)/3; return s7(t)
    c2=(lambda t:t.cos()**2)(THINF)
    J=acb.integral(lambda s,_:rho_c(s-acb(sg)),acb(a),acb(29),rel_tol=arb(2)**-90,abs_tol=arb(2)**-90)+acb.integral(lambda s,_:rho_c(s-acb(sg))*chi(s)**2,acb(29),acb(b),rel_tol=arb(2)**-90,abs_tol=arb(2)**-90)
    err[0]+=arb('3e-31'); err[1]+=arb('3e-16')*J.real; I[2]+=J*acb(c2)+acb(arb(0,1e-14))*J
    return [i.real+arb(0,e.upper()) for i,e in zip(I,err)]
def acb_poly_eval(pl,t):
    v=acb(0)
    for j in range(pl.degree(),-1,-1): v=v*t+pl[j]
    return v
def rho_c(x): return (-(((1+x*x).log()*2/3).exp())/4).exp()
G=gram(); print('m00',G[0].str(20),'m01',G[1].str(20),'m11',G[2].str(20))
rep('NumMod.m00 hi',G[0],Fr('3.3456460019428195807')); rep('NumMod.m00 lo',G[0],Fr('3.3456459812956560462'),'>=')
nf=(((G[0]+G[2])/2)+(((G[0]-G[2])/2)**2+G[1]**2).sqrt()).sqrt(); rep('NumSpectral.nf12',nf,Fr('2.061961890736084'))
# ---- IR_d300: 3(A+s)^-3 (1-6s/(A+s)), A=(1-kU0)^2, s=U1^2; decreasing in s, increasing in z=kU0 (z<1) since s small; |.| (positive)
def cell(xa,xb,aa,ab):
    X=hull(xa,xb); A=hull(aa,ab); k=arb(0).union(prof_ball(X)[0]) if False else prof_ball(X)[0]
    s=ser(X,2); a=psi3(s); b=h2(s); u=A*a[0]+A*A*b[0]; u1=A*a[1]+A*A*b[1]; 
    z=max((abs(k)*(abs(u)+arb('0.001'))).upper(),arb(0)); l=(abs(u1).lower()-arb('0.001')); S=l*l if bool(l>0) else arb(0)
    Aa=(1-z)**2; J=Aa+S; return (3/J**3*(1-6*S/J)).upper()
from base import hull
def ir():
    lit=Q(Fr('3.000934511423112')); st=[(Q(Fr(41,4))+arb(fmpq(i,16)),Q(Fr(41,4))+arb(fmpq(i+1,16)),-al+al*j/8,-al+al*(j+1)/8) for i in range(96) for j in range(16)]; best=0; lo=0; n=0
    while st:
        c=st.pop(); n+=1; v=cell(*c)
        if bool(v<=lit): best=max(best,float(v)); continue
        w=float((c[1]-c[0]).upper())
        if w<1e-13: print('fail',c); return
        m=arb(((c[0]+c[1])/2).mid()); m2=arb(((c[2]+c[3])/2).mid())
        lo=max(lo,float(cell(c[0],c[0],m2,m2)))
        if w*0.02>float((c[3]-c[2]).upper())*20: st+=[(c[0],m,c[2],c[3]),(m,c[1],c[2],c[3])]
        else: st+=[(c[0],c[1],c[2],m2),(c[0],c[1],m2,c[3])]
    print('IR_d300: all cells <= literal',n,'cells; largest bound',repr(best),'largest point value',repr(lo))
ir()
