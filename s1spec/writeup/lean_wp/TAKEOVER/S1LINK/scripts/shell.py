"""FluxShellNum (without W57) on OR=[57,60], and ShellProfNum."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import bx
from bx import *
import eit
from eit2 import djet
E_=mkE(leanx.Lean().load('Flux3/Defs.lean','Flux3/ShellNum.lean','K6/EIStatement.lean','K6/HairDefs.lean','K6/HairWeight.lean','EIS/Defs.lean','GraphOpDefs.lean'))
NF='CWFlow.Hairclip.Flux3.'; lit=lambda n:Q(E_[NF+'FSL.'+n])
OR=grid(57,60,1/16); R=None
S2=lambda a:pw(a,2)
def tabs():
    e=eit.ex(); wb=lambda a,b:(Fr(1,2),Fr(2,100))
    for n in ('c','c_a','c_b','d010','d010_a','d010_b','d100','d100_a','d100_b','d200','d200_a','d200_b','d110','d110_a','d110_b','d300','d300_a','d300_b','A0','A1','B0','B1','EA1','kU'):
        f=gen([e[n]],SY,'eit_'+n); l=lit('t_'+n); sq=n=='EA1'
        lo,hi=bsup(f,grid(57,60,1/32),wb,l*l if sq else l,both=not sq,maxn=20000)
        if sq: lo=lo.max(arb(0)).sqrt(); hi=None if hi is None else hi.sqrt()
        R.row('FluxShellNum.t_'+n,lo,hi,l)
def sa(fn,l):
    a=sup1(fn,OR,l); b=sup1(lambda x:-fn(x),OR,l); return a[0].max(b[0]),(None if None in(a[1],b[1]) else a[1].max(b[1]))
def one():
    for j in (1,2,3,4): R.row('FluxShellNum.z%d'%j,*sa(D_(zeta,j),lit('z%d'%j)),lit('z%d'%j))
    zz=lambda x:djet(zeta,x,5); psi2W=lambda x:S2(dpsi(x))-D_(dpsi)(x)
    cD=[lambda x,z:z[4]-2*dpsi(x)*z[3]+psi2W(x)*z[2],lambda x,z:4*z[3]-6*dpsi(x)*z[2]+2*psi2W(x)*z[1],lambda x,z:6*z[2]-6*dpsi(x)*z[1]+psi2W(x)*z[0],lambda x,z:4*z[1]-2*dpsi(x)*z[0]]
    L=E_.get(NF+'coefD2') if False else None
    for i in range(4): R.row('FluxShellNum.fa%d'%i,*sa(lambda x:cD[i](x,zz(x)),lit('fa%d'%i)),lit('fa%d'%i),note='coefD2 transcribed by hand from Flux3/Defs.lean:31-36')
    R.row('FluxShellNum.kap2',*sa(E_.get(NF+'kap2'),lit('kap2')),lit('kap2'))
    tc=lit('t_c'); J=1+arb(0,1)*tc; Jp=arb(0,1)*Q(E_[NF+'c1F']); J=hull(1-tc,1+tc); Jp=hull(-Q(E_[NF+'c1F']),Q(E_[NF+'c1F']))
    kU=lit('t_kU'); mt=lambda x:arb(0,1)*(((q(x)+1)/(1-kU))/10**6)
    # affine in (J,J',mt): evaluate at the corner signs
    import itertools
    c1=Q(E_[NF+'c1F'])
    def corners(nm,F,vars_,l,ab=True):
        lo=hi=None
        for sg in itertools.product((1,-1),repeat=len(vars_)):
            fn=lambda x:F(x,*[v(x,s) for v,s in zip(vars_,sg)])
            r=sa(fn,l) if ab else sup1(fn,OR,l)
            lo=r[0] if lo is None else lo.max(r[0])
            if r[1] is None: R.row('FluxShellNum.'+nm,lo,None,l); return
            hi=r[1] if hi is None else hi.max(r[1])
        R.row('FluxShellNum.'+nm,lo,hi,l,note='affine in the box variables: corners')
    vJ=lambda x,s:1+s*tc; vJp=lambda x,s:s*c1; vm=lambda x,s:s*(q(x)+1)/(1-kU)/10**6
    cc=lambda x:7*k(x)*m(x)+q(x)/4
    corners('G20',E_.get(NF+'pc20'),(vJ,vJp),lit('G20')); corners('G21',E_.get(NF+'pc21'),(vJ,),lit('G21'))
    corners('G10',lambda x,J,Jp:E_.get(NF+'pc10')(Sx,x,J,Jp),(vJ,vJp),lit('G10')); corners('G00',lambda x,J,Jp,mm_:E_.get(NF+'pc00')(Sx,x,J,Jp,cc(x)-mm_),(vJ,vJp,vm),lit('G00'),ab=False)
    # X0lin: (1+tc)|z4|+|(cc-mt) z1|
    corners('X0lin',lambda x,s1,s2,mm_:s1*(1+tc)*D_(zeta,4)(x)+s2*(cc(x)-mm_)*D_(zeta)(x),(lambda x,s:s,lambda x,s:s,vm),lit('X0lin'),ab=False)
    R.row('FluxShellNum.k2',*sup1(lambda x:k(x)*k(x),OR,lit('k2')),lit('k2')); l=lit('c0p'); R.row('FluxShellNum.c0p',*sa(lambda x:E_.get('CWFlow.Hairclip.EIS.c0p')(k(x),m(x),p(x),q(x)),l),l)
    v=sum((tint(wW,a,b) for a,b in OR),arb(0)); R.row('FluxShellNum.omW2',v.lower(),v.upper(),lit('omW2'))
def prof():
    al=Q(Fr(1,4000)); cU=Q(Fr(816,625)); pE=Fr(5123,5000); c=-sig
    dI=[Fr(z) for z in ('8.31165e-10','2.84762e-9','1.0725e-8','4.26808e-8','1.7588e-7')]; PI=[Fr(z) for z in ('2.82572e-15','4.40497e-19','5.3376e-22')]
    P1=lambda y:D_(psi3)(y+c)-rpow(y,pE)*cU; P2=lambda y:D_(h2)(y+c)
    th=lambda f:(lambda y:y*D_(f)(y))
    for kk in range(5):
        A=B=G=arb(0)
        for a,b in OR:
            r=tint(lambda y:(lambda u,v:[u*u/y,u*v/y,v*v/y])(P1(y),P2(y)),a-c,b-c,10); A+=r[0];G+=r[1];B+=r[2]
        v=al*al*A+2*al*al*al*abs(G)+pw(al,4)*B; R.row('ShellProfNum.dDint[%d]'%kk,v.lower(),v.upper(),dI[kk],note='sup over alpha attained at |alpha|=2.5e-4'); P1,P2=th(P1),th(P2)
    for i in range(3):
        A=B=G=arb(0); u_=D_(psi3,i+3); v_=D_(h2,i+3)
        for a,b in OR:
            r=tint(lambda x:(lambda u,v,y:[u*u/y,u*v/y,v*v/y])(u_(x),v_(x),x+sig),a,b,10); A+=r[0];G+=r[1];B+=r[2]
        v=al*al*A+2*al*al*al*abs(G)+pw(al,4)*B; R.row('ShellProfNum.Pint[%d]'%i,v.lower(),v.upper(),PI[i])
    # P2sq: int (al a+al^2 b)^4/sigma, a = 3rd derivative of psi3, b = of h2: expand in al, |al|=2.5e-4
    T=[arb(0)]*5
    for a,b in OR:
        def F(x):
            u,v=D_(psi3,3)(x),D_(h2,3)(x); s_=x+sig; u2,uv,v2=u*u,u*v,v*v; return [u2*u2/s_,u2*uv/s_,uv*uv/s_,uv*v2/s_,v2*v2/s_]
        T=[y+z for y,z in zip(T,tint(F,a,b,10))]
    v=sum(((T[j] if j%2==0 else abs(T[j]))*c*pw(al,4+j) for j,c in enumerate((1,4,6,4,1))),arb(0)); R.row('ShellProfNum.P2sq',v.lower(),v.upper(),Fr('1.49258e-28'),note='exact quartic in alpha')
if __name__=='__main__':
    for nm,f in (('one',one),('prof',prof),('tabs',tabs)):
        if len(sys.argv)>1 and nm not in sys.argv[1:]: continue
        R=Rep('shell_'+nm); f()
