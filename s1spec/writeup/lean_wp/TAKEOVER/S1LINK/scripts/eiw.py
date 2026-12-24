"""NumEIW S eiC (EIS/NumW.lean): every clause from the Lean text of the integrand."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
L=leanx.Lean().load('EIS/ConstS.lean','EIS/ConstT.lean','EIS/Const.lean','EIS/Defs.lean','K6/EIStatement.lean','K6/HairDefs.lean','K6/HairWeight.lean','GraphOpDefs.lean')
EE=mkE(L); NS='CWFlow.Hairclip.'; C=EE[NS+'EIS.eiC']
f=lambda n:EE.get(NS+n)
E1=f('EIS.zj')
R=Rep('eiw')
IR=grid(Fr(41,4),Fr(65,4),1/16); ALL=grid(Fr(41,4),60,1/16); Z1=grid(Fr(65,4),57,1/16); T34=grid(0,Fr(137,4),1/16)
g=lambda n:f(n)(Sx) 
zj=lambda j:(lambda x:D_(zeta,j)(x) if j else zeta(x))
sq=lambda x:(wW(x)/rho(x)).sqrt()
psiP=lambda j:D_(dpsi,j)
def ub(name,fn,cells,lit=None,ab=False):
    lit=Q(getattr(C,name)) if lit is None else lit
    if ab:
        a=sup1(fn,cells,lit); b=sup1(lambda x:-fn(x),cells,lit); lo=a[0].max(b[0]); hi=None if a[1] is None or b[1] is None else a[1].max(b[1])
    else: lo,hi=sup1(fn,cells,lit)
    R.row('NumEIW.'+name,lo,hi,lit)
def main():
    mu1=g('K6.mu1Hair'); mu2=g('EIS.mu2Hair')
    for nm,fn in (('MU1',mu1),('MU2',mu2)):
        lit=Q(getattr(C,nm)); a=sup1(lambda x:-fn(x),ALL,-lit); R.row('NumEIW.'+nm,None if a[1] is None else -a[1],-a[0],lit,sense='>=')
    ub('E1',g('EIS.e1Hair'),ALL,ab=True); ub('E0',g('EIS.e0Hair2'),ALL,ab=True)
    ub('PSI1',dpsi,ALL); ub('PSI2',lambda x:dpsi(x)*dpsi(x)-psiP(1)(x),ALL,ab=True)
    for nm,c in (('KAP_IR',IR),('KAP_Z1',Z1),('KAP',ALL)):
        lit=Q(getattr(C,nm)); a=[sup1(lambda x,s=s:s*D_(zeta)(x)+dpsi(x)*zeta(x),c,lit) for s in (1,-1)]
        R.row('NumEIW.'+nm,a[0][0].max(a[1][0]),None if None in (a[0][1],a[1][1]) else a[0][1].max(a[1][1]),lit)
    ub('RWR',sq,IR); v=1/wW(Q(Fr(65,4))); R.row('NumEIW.KWIR',v.lower(),v.upper(),C.KWIR)
    ub('AF',lambda x:g('K6.AzHair')(x)/rho(x),IR); ub('BF',lambda x:f('K6.BzHair')(x)/rho(x),IR)
    cc=f('EIS.commCoef')
    for i,j in ((0,3),(1,2),(2,1),(3,0)): ub('CF%d'%i,lambda x:cc(Sx,j,x)*sq(x),IR,ab=True)
    for nm,c,j in (('k4_1',4,1),('k4_2',6,2),('k4_3',4,3),('k4_4',1,4),('k3_1',3,1),('k3_2',3,2),('k3_3',1,3)): ub(nm,lambda x:c*zj(j)(x)*sq(x),IR,ab=True)
    ub('Z2i',zj(2),IR,ab=True)
    # square roots of sums of squares: compare squares
    def sqb(nm,fn,cells): 
        lit=Q(getattr(C,nm)); lo,hi=sup1(fn,cells,lit*lit); R.row('NumEIW.'+nm,lo.sqrt() if bool(lo>0) else lo,None if hi is None else hi.sqrt(),lit)
    S2=lambda a:pw(a,2)
    for nm,c in (('T0',1),('T2',5)):
        lit=Q(getattr(C,nm)); r=[sup1(lambda x,s=s:S2(dpsi(x)*q(x)/2+c*(1+k(x)*p(x))/2-1)+S2(dpsi(x)/2+s*c*k(x)/2),ALL,lit*lit) for s in (1,-1)]
        R.row('NumEIW.'+nm,r[0][0].max(r[1][0]).sqrt(),None if None in (r[0][1],r[1][1]) else r[0][1].max(r[1][1]).sqrt(),lit)
    ub('TC0',lambda x:(q(x)*q(x)+1).sqrt()*zeta(x)*zj(1)(x)*wW(x)/rho(x),IR,ab=True)
    ub('TC2',lambda x:(q(x)*q(x)+1).sqrt()*zj(1)(x)*sq(x),IR,ab=True)
    sqb('Q2B',lambda x:S2(m(x)*p(x)-S2(k(x))*q(x))+S2(-(m(x)*sinTh(x))-S2(k(x))*cosTh(x)),ALL)
    P=sum((tint(lambda x:1/wW(x),a,b) for a,b in grid(Fr(65,4),Fr(137,4),1/16)),arb(0))
    R.row('NumEIW.PHI34',P.lower(),P.upper(),C.PHI34); R.row('NumEIW.PHI34_c4',P.lower(),P.upper(),C.PHI34_c4)
    ub('KW',lambda x:1/wW(x),grid(Fr(65,4),Fr(137,4),1/16)); ub('PSI1W',dpsi,ALL); ub('C1W',lambda x:(S2(dpsi(x))-psiP(1)(x))/2,ALL)
    ub('c1',lambda x:(S2(dphi(x))-D_(dphi)(x))/2,T34); ub('PHX',dphi,T34)
    for nm,a,b in (('K12',0,12),('KREG01',0,1),('KREG12',1,2),('KREG24',2,4),('KREG48',4,8),('KREG812',8,12)): ub(nm,lambda x:1/rho(x),grid(a,b,1/16))
if __name__=='__main__': main()
