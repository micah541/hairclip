"""Own profile of S1 straight from the Lean text of S1Fine (no S1FINE/S1LINK profile code): PM, PP parsed from DataM*/DataP*, Rad,T0,DD,DT from S1Fine/Data.lean, ansatz from TailAnsatz.lean."""
import re
from fractions import Fraction as Fr
from flint import arb,acb,arb_poly,fmpq,ctx
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
ctx.prec=400
def txt(f): return re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',open(L+f,encoding='utf-8').read(),flags=re.S))
def Q(z): z=Fr(z); return arb(fmpq(z.numerator,z.denominator))
def pieces(c):
    out=[]
    for i in range(4):
        t=txt('S1Ex/Data%s%d.lean'%(c,i)); order=re.findall(r'\bp%s(\d+)\b'%c,t.split('def P%s%d'%(c,i))[1].split(']')[0])
        for n in order:
            b=re.search(r'def p%s%s : Piece :=(.*?)(?=\ndef |\nend )'%(c,n),t,re.S).group(1)
            ls=re.findall(r'\[([^\]]*)\]',b); assert len(ls)==4; out.append([[int(z) for z in l.split(',')] for l in ls])
    assert len(out)==115; return out
PM,PP=pieces('M'),pieces('P')
D=txt('S1Fine/Data.lean'); I=lambda n:int(re.search(r'def %s : Int := (-?\d+)'%n,D).group(1)); T0,DD,DT=I('T0'),I('DD'),I('DT')
RAD=[[Fr(int(z),2**150) for z in m.split(',')] for m in re.findall(r'⟨([^⟩]*)⟩',D.split('def Rad')[1].split('/--')[0])]; assert len(RAD)==115
MEAN=[]
for a,b in zip(PM,PP):
    w=[]
    for u,v in zip(a,b):
        n=max(len(u),len(v)); u=u+[0]*(n-len(u)); v=v+[0]*(n-len(v)); w.append([Fr(x+y,2**151) for x,y in zip(u,v)])
    MEAN.append(w)
POL=[[arb_poly([Q(z) for z in w]) for w in p] for p in MEAN]
Sx=Fr(3375,128); SIGm=Sx-(229+Fr(T0,2**80))/8; SIGr=Fr(DT,2**103); SIG=arb(Q(SIGm).mid(),Q(SIGr).upper()+arb(2)**-380)
S=txt('S1Ex/Sys.lean'); em,ep=[Fr(*map(int,re.search(r'def %s : ℝ := (\d+) / (\d+)'%n,S).groups())) for n in('em','ep')]
N=txt('S1Ex/TailAnsatz.lean'); AN=[[Fr(z.strip().strip('()').replace(' ','')) for z in re.search(r'def a%d : List ℚ := \[(.*?)\]'%j,N,re.S).group(1).split(',')] for j in range(3)]
zt,al,vr=Fr(809411,10**44),Fr(64753,10**44),Fr(92013,10**38)
EPS=Q((em+ep)/2)+arb(0,Q(Fr(DD,2**40)*(ep-em)).upper())
def prof(s):
    """[k,m,p,q] at sigma (arb); within one piece, or the tail"""
    if bool(s<=Q(Sx)):
        n=int(float((Q(Sx)-s).mid())*4); lo,hi=Sx-Fr(n+1,4),Sx-Fr(n,4); assert bool(s>=Q(lo)) and bool(s<=Q(hi)),(s,n)
        t=8*(Q(Sx)-s)-(2*n+1); return [POL[n][j](t)+arb(0,Q(RAD[n][j]).upper()) for j in range(4)]
    assert bool(s>=Q(Sx)); mu=(s/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); t=1/(3*mu**4); rh=(arb(15)/8/mu)**16; dv=((Q(al)+2*Q(zt))*rh).upper(); r=[]
    for a in AN:
        v=arb(0)
        for c in reversed(a): v=v*t+Q(c)
        r.append(EPS*v+arb(0,dv))
    g=arb(15)/8; return [g/mu*r[0]*e,g*r[1]*e,4*mu*g*r[2]*e,s+arb(0,(Q(vr)*e*e).upper())]
# theta(sigma)=int_{sigtip}^{sigma} k : antiderivatives per piece; error radius integrated separately
def anti(n):      # antiderivative in tau of MEAN k
    return arb_poly([0]+[Q(c/(j+1)) for j,c in enumerate(MEAN[n][0])])
AK=[anti(n) for n in range(115)]
def th_nodes():
    """theta at the right end (tau=-1, sigma=Sx-n/4) of each piece, dsigma=-dtau/8"""
    T=[None]*115; tt=Q(Fr(T0,2**80))+arb(0,Q(Fr(DT,2**100)).upper())
    v=(AK[114](tt)-AK[114](arb(-1)))/8; r=Q(RAD[114][0])*(tt+1)/8; T[114]=v+arb(0,r.upper())
    for n in range(113,-1,-1): T[n]=T[n+1]+(AK[n](arb(1))-AK[n](arb(-1)))/8+arb(0,(Q(RAD[n][0])/4).upper())
    return T
TH=th_nodes()
def theta(s):      # sigma<=Sx
    n=int(float((Q(Sx)-s).mid())*4); t=8*(Q(Sx)-s)-(2*n+1); return TH[n]-(AK[n](t)-AK[n](arb(-1)))/8+arb(0,(Q(RAD[n][0])/4).upper())
HH=Fr(156407,10**22)
THINF=TH[0]+arb(0,Q(HH).upper())
if __name__=='__main__':
    print('sigtip',SIG.str(30),'maxrad',[float(max(r[j] for r in RAD)) for j in range(4)],'eps rel',float(EPS.rad()/EPS.mid()))
    t=Q(Fr(T0,2**80))+arb(0,Q(Fr(DT,2**100)).upper()); v=[POL[114][j](t)+arb(0,Q(RAD[114][j]).upper()) for j in range(4)]; print('tip k,m,p,q',[z.str(22) for z in v])
    print('join of tube and tail at Sx',all(a.overlaps(b) for a,b in zip(prof(Q(Sx)-arb(2)**-200),prof(Q(Sx)+arb(2)**-200))),[float(z.rad()) for z in prof(Q(Sx)+arb(2)**-200)])
    print('theta_inf',THINF.str(25))
    lo,hi=Fr(22490776505754,10**13),Fr(22490776515195,10**13); s=-SIG; print('TipEncl',bool(s>=Q(lo)),bool(s<=Q(hi)),'room lo',float((s-Q(lo))/Q(lo)),'room hi',float((Q(hi)-s)/Q(hi)))
