"""Identities: kernels of S1LINK/scripts/numu.py = literal Lean text (QHDefs, QLinkOuter, LaunchDefs, NumUHairBasis, CoefA).  arg run|neg"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sym import *
# `max 0 x` (kKap2Xi only): the program bounds x by a literal >= 0, hence the prim max(a,b)=b
neg=len(sys.argv)>1 and sys.argv[1]=='neg'
L=leanx.Lean().load('LemmaO/Defs.lean','HandOff.lean','SA/Consts.lean','Defs2Far.lean','LemmaU/NumUHairBasis.lean','LemmaU/NumUHairComps.lean','LemmaU/NumUHair.lean','LemmaU/Profile.lean','LemmaU/Weight.lean','LemmaU/LaunchDefs.lean','LemmaU/QHDefs.lean','LemmaU/QHLink.lean','LemmaU/NumUOuter.lean','LemmaU/QLinkOuter.lean')
NS='CWFlow.Hairclip.Step3.LemmaU.NumUHair.'
def ring(): return Ring(['s','w','v','g','U','yc','y','sr','es','ew','ev','esr','EE'],expv={'s':'es','w':'ew','v':'ev','sr':'esr'},unit=(Fr(6,5),'EE'))
def setup(sN):
    R=ring(); E=ev(L,R,{'max':lambda a,b:b}); g=lambda n:E.get(NS+n); EE=R['EE']; J=lambda v,g=():v
    ns=dict(Fr=Fr,J=Po,sq=lambda x:x*x,pw=lambda x,n:x**n,arb=lambda x:R.c(x),EE=EE,BB=EE*Fr(16,81),L2=R.c(2).log(),LL=R.c(Fr(3,2)).log(),GU=361147 if not neg else 361148,KB=R.c(Fr(1,1000)),abs=abs)
    take('numu.py',['S','S1','S2','S3','RP','cut','rems','ker','inner','outer','etaj','chij','cxi','wtpq','c2f'],ns); return R,E,g,ns
lit=lambda o:[(a,b) for a,b in o]
Ltxt=lambda f:leanx.strip_comments(open(leanx.ROOT+f,encoding='utf-8').read())
def comps(g,n): return [(a,b) for a,b in g(n)]
import re
# inner kernels
R,E,g,ns=setup('in'); s,w,G=R['s'],R['w'],R['g']; l28=R.c(28).log(); l56=R.c(56).log(); t=(s-l28)/ns['L2']; u=R['ew']**4
P=ns['inner'](t,u,G); r=ns['RP'](*P); H,e=ns['cut'](ns['etaj'](t),ns['L2']); mm=ns['rems'](e,r)
for m in (1,2,3): chk('inner remIn %d'%m,g('remIn')(m,w,G,s)-mm[m])
print(len(R.inv),'inverses',R.inv[:6]); 
chk('inner rhoIn',g('rhoIn')(w,G,s)-(e[2]+(r[0]-4)*e[1]*2)/2)
chk('inner cetaIn',g('cetaIn')(w,G,s)-((r[0]-4)*H[0]*H[1]+H[1]*H[1]+H[0]*H[2])); chk('inner LIn',g('LIn')(w,G,s)-(r[0]-4))
for c,Y in sorted(set(re.findall(r'kK (comps_\w+) (\w+)',Ltxt('LemmaU/PUQLinkL.lean')))):
    y=None if Y=='0' else g(Y); chk('kerK '+c+' '+Y,g('kerK')(g(c),0 if y is None else y,w,G,s)-ns['ker'](comps(g,c),y,H,e,r))
# outer kernels
R,E,g,ns=setup('out'); s,w,v,G=R['s'],R['w'],R['v'],R['g']; l253=R.c(253).log(); t=(s-l253-v)/ns['LL']; u=R['ew']**4
O=ns['outer'](t,u,G,R['ev']); r=ns['RP'](*O[:4]); H,e=ns['cut'](ns['chij'](t),ns['LL']); mm=ns['rems'](e,r)
for m in (1,2,3): chk('outer remOut %d'%m,g('remOut')(m,w,G,v,s)-mm[m])
chk('outer decO',g('decO')(v,s)-O[4]); chk('outer cxi',abs(g('cxiOut')(w,G,v,s))*g('decO')(v,s)-ns['cxi'](O,H,r))
for c,Y in sorted(set(re.findall(r'kKO (comps_\w+) (\w+)',Ltxt('LemmaU/QLinkOuter.lean')))):
    y=None if Y=='0' else g(Y); chk('kerKO '+c+' '+Y,g('kerKO')(g(c),0 if y is None else y,w,G,v,s)-ns['ker'](comps(g,c),y,H,e,r)*O[4])
# full line: kGamThetaPhi, kKap2Xi, kKapXi, kGam1Theta
R,E,g,ns=setup('full'); s,sr=R['s'],R['sr']; z=(R['es']/R['esr'])**4; q=ns['wtpq'](z,R['es']); r=ns['RP'](*q)
for m in (1,2,3): chk('kGamThetaPhi %d'%m,g('kGamThetaPhi')(m,(s,sr))-abs(r[m-1]))
chk('kKap2Xi',g('kKap2Xi')((s,sr))-(r[1]-r[0]*8+16)); chk('kKapXi',g('kKapXi')((s,sr))-abs(r[0]-4)); chk('kGam1Theta',g('kGam1Theta')((s,sr))-abs(r[0]+q[3]))
# c2
R,E,g,ns=setup('c2'); chk('c2Fun',g('c2Fun')(R['yc'],R['y'])-ns['c2f'](R['yc'],R['y']))
WU=E.get('CWFlow.Hairclip.Step3.WU'); z=(R['y']/R['yc'])**4; chk('WU(log(y/Y))',WU((R['y']/R['yc']).log())-1/(R['EE']/z+1+ns['BB']*z))
# sweep functions (rdx_numu.py uses y itself as the variable t = ln(y/28)/ln 2, z=(y/Y)^4)
y=R['y']; l=R.c(2).log(); t=(y/28).log()/l; Gs=R['g']; d=1+Fr(ns['GU'])/y**4; p=(R.c(Fr(1,1000))/y).exp(); S,S1=ns['S'],ns['S1']
chk('fInn',g('fInn')(y)-abs(2*S(t)*S1(t))/l*d*p*y/28); T_=R['v']; chk('S factored',S(T_)-T_*T_*T_*(T_*(T_*6-15)+10)); chk('S1 factored',S1(T_)-(T_*(1-T_))**2*30); chk('fE',g('fE')(y)-(28/y)**3*d*p); chk('fX',g('fX')(y)-d*p*y/28)
ab=E.get('CWFlow.Hairclip.Step3.SA.abar'); chk('fRs',g('fRs')(Gs,y)-(d*Gs-(1-4*ab)*ns['GU'])*S(t)**2*p*y/28/y**4)
# kCprime (co = exact coefficients of numu.link)
R,E,g,ns=setup('cp'); U=R['U']; P_=Fr(5123,5000)
for n in (0,1):
    co={2:P_*P_-P_-3*P_*P_,3:3*P_*P_}
    for c in [3,2]+[4]*n:
        q={}
        for j_,vv in co.items(): q[j_]=q.get(j_,0)+(P_-c-2*P_*j_)*vv; q[j_+1]=q.get(j_+1,0)+2*P_*j_*vv
        co=q
    f=g('DopSub')(2,g('DopSub')(3,g('PhiF')))
    for _ in range(n): f=(lambda h:g('DopSub')(4,h))(f)
    chk('Cprime polynomial n=%d'%n,f(U)-U*sum(((1+U*U).inv()**j_*vv for j_,vv in co.items()),R.c(0)))
done('id_kernel'+('_neg' if neg else ''))
