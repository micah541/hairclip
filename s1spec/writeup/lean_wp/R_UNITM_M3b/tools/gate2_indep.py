#!/usr/bin/env python3
"""RM6 independent exact recheck of the closed facts of ModM/E0Num.lean (g_*), transcribed from the Lean file
(not from gate2.py), on the Lean literals.  Own literal reader; asserts each literal name is defined once per file.
Also: comparison values for the text E0 lemma (iii), (iv).  Usage: gate2_indep.py out.json"""
import re,sys,json,hashlib
from fractions import Fraction as F
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
def lits(rel):
    s=open(L+rel,encoding='utf-8').read(); d={}; dup=[]
    for m in re.finditer(r'^[ \t]*([A-Za-z_][A-Za-z0-9_]*)[ \t]*:=[ \t]*\(?(-?\d[\d.]*(?:[eE][-+]?\d+)?)\)?[ \t]*(?:--.*)?$',s,re.M):
        n,v=m.group(1),F(m.group(2))
        if n in d and d[n]!=v: dup.append(n)
        d[n]=v
    return d,dup,hashlib.sha256(open(L+rel,'rb').read()).hexdigest()
M,dM,hM=lits('ModM/Const.lean'); E,dE,hE=lits('E02S/Const.lean'); I,dI,hI=lits('EIS/Const.lean')
used_M='fac tauA0 tauA1 tauQ d0 d1 n1_2 n2_2 n3_2 gam2 Hm20 Hm21 Hm22 nfc0 nfc1 nf3 kIshi en exn Ylead Qfull mI2 h2chi sAB0 sAB1 e3_0 e3_1'.split()
used_E='N3P LOOPC HOB H12AB H12B NH2R C_DR_CORE DAB GABN f572 PI3 MODA OFFD EPS1 N3E2 XU3 RA2 RB2 b752 CA0 CB0'.split()
used_I='BETAF PHIAB BETA0 BETA0_dlead CAB0_dlead MAB'.split()
for k in used_M: assert k in M and k not in dM,('M',k)
for k in used_E: assert k in E and k not in dE,('E',k)
for k in used_I: assert k in I and k not in dI,('I',k)
m=lambda k:M[k]; e=lambda k:E[k]; i=lambda k:I[k]
aE=F(25,100000)
nf=m('Hm20')*m('nfc0')+m('Hm21')*m('nfc1')+m('Hm22')*m('nf3')
KvA0=e('CA0')*nf; KvB0=e('CB0')*nf
rnP=m('nf3')*(e('RA2')+e('RB2'))
c0R=m('Qfull')+e('N3P')*m('mI2')+e('HOB')*(i('BETA0')+i('BETA0_dlead'))+(e('DAB')+i('CAB0_dlead'))*(e('GABN')+e('LOOPC'))+m('exn')*m('Ylead')*e('N3P')
c1R=i('MAB')*(e('GABN')+e('LOOPC'))+m('kIshi')*m('Ylead')*rnP*e('N3P')
Pi3TR=e('N3P')*(e('OFFD')+i('BETA0_dlead'))+m('kIshi')*(e('EPS1')*e('N3E2')+e('XU3'))/2
nv=KvA0*m('d0')+KvB0*m('d1'); tp=m('tauA0')+m('tauA1')*F(5,10000)
gp=(m('n1_2')*F(1,1000)+m('n3_2')*F(2,100)+nv*F(1,1000))*m('fac')
facts={
 'g_R1':(gp,m('gam2')),
 'g_R2':(nv*tp*m('fac'), m('n2_2')*F(5,10000)*tp*m('fac')+(m('gam2')-gp)*m('tauQ')),
 'g_KvA':(F(0),KvA0),'g_KvB':(F(0),KvB0),
 'g_LOOPC':(e('N3P')*m('kIshi')*(m('en')+aE*rnP),e('LOOPC')),
 'g_HOB':(2*e('NH2R')+e('N3P')*m('kIshi')*(2*m('h2chi')),e('HOB')),
 'g_H12AB':(e('N3P')*(m('Hm20')*m('sAB0')+m('Hm21')*m('sAB1')),e('H12AB')),
 'g_H12B':(e('N3P')*(m('Hm20')*m('e3_0')+m('Hm21')*m('e3_1')),e('H12B')),
 'g_FNEED':(1+e('N3P')*i('BETAF')+aE*(e('GABN')+e('LOOPC'))*i('PHIAB')+aE*e('HOB')*i('BETAF')+aE*(e('H12AB')*i('PHIAB')+e('H12B')*i('BETAF'))+aE**2*(e('RA2')+e('RB2'))*i('PHIAB'),e('f572')),
 'g_c0':(e('MODA'),c0R+e('C_DR_CORE')),
 'g_c1':(F(0),c1R),
 'g_PI3':(Pi3TR+(c0R+e('C_DR_CORE')-e('MODA')+c1R*aE)*aE,e('PI3')),
 'g_b752':(e('N3P'),e('b752')),
}
out={}; ok=True
for k,(l,r) in facts.items():
    out[k]={'lhs':float(l),'rhs':float(r),'room_abs':float(r-l),'room_rel':(float((r-l)/r) if r else None),'ok':l<=r,'exact_room':str(r-l) if k in('g_HOB','g_LOOPC','g_PI3') else None}
    ok&=(l<=r); print(k,out[k]['ok'],'%.9g <= %.9g'%(l,r),'rel %.4g'%(out[k]['room_rel'] or 0))
# pieces of N_route(aE) for the comparison with the text (iv)
pieces={'Qfull':m('Qfull'),'N3P*mI2':e('N3P')*m('mI2'),'HOB*(BETA0+BETA0_dlead)':e('HOB')*(i('BETA0')+i('BETA0_dlead')),
 '(DAB+CAB0_dlead)(GABN+LOOPC)':(e('DAB')+i('CAB0_dlead'))*(e('GABN')+e('LOOPC')),'exn*Ylead*N3P':m('exn')*m('Ylead')*e('N3P'),
 'MAB(GABN+LOOPC)aE':i('MAB')*(e('GABN')+e('LOOPC'))*aE,'kIshi*Ylead*rnP*N3P*aE':m('kIshi')*m('Ylead')*rnP*e('N3P')*aE,'C_DR_CORE':e('C_DR_CORE')}
tot=sum(pieces.values())
vals={k:float(v) for k,v in pieces.items()}; vals.update({'N_route(aE)+C_DR':float(tot),'text N(aE)':38.7232,'Pi3TR':float(Pi3TR),'text Pi3_true':0.0103854,
 'rnP':float(rnP),'KvA0':float(KvA0),'KvB0':float(KvB0),'nv':float(nv),'kIshi':float(m('kIshi')),'N3E2':float(e('N3E2')),'N3P':float(e('N3P')),
 'HOB lhs split: 2*NH2R':float(2*e('NH2R')),'HOB lhs split: N3P*kIshi*2*h2chi':float(e('N3P')*m('kIshi')*2*m('h2chi')),
 'PI3 total at aE vs text 0.01382':float(Pi3TR+(tot-e('MODA'))*aE)})
for k,v in vals.items(): print('  %-34s %.10g'%(k,v))
json.dump({'args':{'argv':sys.argv,'inputs':{'ModM/Const.lean':hM,'E02S/Const.lean':hE,'EIS/Const.lean':hI}},'all_ok':ok,'facts':out,'values':vals},open(sys.argv[1],'w'),indent=1)
print('ALL OK' if ok else 'FAIL')
