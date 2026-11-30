#!/usr/bin/env python3
"""UNITM_M3 replay gate G-E0 (exact rationals): the E0-lemma composites on the Lean route.
Reads the Lean literals from ModM/Const.lean (modC), E02S/Const.lean (e02C), EIS constants (eiC).
Question G-E0-1: may the Lean E0 proof use NumSpectral.proj123 (N3P) in place of N3Pi in the
composites LOOPC, HOB, H12AB, H12B, N(alpha), FNEED, PI3T?"""
import re, json, sys, hashlib
from fractions import Fraction as F
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
def lits(path, names):
    s=open(path).read(); out={}
    for n in names:
        m=re.findall(r'\n\s*'+re.escape(n)+r'\s*:=\s*([-0-9.eE+]+)', s)
        if m: out[n]=F(m[-1])
    return out, hashlib.sha256(open(path,'rb').read()).hexdigest()
M,hM=lits(L+'ModM/Const.lean',['N3Pi','kIshi','en','rn','Hm20','Hm21','sAB0','sAB1','e3_0','e3_1','Qfull','mI2','h2chi','rA1','rA2','lead0','lead1','exn','Ylead','Nc0','Nc1','Nc2'])
E,hE=lits(L+'E02S/Const.lean',['N3P','H33','LOOPC','HOB','H12AB','H12B','NH2R','C_DR_CORE','DAB','GABN','FNEED','f572','NEEDE','PI3','MODA','OFFD','EPS1','N3E2','XU3','RA2','RB2','PI3T'])
import glob
ce=[p for p in glob.glob(L+'EIS/*.lean') if 'BETA0_dlead :=' in open(p).read()]
I,hI=lits(ce[0],['BETAF','PHIAB','BETA0','BETA0_dlead','CAB0_dlead','MAB'])
aE=F(1,4000)
res={}
def chk(name,lhs,rhs):
    res[name]={'lhs':float(lhs),'rhs':float(rhs),'room_rel':float((rhs-lhs)/rhs),'ok':lhs<=rhs}
for tag,n in (('N3Pi',M['N3Pi']),('N3P',E['N3P'])):
    chk(tag+':LOOPC', n*M['kIshi']*(M['en']+aE*M['rn']), E['LOOPC'])
    chk(tag+':HOB', 2*E['NH2R']+n*M['kIshi']*2*M['h2chi'], E['HOB'])
    chk(tag+':H12AB', n*(M['Hm20']*M['sAB0']+M['Hm21']*M['sAB1']), E['H12AB'])
    chk(tag+':H12B', n*(M['Hm20']*M['e3_0']+M['Hm21']*M['e3_1']), E['H12B'])
    c0=M['Qfull']+n*M['mI2']+2*E['NH2R']*(I['BETA0']+I['BETA0_dlead'])+n*M['kIshi']*2*M['h2chi']*(I['BETA0']+I['BETA0_dlead'])+E['C_DR_CORE']+(E['DAB']+I['CAB0_dlead'])*(E['GABN']+E['LOOPC'])
    c1=M['kIshi']*(M['rA1']*M['lead0']+M['rA2']*M['lead1'])*n+I['MAB']*E['GABN']+M['kIshi']*M['en']*I['MAB']*n+M['exn']*M['Ylead']*n/aE
    c2=M['kIshi']*M['rn']*I['MAB']*n
    Ne=c0+c1*aE+c2*aE*aE
    chk(tag+':NEEDE', Ne, E['NEEDE'])
    fneed=1+n*I['BETAF']+I['PHIAB']*E['GABN']*aE+2*aE*E['NH2R']*I['BETAF']+aE*E['LOOPC']*I['PHIAB']+aE*n*M['kIshi']*2*M['h2chi']*I['BETAF']+aE*(E['H12AB']*I['PHIAB']+E['H12B']*I['BETAF'])+aE*aE*(E['RA2']+E['RB2'])*I['PHIAB']
    chk(tag+':FNEED_vs_f572', fneed, E['f572'])
    pi3t=n*(E['OFFD']+I['BETA0_dlead'])+M['kIshi']*(E['EPS1']*E['N3E2']+E['XU3'])/2
    chk(tag+':PI3_direct', pi3t+(Ne-E['MODA'])*aE, E['PI3'])
out={'args':{'argv':sys.argv,'inputs':{'ModM/Const.lean':hM,'E02S/Const.lean':hE,ce[0].replace(L,''):hI}},'nodes':res}
json.dump(out,open(sys.argv[1],'w'),indent=1)
for k,v in res.items(): print(f"{k:22s} ok={v['ok']} room_rel={v['room_rel']:.3e}")
