#!/usr/bin/env python3
"""RM5 variant of UNITM_M3/tools/gate_e0.py (exact Fractions on the Lean literals).
Question: the alpha^2 remainders rA1, rA2 (bloop.json alpha2_remainders) have no meaning field in Lean
(only ModC literals used in ModArith). The Lean-derivable substitute is Cauchy-Schwarz:
|<r_A, f3>| <= RA2 * nf3 * alpha^2, |<r_B, f3>| <= RB2 * nf3 * alpha^2 (NumE0N.ra2/rb2, NumMod.nf3).
Do the E0 composites still pass on the N3P route? Also: N(alpha) with the exn term as a constant (c0)."""
import re, json, sys, hashlib, math
from fractions import Fraction as F
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
def lits(path, names):
    s=open(path).read(); out={}
    for n in names:
        m=re.findall(r'\n\s*'+re.escape(n)+r'\s*:=\s*([-0-9.eE+]+)', s)
        assert len(m)>=1, n
        out[n]=F(m[-1])
    return out, hashlib.sha256(open(path,'rb').read()).hexdigest()
M,hM=lits(L+'ModM/Const.lean',['N3Pi','kIshi','en','rn','Hm20','Hm21','sAB0','sAB1','e3_0','e3_1','Qfull','mI2','h2chi','rA1','rA2','lead0','lead1','exn','Ylead','nf3','Nc0','Nc1','Nc2'])
E,hE=lits(L+'E02S/Const.lean',['N3P','H33','LOOPC','HOB','H12AB','H12B','NH2R','C_DR_CORE','DAB','GABN','FNEED','f572','NEEDE','PI3','MODA','OFFD','EPS1','N3E2','XU3','RA2','RB2','PI3T','b752'])
I,hI=lits(L+'EIS/Const.lean',['BETAF','PHIAB','BETA0','BETA0_dlead','CAB0_dlead','MAB'])
aE=F(1,4000); res={}
def chk(name,lhs,rhs): res[name]={'lhs':float(lhs),'rhs':float(rhs),'room_rel':float((rhs-lhs)/rhs),'ok':bool(lhs<=rhs)}
def up_sqrt(x):
    r=F(math.sqrt(float(x)))*(1+F(1,10**12)); assert r*r>=x; return r
for tag,rA1,rA2 in (('cert',M['rA1'],M['rA2']),('CS',E['RA2']*M['nf3'],E['RB2']*M['nf3'])):
    rn=up_sqrt(rA1*rA1+rA2*rA2); n=E['N3P']
    res[tag+':values']={'rA1':float(rA1),'rA2':float(rA2),'rn':float(rn)}
    chk(tag+':LOOPC', n*M['kIshi']*(M['en']+aE*rn), E['LOOPC'])
    c0=M['Qfull']+n*M['mI2']+2*E['NH2R']*(I['BETA0']+I['BETA0_dlead'])+n*M['kIshi']*2*M['h2chi']*(I['BETA0']+I['BETA0_dlead'])+E['C_DR_CORE']+(E['DAB']+I['CAB0_dlead'])*(E['GABN']+E['LOOPC'])
    ex=M['exn']*M['Ylead']*n            # constant coefficient of |alpha| A^2 (belongs in c0)
    c1=M['kIshi']*(rA1*M['lead0']+rA2*M['lead1'])*n+I['MAB']*E['GABN']+M['kIshi']*M['en']*I['MAB']*n
    c2=M['kIshi']*rn*I['MAB']*n
    Ne=c0+ex+c1*aE+c2*aE*aE
    chk(tag+':NEEDE', Ne, E['NEEDE'])
    pi3t=n*(E['OFFD']+I['BETA0_dlead'])+M['kIshi']*(E['EPS1']*E['N3E2']+E['XU3'])/2
    chk(tag+':PI3_direct', pi3t+(Ne-E['MODA'])*aE, E['PI3'])
    res[tag+':MODA_le_N']={'ok':bool(E['MODA']<=Ne)}
    res[tag+':ex_const']={'ex':float(ex)}
chk('N3P_le_b752',E['N3P'],E['b752'])
json.dump({'args':{'argv':sys.argv,'inputs':{'ModM/Const.lean':hM,'E02S/Const.lean':hE,'EIS/Const.lean':hI}},'nodes':res},open(sys.argv[1],'w'),indent=1)
for k,v in res.items(): print(k,v)
