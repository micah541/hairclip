#!/usr/bin/env python3
"""UNITM_M3b second exact gate, version b (UNITM_CLEAN, RM6 F-4: adds the Lean nodes g_c0, g_c1 of E0Num.lean).
Original: gate2.py (unchanged). (exact Fractions on the Lean literals): E0_mod via the lead-exact beta row,
NumModFF route (RM5 F-1), CS alpha^2 remainders (F-2: rn' = nf3*(RA2+RB2)), N_route with exn in c0 (F-3),
final step to PI3 directly (no NEEDE).  Every node: lhs <= rhs, room recorded.  Usage: gate2b.py out.json"""
import sys, json
from fractions import Fraction as F
from lits import load
M,E,I,H = load()
def need(d,ks):
    for k in ks: assert k in d, k
need(M,['fac','tauA0','tauA1','tauQ','tauP','d0','d1','d2','n1_2','n2_2','n3_2','n0_2','n4_2','gam2','dlead2','Hm20','Hm21','Hm22','nfc0','nfc1','nf3','kIshi','kIslo','en','exn','Ylead','Qfull','mI2','h2chi','sAB0','sAB1','e3_0','e3_1','c13lo','c13hi','c23lo','c23hi','cPhi2','cF2'])
need(E,['N3P','LOOPC','HOB','H12AB','H12B','NH2R','C_DR_CORE','DAB','GABN','f572','PI3','MODA','OFFD','EPS1','N3E2','XU3','RA2','RB2','b752','CA0','CB0'])
need(I,['BETAF','PHIAB','BETA0','BETA0_dlead','CAB0_dlead','MAB','QB'])
aE=F(1,4000); res={}
def chk(name,lhs,rhs,note=''):
    res[name]={'lhs':float(lhs),'rhs':float(rhs),'room_abs':float(rhs-lhs),'room_rel':float((rhs-lhs)/rhs) if rhs!=0 else None,'ok':bool(lhs<=rhs),'note':note}
n=E['N3P']; kI=M['kIshi']
# ---- beta row: E-loop w-parts at certificate size + cross term CA0*A*||f_j||
nf = M['Hm20']*M['nfc0']+M['Hm21']*M['nfc1']+M['Hm22']*M['nf3']
KvA=E['CA0']*nf; KvB=E['CB0']*nf
nv=KvA*M['d0']+KvB*M['d1']
tp=M['tauA0']+M['tauA1']*F(5,10000)
gamp=(M['n1_2']*F(1,1000)+M['n3_2']*F(2,100)+nv*F(1,1000))*M['fac']
chk('R:gam_prime_le_gam2',gamp,M['gam2'],'gam_prime=(n1*1e-3+n3*0.02+nv*1e-3)fac')
chk('R:A2_cross_into_QB',nv*tp*M['fac'],M['n2_2']*F(5,10000)*tp*M['fac']+(M['gam2']-gamp)*M['tauQ'],'nv*tau*fac*A^2 <= n2-term*A^2 + (gam2-gam_prime)*tauQ*Q (A^2<=Q)')
chk('R:dlead',M['n3_2']*F(2,100)*tp*M['fac'],M['dlead2'],'= ModArith dlead2_ub with n4 dropped')
chk('R:n2_nonneg',0,M['n2_2']); chk('R:n0_n4_nonneg',0,min(M['n0_2'],M['n4_2']))
# ---- E0 composite slots
rnp=M['nf3']*(E['RA2']+E['RB2'])
chk('E0:LOOPC',n*kI*(M['en']+aE*rnp),E['LOOPC'],"rn' = nf3*(RA2+RB2) (no sqrt)")
chk('E0:HOB',2*E['NH2R']+n*kI*2*M['h2chi'],E['HOB'])
chk('E0:H12AB',n*(M['Hm20']*M['sAB0']+M['Hm21']*M['sAB1']),E['H12AB'])
chk('E0:H12B',n*(M['Hm20']*M['e3_0']+M['Hm21']*M['e3_1']),E['H12B'])
fneed=1+n*I['BETAF']+aE*E['GABN']*I['PHIAB']+aE*E['HOB']*I['BETAF']+aE*E['LOOPC']*I['PHIAB']+aE*(E['H12AB']*I['PHIAB']+E['H12B']*I['BETAF'])+aE*aE*(E['RA2']+E['RB2'])*I['PHIAB']
chk('E0:FNEED_vs_f572',fneed,E['f572'])
chk('E0:N3P_le_b752',n,E['b752'])
c0=M['Qfull']+n*M['mI2']+E['HOB']*(I['BETA0']+I['BETA0_dlead'])+(E['DAB']+I['CAB0_dlead'])*(E['GABN']+E['LOOPC'])+M['exn']*M['Ylead']*n
c1=I['MAB']*(E['GABN']+E['LOOPC'])+kI*M['Ylead']*rnp*n
NE=c0+c1*aE+E['C_DR_CORE']
pi3t=n*(E['OFFD']+I['BETA0_dlead'])+kI*(E['EPS1']*E['N3E2']+E['XU3'])/2
chk('E0:Nroute_ge_MODA',E['MODA'],NE,'N_route(aE)+C_DR >= MODA (monotone step)')
chk('E0:PI3_direct',pi3t+(NE-E['MODA'])*aE,E['PI3'],'Pi3T\' + (N_route(aE)+C_DR-MODA)aE <= PI3')
chk('E0:g_c0',E['MODA'],c0+E['C_DR_CORE'],'Lean g_c0 (E0Num.lean:48): 0 <= c0R + C_DR_CORE - MODA')
chk('E0:g_c1',0,c1,'Lean g_c1 (E0Num.lean:49): 0 <= c1R (step_E0)')
chk('E0:c13box',M['c13lo'],M['c13hi']); chk('E0:c23box',M['c23lo'],M['c23hi'])
chk('E0:kIslo_pos',0,M['kIslo'])
res['values']={'KvA':float(KvA),'KvB':float(KvB),'nv':float(nv),'gam_prime':float(gamp),'rn_prime':float(rnp),'c0':float(c0),'c1':float(c1),'N_route_aE_plus_CDR':float(NE),'c0_plus_CDR':float(c0+E['C_DR_CORE']),'Pi3T_prime':float(pi3t),'FNEED_prime':float(fneed)}
ok=all(v['ok'] for k,v in res.items() if k!='values')
json.dump({'args':{'argv':sys.argv,'inputs':H},'all_ok':ok,'nodes':res},open((sys.argv+['/home/claude/s1spec/step3nl_v4c_c4repad/out/gates/gate2b.json'])[1],'w'),indent=1)
for k,v in res.items(): print(k,v)
print('ALL OK' if ok else 'FAIL')
