"""D1_L1 fork C: exact values of the Lean unit-C constants (PW1L4Defs.lean) vs the chain allocation (tools/pw1_base.py,
d9 lower bound of ln 2 for the 1/ln 2 foot parts). Writes out/c_check.json."""
import sys, os, json
from fractions import Fraction as F
sys.argv = [sys.argv[0], 'd9']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pw1_base.py')).read()
exec(src[:src.index("YqL = F('8.7336484641982e1')")])
L2 = F('0.6931471803')
WC, WS, WO = F1[('core','a',1)] + 3*F1[('core','b',0)], F1[('seg','a',1)] + 3*F1[('seg','b',0)], F1[('O','a',1)] + 3*F1[('O','b',0)]
ac_, aO_ = amin(F(11,100)), amin(F(1,2))
etap_ = F(15,8)/L2; cf_ = 2*F(13,25)*etap_
d1_ = ac_/10/F(13,25)**2; mu1_ = 5*F(13,25)/WC; d2_ = aO_/10/F(583,500)**2; mu2_ = 5*F(583,500)/WO
muo_ = F(15097880810776733, 10**15); Z1 = F(583,500)
K1_ = 9/(4*d1_) + mu1_/2 + cf_/(2*WC); K2_ = 9/(4*d2_) + mu2_/2 + Z1*muo_/2
L4YC = WC**2*K1_ + 25*F(13,25)**2/(2*mu1_); L4YS = WS**2*K1_ + 25*F(61,100)**2/(2*mu1_); L4YO = WO**2*K2_ + 25*Z1**2/(2*mu2_)
chain = dict(C=YCc[2]-dC['YC'][2], S=YCs[2]-dS['YC'][2], O=YCo[2]-dO['YC'][2] + Z1/2*F(repr(float((dO['YC'][2]+1)/(Z1*dO['L4'][2]**2))))*dO['L4'][2]**2)
lean = dict(C=L4YC, S=L4YS, O=L4YO)
out = {k: dict(lean=float(lean[k]), chain=float(chain[k]), rel_diff=float(lean[k]/chain[k]-1)) for k in lean}
out['totals'] = dict(core=float(dC['YC'][2]+L4YC), core_vs_Ya=float(F('87.336484641982')/(dC['YC'][2]+L4YC)-1),
                     seg=float(dS['YC'][2]+L4YS), seg_vs_Y1=float(F('107.89867354518')/(dS['YC'][2]+L4YS)-1),
                     O=float(dO['YC'][2]+L4YO), O_vs_Y2=float(F('928.450026813')/(dO['YC'][2]+L4YO)-1))
c2 = dS['YC'][2]
mixA = WS**2*(9/(4*d1_)+mu1_/2) + 25*F(61,100)**2/(2*mu1_); mixB = WS**2*K2_ + 25*F(61,100)**2/(2*mu2_)
out['mix'] = dict(ha_room=float(F('1.0450335166041e2')/(c2+mixA)-1), hb_room=float(F('7.6454044284114e2')/(c2+mixB)-1))
out['footw'] = dict(cfWC_over2=float(cf_*WC/2), room=float(F('1.9406565552703')/(cf_*WC/2)-1))
out['ofoot1'] = float(Z1/2*F('3.3420330496712e-11')/muo_)
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L1/out/c_check.json','w'), indent=1)
print(json.dumps(out, indent=1))
