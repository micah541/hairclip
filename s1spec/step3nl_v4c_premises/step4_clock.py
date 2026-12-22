"""[cert] The step-4 clauses  P1.lam <= 6.75e-5, 0 < P1.lam  and  0 < P1.t  of Step4HandOff (Main/Statement.lean), from pinned step-4 data.
lambda_1 = lambda~(t) * (lambda/lambda~) * lambda_f :  ln lambda~ over the whole base slab 180 and |ln(lambda/lambda~)| <= on_slab from t1clock.json (hand-off
time anywhere in the slab); lambda_f = scale of the modulated (constraint) frame relative to the base scale: union of the 32 slab-180 IFT balls widened by
the true-curve shift (t9_cone_kch.json frame.lam) and, independently, P_hull.lam of h1slab/summary.json; the hull of both is used.
What this does not certify: that the certified numerical solution is the Lean flow and that this frame is the Lean P1 (hand argument C-1)."""
import sys; sys.path.insert(0, "/home/claude/s1spec/step3nl_v4c_premises")
from common import *
P2 = f'{S1S}/step4/p2/out'; F = [f'{P2}/t1clock.json', f'{P2}/t9_cone_kch.json', f'{P2}/h1slab/summary.json']
C, K, H = [json.load(open(p)) for p in F]; PN = pins()
for p in F: assert any(s == sha(p) for _, s in PN[p]), ('not pinned', p)
assert C['slab'] == 180 and C['args']['slab'] in (180, '180')
lean_has('Main/Statement.lean', '0 < P₁.t ∧ ENNReal.ofReal P₁.t < Tstar ∧ P₁.lam ≤ 6.75e-5')
r = arb(C['lnlam_ratio']['on_slab']); assert r > arb(C['lnlam_ratio']['at_tau_a'])
f = [min(K['frame']['lam'][0], H['P_hull']['lam'][0]), max(K['frame']['lam'][1], H['P_hull']['lam'][1])]; assert 0.99 < f[0] < f[1] < 1.01
l0, l1 = map(arb, C['lnlam']); assert l0 < l1
R = Rec(); up1 = (l1 + r).exp() * arb(f[1]); lo1 = (l0 - r).exp() * arb(f[0])
R.up('Step4.lam_le', up1, Fr('6.75e-5'), 'every t in base slab 180'); R.down('Step4.lam_pos', lo1, Fr(0), 'same')
R.down('Step4.t1_pos', arb(C['t1'][0]), Fr(0), 'time since Gamma_0')
R.up('Step4.lam_le_without_frame_factor', (l1 + r).exp() * arb(max(f[1], 1.0)), Fr('6.75e-5'), 'same, with lambda_f replaced by max(lambda_f, 1)')
finish('step4_clock.json', R, F, dict(description=__doc__, frame_lam_hull=f, lam1=[dn(lo(lo1)), up(hi(up1))], t1=C['t1']))
