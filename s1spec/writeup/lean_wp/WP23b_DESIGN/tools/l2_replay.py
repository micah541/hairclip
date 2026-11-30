#!/usr/bin/env python3
"""WP23b_DESIGN (2): level-2 targets of the (A) assembly in the TRUE reading (REVIEW_CONV2 F-3).
Runs step3nl_v4c_d1export/d1_replay_v3.py unmodified (runpy; its --out redirected into WP23b_DESIGN/out/work/) and reads the level-2 part of its
assemble() result RA, which that script computes but does not report.  In RA, level 2 uses:
  Lean input literals (SA/Consts.lean: J, s, kappaJ, abar, betabar, peak, c1W, dW+dWs, XR, b22R.., epsR), RHO = (1+rhoR)(1+kapMix) (true-reading mixed
  shift, kapMix = 4.8e-12), sliver G on the restricted domain (exported F5 literals), exported infl/frm tables (frm_tab m = 1,2,3), ln 2 = d9 or d16;
  CHAIN level-2 weights and tables (weights_t2.json Ghat_core_2k, slack, footw, W33; ramp_rep.json res.2; outer_L2.json) -- there is no Lean
  coefficient list at level 2 yet, so this is the chain tree with Lean inputs, NOT a Lean-shaped tree (rounding of level-2 literals not modelled).
Targets: SAlit gp2, Dsrc2, Ds2, F2_2 (pad 1e-9); G20, G21, kap2k: chain raw vs literal (no shift dependence).  Writes out/l2_replay[_tag].json."""
import sys, os, json, runpy, hashlib
from fractions import Fraction as Fr
HERE = '/home/claude/s1spec/writeup/lean_wp/WP23b_DESIGN'
SRC = '/home/claude/s1spec/step3nl_v4c_d1export/d1_replay_v3.py'
extra = sys.argv[1:]; tag = ''.join(a.replace('--', '_').replace('/', 'o') for a in extra)
os.makedirs(HERE + '/out/work', exist_ok=True)
sys.argv = [SRC, '--out', HERE + '/out/work/d1_tree_v3_rerun%s.json' % tag] + extra
G = runpy.run_path(SRC, run_name='__main__')
RA, LC, AS, R3, FE2, IINT, fr_of, AR, arb = G['RA'], G['LC'], G['AS'], G['R3'], G['FE2'], G['IINT'], G['fr_of'], G['AR'], G['arb']
out = dict(targets={}, parts={}, argv=extra)
def tgt(name, val, lit, rel):
    v = fr_of(val.upper()) if rel == '<=' else fr_of(val.lower()); ok = (v <= lit) if rel == '<=' else (v >= lit)
    mg = (lit/v) if rel == '<=' else (v/lit)
    out['targets'][name] = dict(ok=ok, replay='%.15e' % float(v), lit=str(float(lit)), rel=rel, room='%.4e' % float(mg - 1), room_over_pad='%.4f' % float((mg - 1)*10**9))
    print('%-28s %s replay %.15e lit %.12e room %.4e (%.4f of the 1e-9 pad) %s' % (name, rel, float(v), float(lit), float(mg - 1), float((mg - 1)*10**9), 'PASS' if ok else 'FAIL'))
    return ok
j = 2; inf = RA['info'][j]; pa = RA['parts'][j]
ok = tgt('gp2', RA['gp'][j], LC['gp2'], '>=')
ok &= tgt('Dsrc2', inf['D'], LC['Dsrc2'], '<=')
ok &= tgt('Ds2', inf['D_window_slope'], LC['Ds2'], '<=')
ok &= tgt('D_window_const2<=Dsrc2', inf['D_window_const'], LC['Dsrc2'], '<=')
r0 = R3.r0_honest(AS.BETA, AS.AL, AS.ABAR, AS.ABAR); F2 = (r0*AS.P**j*IINT.sqrt() + FE2[j].sqrt())**2
ok &= tgt('F2_2', F2, LC['F2_2'], '<=')
CHN = json.load(open(G['C'] + '/out/A_interface.json'))
for k in (0, 1): ok &= tgt('G2%d (chain raw)' % k, arb(CHN['interface28']['Ghat_core'][2][k]['double']), LC['G2%d' % k], '<=')
for k in (0, 1, 2): ok &= tgt('kap2%d (chain raw)' % k, arb(CHN['res']['tight']['kappa_o'][2][k]['double']), LC['kap2%d' % k], '<=')
for k in ('inflow', 'ramp_comm', 'top', 'cls', 'foot', 'S33', 'extra'): out['parts'][k] = float(pa[k].upper())
out['parts']['Phi'] = float(inf['Phi'].upper()); out['parts']['deltas'] = {k: str(v) for k, v in inf['deltas'].items()}
out['parts']['classes'] = [dict(I=c['I'], tag=c['tag'], handler=c['handler'], route=c.get('route'), cost=float(c['cost'].upper())) for c in inf['classes']]
out['parts']['top'] = {k: (float(v.upper()) if hasattr(v, 'upper') and not isinstance(v, str) else str(v)) for k, v in inf['top'].items()}
out['all_ok'] = bool(ok); out['inputs'] = {p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in (SRC, os.path.abspath(__file__), '/home/claude/s1spec/step3nl_v4c_d1export/out/d1_export.json')}
json.dump(out, open(HERE + '/out/l2_replay%s.json' % tag, 'w'), indent=1, sort_keys=True)
print('level-2 parts', json.dumps(out['parts'])[:1500]); print('ALL LEVEL-2 TARGETS:', 'PASS' if ok else 'FAIL')
