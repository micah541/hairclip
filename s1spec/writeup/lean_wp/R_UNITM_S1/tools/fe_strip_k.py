"""RM1 review tool (F-E): is the E-matrix certificate (lem_integrals.py, global alpha_g >= ag_min computed with |w| <= 0.01)
valid on the strip sigma in [29,32] when only |w| <= 0.02 holds there?  Needs, on every strip box,
    |k| * (|u0| + 0.02) <= 1 - ag_min   (|alpha| <= 1e-3).
Read-only: imports the certificate's own box generator (no file is written; run with -B, cwd = lemma dir).
[cert-level arithmetic: arb upper ends as in lem_integrals.py; this is a review check, not a pinned stage]"""
import sys, os, json
sys.dont_write_bytecode = True
LEM = '/home/claude/s1spec/step3nl_v4c/agent_mod/lemma'
os.chdir(LEM); sys.path.insert(0, LEM)
import lem_integrals as LI
from flint import arb
J = json.load(open('lem_integrals.json'))
AGM = J['ag_min']; AMAX = 1e-3
ab = LI.ab
ks = 0.0; need = 0.0; n = 0; kcore = 0.0; needcore = 0.0; xlo = 1e9; xhi = -1e9
for b in LI.boxes():
    kk = float(ab(b['k']).upper())
    u0 = AMAX * float(ab(b['y'][0]).upper()) + AMAX ** 2 * float(ab(b['hh'][0]).upper())
    if b['strip']:
        n += 1; ks = max(ks, kk); need = max(need, kk * (u0 + 0.02))
        xlo = min(xlo, float(b['X'].lower())); xhi = max(xhi, float(b['X'].upper()))
    else:
        kcore = max(kcore, kk); needcore = max(needcore, kk * (u0 + 0.01))
out = dict(ag_min=AGM, one_minus_ag=1 - AGM, strip_boxes=n, strip_x=[xlo, xhi], sup_k_strip=ks, strip_need_k_times_u0_plus_002=need,
           core_sup_k=kcore, core_need_k_times_u0_plus_001=needcore, strip_ok=need <= 1 - AGM, core_ok=needcore <= 1 - AGM,
           strip_alpha_g_lower=1 - need)
print(json.dumps(out, indent=1))
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/R_UNITM_S1/out/fe_strip_k.json', 'w'), indent=1)
