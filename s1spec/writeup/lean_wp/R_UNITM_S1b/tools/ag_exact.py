"""RM1b: exact recheck of NumModFF.agC / agS (FFields.lean) against the certificate's own boxes.
Field: |k(x)| (1e-3|psi3| + 1e-6|h2| + eta) <= 1 - AGL, eta = 1/100 core, 1/50 strip, AGL = exact double of ag_min.
Per box: arb upper ends (prec 100, as lem_integrals.py) converted EXACTLY to Fractions (man_exp); all further
arithmetic in Fractions with the exact decimals 1/1000, 1/10^6, 1/100, 1/50.  No float enters a comparison.
Also: replay of the script's float chain (kmax, kpsi, ag_min) and the 'separated' exact need kpsi_ex + kmax_ex/100.
Read-only on the proof tree (run with -B; cwd = lemma dir)."""
import sys, os, json, hashlib
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
LEM = '/home/claude/s1spec/step3nl_v4c/agent_mod/lemma'
os.chdir(LEM); sys.path.insert(0, LEM)
import lem_integrals as LI
from flint import arb, ctx
J = json.load(open('lem_integrals.json'))
AGL = Fr('0.983055791092600994574013384408317506313323974609375')
assert Fr(J['ag_min']) == AGL
ROOM = 1 - AGL
def exu(z):
    u = abs(z).upper()          # exact arb (radius 0) >= sup|z|
    m, e = u.man_exp()
    return Fr(int(m)) * Fr(2) ** int(e)
st = dict(core=dict(n=0, need=Fr(0), kmax=Fr(0), kpsi=Fr(0), x=None), strip=dict(n=0, need=Fr(0), kmax=Fr(0), kpsi=Fr(0), x=None))
kmax_f = 0.0; kpsi_f = 0.0; nround = 0
xmin = None; xmax = None
for b in LI.boxes():
    k = exu(b['k']); y0 = exu(b['y'][0]); h0 = exu(b['hh'][0])
    z = 'strip' if b['strip'] else 'core'; s = st[z]
    eta = Fr(1, 50) if b['strip'] else Fr(1, 100)
    u0 = y0 / 1000 + h0 / 10 ** 6
    need = k * (u0 + eta)
    s['n'] += 1
    if need > s['need']: s['need'] = need; s['x'] = float(b['X'].mid())
    s['kmax'] = max(s['kmax'], k); s['kpsi'] = max(s['kpsi'], k * u0)
    # float chain of the script
    kk = float(LI.ab(b['k']).upper())
    if Fr(kk) < k: nround += 1
    kmax_f = max(kmax_f, kk)
    kpsi_f = max(kpsi_f, kk * (LI.AMAX * float(LI.ab(b['y'][0]).upper()) + LI.AMAX ** 2 * float(LI.ab(b['hh'][0]).upper())))
    xl = float(b['X'].lower()); xh = float(b['X'].upper())
    xmin = xl if xmin is None else min(xmin, xl); xmax = xh if xmax is None else max(xmax, xh)
ag_f = 1 - kpsi_f - kmax_f * LI.ETA0
out = dict(prec=ctx.prec, AGL=str(AGL), one_minus_AGL=float(ROOM), script_float_replay=dict(kmax=kmax_f, kpsi=kpsi_f, ag_min=ag_f,
           equals_json=(ag_f == J['ag_min']), boxes_where_float_k_below_exact_upper=nround), x_range=[xmin, xmax])
for z, s in st.items():
    eta = Fr(1, 50) if z == 'strip' else Fr(1, 100)
    sep = s['kpsi'] + s['kmax'] * eta
    out[z] = dict(boxes=s['n'], need_exact=float(s['need']), need_at_x=s['x'], ok=bool(s['need'] <= ROOM), room_abs=float(ROOM - s['need']),
                  room_abs_exact=str(ROOM - s['need']), sup_k_exact=float(s['kmax']), kpsi_exact=float(s['kpsi']),
                  separated_need_ok=bool(sep <= ROOM), separated_room=float(ROOM - sep))
print(json.dumps(out, indent=1))
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/R_UNITM_S1b/out/ag_exact.json', 'w'), indent=1)
