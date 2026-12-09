#!/usr/bin/env python3
"""W3P tasks SPN and PF1 (REVIEW_W2A.md sec. 4.4).

SPN  The fixed-number premise ShellProfNum (S) (D : SlowData5): the profile part of F:lem:data on the shell, i.e. exactly the
     fields the Lean-shaped replay (GATES flux_gate.py = flux2_data.py X4) uses:
       dShI k  >= int_S (D^k d)^2 ds   (k = 0..4),   d = d_c(alpha, .) = SA.D1.TR.dProfC D alpha (-sigma_tip), D = sigma d/dsigma
       PShI i  >= int_S (P^(i))^2 ds   (i = 2, 3, 4), P^(i) = Pj D alpha i x (x-derivative), ds = dsigma/sigma, sigma = x + sigma_tip
       P2sqSh  >= int_S (P'')^4 ds
     at every |alpha| <= 2.5e-4.  Source: the PINNED fix13_v37chain/flux/out/chart4_shell.json (keys Dd_int_ds, P_int_ds, P2sq_int_ds; arb, outward,
     integrated over the whole shell sigma in [54.75, 57.76] which contains [57 + sigma_tip, 60 + sigma_tip]).  Literal = smallest 6-significant-digit
     decimal >= the pinned upper double (>= the arb upper endpoint; both checked exactly).  The sup keys Dd_sup, Pbar are NOT used by PF1 (not proposed).
     |S|_s:  int_{57+st}^{60+st} dsigma/sigma <= 3/(57 + sigma_tip) <= 3/54.75 = 4/73 (Lean-provable, no log, TipEncl), used instead of log(57.76/54.75).

PF1  The closed-arithmetic node MDataArith (Lean form of flux2_data.py X4), evaluated in EXACT rationals at
       K = hairK (Glue/HairConsts.lean: Eh, C0 1, C1 1, C0 2, C1 2), the shell literals of ChartNum.lean (AshK, Bsh.., rhoSh, eSh), the SPN literals,
       the exact theta weights of flux2_data.json, sigma_min = 54.75, sigma_max = 57.76, y_max = 57.76 + eSh, beta_A = 2,
     against the FWL literals (Flux3/Window.lean) and, for the level-4 s2 term, the window literals FC.sig2c, FC.sig2s of flux2Consts_hairR
     (Flux2/ConstsR.lean).  Order (F4): m3 -> s2 (DataArith, M2 m3c <= sig2c, M2^2/3 + M2 + M2 m3s <= sig2s) -> m4.
     Square roots enter only through witnesses r with r >= 0, r^2 >= x (smallest 12-significant-digit decimal >= sqrt x), so every node is a
     polynomial inequality between rationals:  pointwise nodes in squared form, window nodes as sum_i w_i^2 a_i / theta_i (w_i^2 rational).
Outputs out/spn_literals.json, out/pf1_exact.json (args block, pinned inputs asserted against manifest_v39)."""
import sys, os, re, json, math
from fractions import Fraction as Fr
from decimal import Decimal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as G

FX = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out'
F_C4, F_DATA = os.path.join(FX, 'chart4_shell.json'), os.path.join(FX, 'flux2_data.json')
L = os.path.join(G.REPO, 'lean/CWFlow/Hairclip')
L_NUM, L_WIN, L_CR, L_HK = (os.path.join(L, p) for p in ('TipRay/ChartNum.lean', 'Flux3/Window.lean', 'Flux2/ConstsR.lean', 'Glue/HairConsts.lean'))
ARGS = G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'common.py'), F_C4, F_DATA, L_NUM, L_WIN, L_CR, L_HK],
                    required_pinned=[F_C4, F_DATA])
CHK = {}


def ok(name, val):
    CHK[name] = bool(val); print('%-100s %s' % (name, bool(val)), flush=True); assert val, name


def arb_upper(s):
    """exact upper endpoint of an arb string '[m +/- r]'"""
    m = re.fullmatch(r'\[(\S+) \+/- (\S+)\]', s.strip())
    return Fr(Decimal(m.group(1))) + Fr(Decimal(m.group(2)))


def dec(x):
    x = Fr(x)
    d = Decimal(x.numerator) / Decimal(x.denominator)
    return format(d.normalize(), 'g') if x.denominator != 1 else str(x.numerator)


def sqrt_up(x, sig=12):
    """smallest decimal r with `sig` significant digits and r^2 >= x (exact)"""
    x = Fr(x); assert x >= 0
    if x == 0: return Fr(0)
    e = math.floor(math.log10(float(x)) / 2) - sig + 1
    q = Fr(10) ** e
    n = math.isqrt(math.floor(x / q ** 2))
    while Fr(n) ** 2 * q ** 2 < x: n += 1
    while n > 0 and Fr(n - 1) ** 2 * q ** 2 >= x: n -= 1
    r = n * q
    assert r * r >= x and (r - q) ** 2 < x
    return r


def inv_sqrt_up(x, sig=12):
    """smallest decimal r with r^2 x >= 1"""
    r = sqrt_up(1 / Fr(x), sig); assert r * r * x >= 1
    return r


# ====================================================================== SPN
X3 = json.load(open(F_C4))['res']; D = json.load(open(F_DATA))['res']
ok('chart4_shell: shell [54.75, 57.76], alpha box 2.5e-4, 49 cells', X3['shell'] == ['54.75', '57.76'] and X3['boxes']['alpha'] == '2.5e-4' and X3['cells'] == 49)
SPN = {}


def spn(name, rec, key, note):
    upd = Fr(rec['up']); au = arb_upper(rec['arb']); lit = G.rup(upd, 6)
    ok('SPN %s: up double >= arb upper; lit %s >= up (exact)' % (name, dec(lit)), upd >= au and lit >= upd)
    SPN[name] = dict(lit=lit, raw=upd, arb=rec['arb'], key=key, note=note, room=float(lit / au - 1))
    return lit


dShI = [spn('dShI%d' % k, X3['Dd_int_ds'][k], 'res.Dd_int_ds.%d' % k, 'int_S (D^%d d)^2 ds' % k) for k in range(5)]
PShI = {i: spn('PShI%d' % i, X3['P_int_ds'][i], 'res.P_int_ds.%d' % i, 'int_S (P^(%d))^2 ds' % i) for i in (2, 3, 4)}
P2sqSh = spn('P2sqSh', X3['P2sq_int_ds'], 'res.P2sq_int_ds', "int_S (P'')^4 ds")
SDS = Fr(3) / Fr('54.75')
ok('|S|_s Lean bound 3/54.75 = 4/73 >= certified log(57.76/54.75)', SDS == Fr(4, 73) and SDS >= arb_upper(X3['S_ds']['arb']))

# ====================================================================== Lean literals
num = open(L_NUM, encoding='utf-8').read()
m = re.search(r'def AshK : Fin 5 → ℝ := !\[([^\]]*)\]', num); ASH = [Fr(Decimal(v.strip())) for v in m.group(1).split(',')]
LD = G.lean_defs(L_NUM)
BSH = {k: LD['Bsh' + k] for k in ('22', '32', '33', '42', '43', '44')}; B422 = LD['Bsh422']; RHO = LD['rhoSh']; ESH = LD['eSh']
ok('ChartNum shell literals parsed (AshK x5, Bsh x6, Bsh422, rhoSh, eSh)', len(ASH) == 5 and all(v > 0 for v in list(BSH.values()) + [B422, RHO, ESH]))
W = {k: v for k, v in G.lean_defs(L_WIN).items()}
FWL = {k: W[k] for k in ('M0', 'M1', 'M2', 'm3c', 'm3s', 'm4c', 'm4s')}
CR = G.lean_defs(L_CR); SIG2C, SIG2S = CR['sig2c'], CR['sig2s']
hk = open(L_HK, encoding='utf-8').read()
ok('hairK text (Eh, C0, C1) as transcribed', re.search(r'Eh := fun j => match j with\n\s+\| 0 => 1\.2004e-6\n\s+\| 1 => 1\.0442e-4\n\s+\| _ => 0\.0567904', hk) is not None
   and re.search(r'C0 := fun k => match k with\n\s+\| 0 => 1\.1328e-6\n\s+\| 1 => 1\.6626e-4\n\s+\| _ => 116\.3593', hk) is not None
   and re.search(r'C1 := fun k => match k with\n\s+\| 0 => 1\.5226e-9\n\s+\| 1 => 5\.52694e-8\n\s+\| _ => 0\.2605999', hk) is not None)
EH = [Fr('1.2004e-6'), Fr('1.0442e-4'), Fr('0.0567904')]; C0 = {1: Fr('1.6626e-4'), 2: Fr('116.3593')}; C1 = {1: Fr('5.52694e-8'), 2: Fr('0.2605999')}
TH3 = [Fr(t) for t in D['theta']['level3']]; TH4 = [Fr(t) for t in D['theta']['level4']]
ok('theta: 4 (level 3) + 15 (level 4) exact rationals, positive, sums <= 1', len(TH3) == 4 and len(TH4) == 15 and min(TH3 + TH4) > 0 and sum(TH3) <= 1 and sum(TH4) <= 1)
SMIN, SMAX, BETA = Fr('54.75'), Fr('57.76'), Fr(2)
YMAX = SMAX + ESH

# ====================================================================== PF1 (exact)
WIT = {}


def wit(name, x):
    r = sqrt_up(x); WIT[name] = dict(x=x, r=r); return r


Q = [(1 + RHO) * (YMAX / 28) * BETA * EH[k] for k in range(3)]                  # (1+rho) ||z_k||^2 bound
zq = [wit('zq%d' % k, Q[k]) for k in range(3)]
rD = [wit('rD%d' % k, dShI[k]) for k in range(5)]
rS = wit('rS', SDS); rP = {i: wit('rP%d' % i, PShI[i]) for i in (2, 3, 4)}; rP2sq = wit('rP2sq', P2sqSh)
isq = inv_sqrt_up(SMIN); WIT['isqSmin'] = dict(x=1 / SMIN, r=isq)
M0, M1, M2 = FWL['M0'], FWL['M1'], FWL['M2']
NODES = {}


def node(name, lhs, rhs, note, sqroot=False):
    """lhs <= rhs exactly; room reported as rhs/lhs - 1 (for squared nodes: sqrt(rhs/lhs) - 1 = room of the unsquared literal)"""
    holds = lhs <= rhs
    rr = float(rhs / lhs)
    room = (math.sqrt(rr) - 1) if sqroot else (rr - 1)
    NODES[name] = dict(lhs=G.fstr(lhs) if hasattr(G, 'fstr') else float(lhs), rhs=float(rhs), holds=bool(holds), room=room, squared=sqroot, note=note)
    print('  node %-28s room %+.4e  %s   (%s)' % (name, room, 'OK' if holds else 'FAILS', note), flush=True)
    return holds


ypt0 = zq[0] + rD[0] + ASH[0] * rS
ypt1 = zq[1] + rD[1] + ASH[1] * rS
r2 = zq[2] + rD[2] + ASH[2] * rS + BSH['22'] * rP[2]
d22 = 1 - BSH['22'] / SMIN ** 2
ok('level-2 absorption factor 1 - Bsh22/smin^2 > 0', d22 > 0)
node('M0: smax*ypt0^2 <= M0^2', SMAX * ypt0 ** 2, M0 ** 2, 'M_0 <= smax^1/2 y_0', True)
node('M1: ypt1^2 <= smin*M1^2', ypt1 ** 2, SMIN * M1 ** 2, 'M_1 <= smin^-1/2 y_1', True)
node('M2: (r2+ypt1)^2 <= smin^3 d22^2 M2^2', (r2 + ypt1) ** 2, SMIN ** 3 * d22 ** 2 * M2 ** 2,
     'M_2 <= smin^-3/2 (y_2 + y_1), y_2 <= r_2 + Bsh22 smin^-1/2 M_2', True)
ypt2 = r2 + BSH['22'] * isq * M2                                                      # y_2 with the literal M2
# windows: term = (w2, a, b): contributes w2*(a + b T) to the square of one Minkowski summand
F = YMAX ** 5 / 28 * 2
zwin = {3: (1 + RHO, F * C0[1], F * C1[1]), 4: (1 + RHO, F * C0[2], F * C1[2])}
rate = lambda c: (Fr(1), Fr(0), c * c)
scale = lambda Lst, s2: [(w2 * s2, a, b) for (w2, a, b) in Lst]
c3 = rD[3] + ASH[3] * rS + BSH['32'] * (M2 * isq + rP[2]) + BSH['33'] * rP[3]
d33 = 1 - BSH['33'] / SMIN ** 3
s3sq = Fr(1) / (SMIN ** 5 * d33 ** 2)                                                 # (f3/den3)^2, f3 = smin^-5/2
L3 = scale([zwin[3], rate(c3), scale([rate(ypt2)], Fr(9))[0], scale([rate(ypt1)], Fr(4))[0]], s3sq)


def square(Lst, th):
    assert len(Lst) == len(th)
    return sum(w2 * a / t for (w2, a, b), t in zip(Lst, th)), sum(w2 * b / t for (w2, a, b), t in zip(Lst, th))


m3c, m3s = square(L3, TH3)
node('m3c: sum w^2 a/theta <= FWL.m3c', m3c, FWL['m3c'], 'int_I M_3^2 <= m3c + m3s T (constant part)')
node('m3s: sum w^2 b/theta <= FWL.m3s', m3s, FWL['m3s'], 'slope part')
node('s2c (DataArith): M2 m3c <= FC.sig2c', M2 * FWL['m3c'], SIG2C, 'Agmon window, lam_s = 1 (Lean dataArith_hairR)')
node('s2s (DataArith): M2^2/3 + M2 + M2 m3s <= FC.sig2s', M2 ** 2 / 3 + M2 + M2 * FWL['m3s'], SIG2S, 'Agmon window slope')
c4 = rD[4] + ASH[4] * rS + BSH['42'] * (M2 * isq + rP[2]) + BSH['43'] * rP[3] + BSH['44'] * rP[4] + 2 * B422 * rP2sq
d44 = 1 - BSH['44'] / SMIN ** 4
s4sq = Fr(1) / (SMIN ** 7 * d44 ** 2)
L4 = [zwin[4], rate(c4)] + scale(L3, BSH['43'] ** 2 / SMIN) + [(4 * B422 ** 2 * M2 ** 2 / SMIN, SIG2C, SIG2S)]
Y3 = [zwin[3], rate(c3)] + scale(L3, BSH['33'] ** 2 / SMIN)
L4full = scale(L4 + scale(Y3, Fr(36)) + [(Fr(121), Fr(0), ypt2 ** 2), (Fr(36), Fr(0), ypt1 ** 2)], s4sq)
m4c, m4s = square(L4full, TH4)
node('m4c: sum w^2 a/theta <= FWL.m4c', m4c, FWL['m4c'], 'int_I M_4^2 <= m4c + m4s T, s2 window = FC.sig2c/s (F4 order m3 -> s2 -> m4)')
node('m4s: sum w^2 b/theta <= FWL.m4s', m4s, FWL['m4s'], 'slope part')
for nm, (x, r) in ((k, (v['x'], v['r'])) for k, v in WIT.items()):
    pass
ok('PF1: every MDataArith node holds exactly at hairK and the FWL literals', all(v['holds'] for v in NODES.values()))
ok('witnesses: r >= 0 and r^2 * (x or 1/x) relation exact', all(v['r'] >= 0 and (v['r'] ** 2 >= v['x']) for v in WIT.values()))

# reference: the GATES Lean-shaped replay at hairK (arb, flux_gate_hairK.json): the exact nodes must be consistent (same structure)
try:
    GH = json.load(open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate_hairK.json'))['replay']
    ref = dict(m3c=float(Fr(GH['m3c'])) if isinstance(GH['m3c'], str) else GH['m3c'])
except Exception as ex:
    GH = None
CMP = {}
if GH is not None:
    for k, v in (('m3c', m3c), ('m3s', m3s), ('m4c', m4c), ('m4s', m4s)):
        g = float(GH[k]) if not isinstance(GH[k], str) else float(Fr(GH[k]))
        CMP[k] = dict(exact_node=float(v), gates_hairK_replay=g, rel=float(v) / g - 1)
    print('vs GATES hairK replay (differences: Sds 4/73 vs log, y_2 with literal M2, witnesses, sig2 = FC literals):', json.dumps(CMP), flush=True)

# ====================================================================== records
lean_struct = r'''/-- **Fixed-number premise: the profile part of F:lem:data on the shell** (W3P SPN; REVIEW_W2A §4.4).
`d = d_c(α, ·)` at `c = −σ_tip`, `P⁽ⁱ⁾ = Pj D α i` (x-derivatives of `αψ̂₃′ + α²ĥ₂′`), `ds = dσ/σ`, `σ = x + σ_tip`, at every
`|α| ≤ 2.5·10⁻⁴`. Certificate: `chart4_shell.json` (pinned v39), integrals over the whole shell `σ ∈ [54.75, 57.76]`. Only the fields
the Lean-shaped replay PF1 uses. `P⁽⁴⁾` and `D⁴d` need `ψ̂₃⁽⁵⁾`, `ĥ₂⁽⁵⁾` (far-field piece, `SlowData5`). -/
structure ShellProfNum (S : Shrinker) (D : SlowData5) : Prop where
  dDint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ k : Fin 5,
    ∫ σ in (57 + S.sigmaTip)..(60 + S.sigmaTip),
      sDer k (SA.D1.TR.dProfC D.toSlowData α (-S.sigmaTip)) (Real.log σ) ^ 2 / σ ≤ dShI k
  Pint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ i : Fin 3,
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α ((i : ℕ) + 2) x ^ 2 / (x + S.sigmaTip) ≤ PShI i
  P2sq : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α 2 x ^ 4 / (x + S.sigmaTip) ≤ P2sqSh'''
CF = 's1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json'
tags = []
for k in range(5):
    r = SPN['dShI%d' % k]; tags.append('@cert file=%s key=%s raw=%r lit=%s dir=up kind=c' % (CF, r['key'], float(r['raw']), dec(r['lit'])))
for i in (2, 3, 4):
    r = SPN['PShI%d' % i]; tags.append('@cert file=%s key=%s raw=%r lit=%s dir=up kind=c' % (CF, r['key'], float(r['raw']), dec(r['lit'])))
r = SPN['P2sqSh']; tags.append('@cert file=%s key=%s raw=%r lit=%s dir=up kind=c' % (CF, r['key'], float(r['raw']), dec(r['lit'])))
lean_lits = ('def dShI : Fin 5 → ℝ := ![%s]\n' % ', '.join(dec(v) for v in dShI) +
             'def PShI : Fin 3 → ℝ := ![%s]   -- i = 2, 3, 4\n' % ', '.join(dec(PShI[i]) for i in (2, 3, 4)) +
             'def P2sqSh : ℝ := %s\n' % dec(P2sqSh))
spn_out = dict(stage='W3P SPN: ShellProfNum literals', lean_structure=lean_struct, lean_literals=lean_lits, cert_tags=tags,
               literals={k: dict(lit=dec(v['lit']), raw_up_double=repr(float(v['raw'])), arb=v['arb'], key=v['key'], note=v['note'],
                                 rel_room_over_arb_upper=v['room']) for k, v in SPN.items()},
               Sds=dict(value='4/73 = 3/54.75', note='Lean-provable bound of int dsigma/sigma over [57+st, 60+st] (st >= -2.25, TipEncl); certified log(57.76/54.75) = %s' % X3['S_ds']['arb']),
               not_proposed=dict(Dd_sup='unused by PF1', Pbar='unused by PF1', P_int_ds_0_1='unused by PF1'),
               checks={k: v for k, v in CHK.items() if k.startswith('SPN') or k.startswith('|S|') or k.startswith('chart4')}, args=ARGS)
h1 = G.dump('spn_literals.json', spn_out)
pf1_out = dict(stage='W3P PF1: MDataArith exact rational node at hairK and FWL', inputs=dict(
    hairK=dict(Eh=[dec(e) for e in EH], C0_1=dec(C0[1]), C1_1=dec(C1[1]), C0_2=dec(C0[2]), C1_2=dec(C1[2])),
    shell=dict(AshK=[dec(a) for a in ASH], Bsh={k: dec(v) for k, v in BSH.items()}, Bsh422=dec(B422), rhoSh=dec(RHO), eSh=dec(ESH)),
    spn=dict(dShI=[dec(v) for v in dShI], PShI={str(i): dec(PShI[i]) for i in (2, 3, 4)}, P2sqSh=dec(P2sqSh), Sds='4/73'),
    FWL={k: dec(v) for k, v in FWL.items()}, FC=dict(sig2c=dec(SIG2C), sig2s=dec(SIG2S)), theta=dict(level3=D['theta']['level3'], level4=D['theta']['level4']),
    sigma_min='54.75', sigma_max='57.76', y_max='57.76 + eSh', beta_A='2'),
    witnesses={k: dict(x=float(v['x']), r=dec(v['r'])) for k, v in WIT.items()},
    nodes=NODES, exact_values=dict(m3c=repr(float(m3c)), m3s=repr(float(m3s)), m4c=repr(float(m4c)), m4s=repr(float(m4s)),
                                   M0_needed=repr(math.sqrt(float(SMAX * ypt0 ** 2))), M1_needed=repr(math.sqrt(float(ypt1 ** 2 / SMIN))),
                                   M2_needed=repr(math.sqrt(float((r2 + ypt1) ** 2 / (SMIN ** 3 * d22 ** 2))))),
    vs_gates_hairK=CMP, all_pass=all(v['holds'] for v in NODES.values()), checks=CHK, args=ARGS)
h2 = G.dump('pf1_exact.json', pf1_out)
print('spn_literals.json', h1); print('pf1_exact.json', h2)
print(lean_lits)
