"""UNITM_S1 (unit M stage 1): literals, Lean-shaped exact-rational precheck and Lean generator for `ModM/Const.lean`
(record `ModC`, literal `modC`) and `ModM/ArithGen.lean` (structure `ModArith`, the closed facts).

Route (binding, UNITM_G0 §3): H from the INTERSECTED G33 (psi3ip box ∩ pair_f3 g0 box); G-b in the form
"∃ G' in the box [Gp], form bound" (the box is computed here exactly from gram8_g1s4.json, as in mod_replay.py, and
rounded outward); N3Pi for proj123 (e0_lemma_consts n3_123_intersectedG33 + 1 ulp); the Qfull field in the gate's
corrected sign form with the extra Cauchy–Schwarz term (coefficient-box excess) in N(α); N(α) = c0 + c1 α + c2 α².

Every node: exact Fraction arithmetic on the literals (no floats), the result checkpointed outward to DIG significant
digits as a new derived field, and the closed fact `checkpoint relation expression` recorded for Lean.
Ingredient literals: the certificate double widened one ulp outward (box ends outward), then rounded outward to DIG
digits; Lean-field ingredients (eiC, e02C) use the Lean literal.
usage: nice -n 19 python3 -I -B tools/gen_modm.py   (writes out/precheck.json, out/*.lean)"""
import sys, os, json, re, math, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fractions import Fraction as Fr
from modm_dsl import X, Rec, Facts, cpu, cpd, dec_str, xsum

T0 = time.time()
V = '/home/claude/s1spec/step3nl_v4c/'
G0 = '/home/claude/s1spec/writeup/lean_wp/UNITM_G0/'
LEAN = os.environ['RP_LEAN'] + '/'
OUTD = os.environ['RP_OUT']
PADQ = Fr(os.environ.get('RP_PAD', '1e-6'))
OLDL = open(os.environ['RP_OLDCONST'], encoding='utf-8').read()
OLDC = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^  (\w+) := ([-+0-9.eE]+)\s*$', OLDL[OLDL.index('def modC : ModC where'):], re.M)}
CERT = '/home/claude/s1spec/step3nl_v4c_c4repad/out/cert/step3nl_v4c/'
def cp_(p):
    q = p.replace(V, CERT)
    return q if os.path.exists(q) else p
SRC = dict(
    gram8=V + 'agent_mod/gram8_g1s4.json', pair_f3=V + 'agent_mod/bloop/pair_f3.json', bloop=V + 'agent_mod/bloop/bloop.json',
    lem_int=V + 'agent_mod/lemma/lem_integrals.json', lyap_extra=V + 'agent_mod/lemma/lyap_extra.json',
    lyap2='/home/claude/s1spec/step3/lyap_consts2.json', psi3ip=V + 'psi3ip.json',
    run_n8=V + 'agent_mod/ibp/run_0.0005_0.02_n8.json', final=V + 'agent_mod/ibp/final_5e-4.json', mod_ibp=V + 'agent_mod/ibp/mod_ibp.json',
    e0_lemma=V + 'v4bcert/out/e0_lemma_consts.json', r2=V + 'v4bcert/out/r2_strip_ibp.json',
    lean_eis=LEAN + 'EIS/Const.lean', lean_e02=LEAN + 'E02S/Const.lean', lean_table=LEAN + 'Cells/Table.lean',
    g0_run1=G0 + 'out/mod_replay_run1.json')
SRC = {k: cp_(p) for k, p in SRC.items()}
CHG = []
SHA = {k: hashlib.sha256(open(p, 'rb').read()).hexdigest() for k, p in SRC.items()}
J = {k: json.load(open(p)) for k, p in SRC.items() if p.endswith('.json')}
REL = lambda p: p.replace('/home/claude/', '')


def U(x):
    return Fr(math.nextafter(float(x), math.inf))


def Dn(x):
    return Fr(math.nextafter(float(x), -math.inf))


def lean_block(path, start):
    s = open(path, encoding='utf-8').read()
    b = s[s.index(start):]
    return {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^\s+(\w+) := ([-+0-9.eE]+)\s', b, re.M)}


EIC = lean_block(SRC['lean_eis'], 'def eiC')
E02 = lean_block(SRC['lean_e02'], 'def e02C')
tab = open(SRC['lean_table'], encoding='utf-8').read()
TAB = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^def (\w+) : ℚ := ([-+0-9.eE]+)\s*$', tab, re.M)}

R = Rec(); F = Facts()
CE = lambda n: X(EIC[n], f'CE.{n}')          # eiC literal
C2 = lambda n: X(E02[n], f'C2.{n}')          # e02C literal


def keep(name, raw_w, raw, up):
    """current literal if it covers the certified double(s) `raw`; else raw padded outward by PADQ, 12 digits outward"""
    from modm_dsl import dec_round
    o = OLDC.get(name)
    # the producers print float(z.upper()) (round to nearest, RM1b F-3): "covers" = beyond the double widened by one ulp
    rw = raw if raw_w is not None and raw_w == raw else (U(raw) if up else Dn(raw))
    if o is not None and (o >= rw if up else o <= rw):
        return o
    x = Fr(raw); x = x + abs(x) * PADQ if up else x - abs(x) * PADQ
    n = dec_round(x, 12, up); CHG.append((name, o, raw, n, up)); return n


def tag(src, key, raw, lit, d, kind='c', extra=''):
    return f'@cert file={REL(SRC[src])} key={key} raw={raw!r} lit={dec_str(lit)} dir={d} kind={kind}' + extra


def ing(name, src, key, raw, up, doc, widen=True):
    """ingredient literal: certificate double `raw` widened one ulp outward, rounded outward to DIG digits."""
    w = (U(raw) if up else Dn(raw)) if widen else Fr(raw)
    lit = keep(name, w, Fr(raw), up)
    return R.add(name, lit, doc, tag(src, key, float(raw), lit, 'up' if up else 'down'))


def der(name, val, up, doc):
    """derived (checkpoint) literal, no certificate tag (kind a: proved by a ModArith fact)."""
    lit = cpu(val) if up else cpd(val)
    o_ = OLDC.get(name)
    if o_ is not None and (o_ >= val if up else o_ <= val) and abs(o_ - val) <= abs(val) * Fr(1, 10 ** 19) * 2:
        lit = o_
    return R.add(name, lit, doc + ' (derived checkpoint; its validity is a `ModArith` fact)')


# ---------------------------------------------------------------------------------------------- interval nodes
class I:
    """interval node: lo, hi are X (field references); value interval exact."""
    __slots__ = ('lo', 'hi', 'name', 'proof')

    def __init__(s, lo, hi, name, proof):
        s.lo, s.hi, s.name, s.proof = lo, hi, name, proof


PROOF = []          # generated Lean `have` lines for the real-side chain
NODE_ID = [0]


def nid(p):
    NODE_ID[0] += 1
    return f'{p}{NODE_ID[0]}'


DEFS = []


def define(node, dname, doc):
    DEFS.append((dname, node.proof, doc))
    node.proof = f'({dname} v)'
    return node


def ibox(name, lo, hi, proof):
    return I(lo, hi, name, proof)


def i_add(a, b, name):
    L = der(name + 'lo', a.lo.v + b.lo.v, False, f'lower end of `{name}`'); Hh = der(name + 'hi', a.hi.v + b.hi.v, True, f'upper end of `{name}`')
    F.le(name + '_l', L, a.lo + b.lo); F.le(name + '_u', a.hi + b.hi, Hh)
    PROOF.append(f'  have {name} := mem_add {a.name} {b.name} h.{name}_l h.{name}_u')
    return I(L, Hh, name, f'({a.proof} + {b.proof})')


def i_sub(a, b, name):
    L = der(name + 'lo', a.lo.v - b.hi.v, False, f'lower end of `{name}`'); Hh = der(name + 'hi', a.hi.v - b.lo.v, True, f'upper end of `{name}`')
    F.le(name + '_l', L, a.lo - b.hi); F.le(name + '_u', a.hi - b.lo, Hh)
    PROOF.append(f'  have {name} := mem_sub {a.name} {b.name} h.{name}_l h.{name}_u')
    return I(L, Hh, name, f'({a.proof} - {b.proof})')


def i_neg(a, name):
    L = der(name + 'lo', -a.hi.v, False, f'lower end of `{name}`'); Hh = der(name + 'hi', -a.lo.v, True, f'upper end of `{name}`')
    F.le(name + '_l', L, -a.hi); F.le(name + '_u', -a.lo, Hh)
    PROOF.append(f'  have {name} := mem_neg {a.name} h.{name}_l h.{name}_u')
    return I(L, Hh, name, f'(-{a.proof})')


def i_mul(a, b, name):
    cs = [(a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi)]
    vals = [x.v * y.v for x, y in cs]
    L = der(name + 'lo', min(vals), False, f'lower end of `{name}`'); Hh = der(name + 'hi', max(vals), True, f'upper end of `{name}`')
    for k, (x, y) in enumerate(cs):
        F.le(f'{name}_l{k}', L, x * y); F.le(f'{name}_u{k}', x * y, Hh)
    PROOF.append(f'  have {name} := mem_mul {a.name} {b.name} h.{name}_l0 h.{name}_l1 h.{name}_l2 h.{name}_l3 '
                 f'h.{name}_u0 h.{name}_u1 h.{name}_u2 h.{name}_u3')
    return I(L, Hh, name, f'({a.proof} * {b.proof})')


def i_sq(a, name):
    if a.lo.v >= 0:
        L = der(name + 'lo', a.lo.v ** 2, False, f'lower end of `{name}`'); Hh = der(name + 'hi', a.hi.v ** 2, True, f'upper end of `{name}`')
        F.le(name + '_s', 0, a.lo); F.le(name + '_l', L, a.lo * a.lo); F.le(name + '_u', a.hi * a.hi, Hh)
        PROOF.append(f'  have {name} := mem_sq_pos {a.name} h.{name}_s h.{name}_l h.{name}_u')
    elif a.hi.v <= 0:
        L = der(name + 'lo', a.hi.v ** 2, False, f'lower end of `{name}`'); Hh = der(name + 'hi', a.lo.v ** 2, True, f'upper end of `{name}`')
        F.le(name + '_s', a.hi, 0); F.le(name + '_l', L, a.hi * a.hi); F.le(name + '_u', a.lo * a.lo, Hh)
        PROOF.append(f'  have {name} := mem_sq_neg {a.name} h.{name}_s h.{name}_l h.{name}_u')
    else:
        L = der(name + 'lo', 0, False, f'lower end of `{name}`'); Hh = der(name + 'hi', max(a.lo.v ** 2, a.hi.v ** 2), True, f'upper end of `{name}`')
        F.le(name + '_l', L, 0); F.le(name + '_u0', a.lo * a.lo, Hh); F.le(name + '_u1', a.hi * a.hi, Hh)
        PROOF.append(f'  have {name} := mem_sq {a.name} h.{name}_l h.{name}_u0 h.{name}_u1')
    return I(L, Hh, name, f'({a.proof} ^ 2)')


def i_inv(a, name):
    assert a.lo.v > 0
    L = der(name + 'lo', 1 / a.hi.v, False, f'lower end of `{name}`'); Hh = der(name + 'hi', 1 / a.lo.v, True, f'upper end of `{name}`')
    F.le(name + '_p', 0, a.lo, strict=True); F.le(name + '_s', 0, L); F.le(name + '_l', L * a.hi, 1); F.le(name + '_u', 1, Hh * a.lo)
    PROOF.append(f'  have {name} := mem_inv {a.name} h.{name}_p h.{name}_s h.{name}_l h.{name}_u')
    return I(L, Hh, name, f'({a.proof})⁻¹')


def i_mag(a, name, doc):
    m = max(abs(a.lo.v), abs(a.hi.v))
    M = der(name, m, True, doc)
    F.le(name + '_l', -M, a.lo); F.le(name + '_u', a.hi, M)
    PROOF.append(f'  have {name} := abs_le_of_mem {a.name} h.{name}_l h.{name}_u')
    return M


def s_sqrt(v_hi, name, doc):
    """scalar sqrt checkpoint: s >= 0, v_hi <= s^2."""
    from modm_dsl import dec_round
    s_exact = Fr(math.isqrt(int(v_hi.v * 10 ** 60)) + 1, 10 ** 30) if v_hi.v > 0 else Fr(0)
    while s_exact * s_exact < v_hi.v:
        s_exact += Fr(1, 10 ** 30)
    S = der(name, s_exact, True, doc)
    F.le(name + '_n', 0, S); F.le(name + '_sq', v_hi, S * S)
    return S


def s_up(name, expr, doc):
    """scalar upper checkpoint: expr <= field."""
    S = der(name, expr.v, True, doc)
    F.le(name + '_ub', expr, S)
    return S


# ---------------------------------------------------------------------------------------------- G-a
G8 = J['gram8']['G']; assert J['gram8']['names'] == ['Lf1', 'Lf2', 'gA', 'gB', 'Df1', 'Df2', 'f1', 'f2']
def gbox(name, i, j, doc):
    lo = ing(name + 'lo', 'gram8', f'G.{i}.{j}.0', G8[i][j][0], False, doc + ', lower end')
    hi = ing(name + 'hi', 'gram8', f'G.{i}.{j}.1', G8[i][j][1], True, doc + ', upper end')
    return I(lo, hi, 'g_' + name, 'v.' + name)
m00 = gbox('m00', 6, 6, '`⟨f₁, f₁⟩_ρ` (`gram8_g1s4.json`)'); m01 = gbox('m01', 6, 7, '`⟨f₁, f₂⟩_ρ`'); m11 = gbox('m11', 7, 7, '`⟨f₂, f₂⟩_ρ`')
assert G8[6][7] == G8[7][6]
LY, LX, P3, PF, LI = J['lyap2'], J['lyap_extra'], J['psi3ip'], J['pair_f3'], J['lem_int']
SP = LI['SP']
w13 = U(LY['psif3'][0]) + U(SP['1_F']); w23 = U(LY['psif3'][1]) + U(SP['2_F'])
g13 = R.add('g13', keep('g13', w13, w13, True), '`|⟨f₁, f₃⟩_ρ| ≤ g₁₃`: `lyap_consts2.json psif3[0]` + strip difference `lem_integrals.json SP.1_F` (both one ulp up)',
            tag('lyap2', 'psif3.0', LY['psif3'][0], keep('g13', w13, w13, True), 'up'))
g23 = R.add('g23', keep('g23', w23, w23, True), '`|⟨f₂, f₃⟩_ρ| ≤ g₂₃`: `psif3[1]` + `SP.2_F`',
            tag('lyap2', 'psif3.1', LY['psif3'][1], keep('g23', w23, w23, True), 'up'))
c0lo = der('c0lo', -g13.v, False, '`−g₁₃`'); F.le('c0lo_d', c0lo, -g13)
c1lo = der('c1lo', -g23.v, False, '`−g₂₃`'); F.le('c1lo_d', c1lo, -g23)
cv0 = I(c0lo, g13, 'g_c0', 'v.c0'); cv1 = I(c1lo, g23, 'g_c1', 'v.c1')


def rbox(name, key, sk, doc):
    lo_w = Dn(P3[key][0]) - U(SP[sk]); hi_w = U(P3[key][1]) + U(SP[sk])
    lo_l = keep(name + 'lo', lo_w, lo_w, False); hi_l = keep(name + 'hi', hi_w, hi_w, True)
    lo = R.add(name + 'lo', lo_l, doc + ', lower end (`psi3ip.json` − strip difference `SP.' + sk + '`)',
               tag('psi3ip', f'{key}.0', P3[key][0], lo_l, 'down'))
    hi = R.add(name + 'hi', hi_l, doc + ', upper end (`psi3ip.json` + `SP.' + sk + '`)',
               tag('psi3ip', f'{key}.1', P3[key][1], hi_l, 'up'))
    return I(lo, hi, 'g_' + name, 'v.' + name)


r0 = rbox('r0', 'psi3_f1', 'y_1', '`⟨g₀, f₁⟩_ρ`'); r1 = rbox('r1', 'psi3_f2', 'y_2', '`⟨g₀, f₂⟩_ρ`')
g33L = rbox('g33L', 'psi3_f3', 'y_F', '`⟨g₀, f₃⟩_ρ` (lemma box)')
g33Plo = ing('g33Plo', 'pair_f3', 'g0.0', PF['g0'][0], False, '`⟨g₀, f₃⟩_ρ` (`pair_f3.json g0` box), lower end')
g33Phi = ing('g33Phi', 'pair_f3', 'g0.1', PF['g0'][1], True, '`⟨g₀, f₃⟩_ρ` (`pair_f3.json g0` box), upper end')
# intersection (G0 §3 item 1)
glo = g33Plo if g33Plo.v >= g33L.lo.v else g33L.lo; ghi = g33Phi if g33Phi.v <= g33L.hi.v else g33L.hi
assert glo is g33Plo and ghi is g33Phi, 'intersection = pair box (expected)'
g33 = I(glo, ghi, 'g_g33', 'v.g33')
nf3 = ing('nf3', 'lyap_extra', 'nf3_hi', LX['nf3_hi'], True, '`‖f₃‖_ρ ≤ nf₃` (`lyap_extra.json nf3_hi`)')

# ---------------------------------------------------------------------------------------------- M1a: H by the block formula
det_a = i_mul(m00, m11, 'kDa'); det_b = i_sq(m01, 'kDb'); det = i_sub(det_a, det_b, 'kDet')
define(det, 'detM', '`det M = m₀₀m₁₁ − m₀₁²`')
idet = define(i_inv(det, 'kIdet'), 'idetM', '`(det M)⁻¹`')
Mi00 = i_mul(m11, idet, 'kMi00'); nm01 = i_neg(m01, 'kNm01'); Mi01 = i_mul(nm01, idet, 'kMi01'); Mi11 = i_mul(m00, idet, 'kMi11')
define(Mi00, 'Mi00', '`(M⁻¹)₀₀`'); define(Mi01, 'Mi01', '`(M⁻¹)₀₁ = (M⁻¹)₁₀`'); define(Mi11, 'Mi11', '`(M⁻¹)₁₁`')
Mc0 = i_add(i_mul(Mi00, cv0, 'kMc0a'), i_mul(Mi01, cv1, 'kMc0b'), 'kMc0')
Mc1 = i_add(i_mul(Mi01, cv0, 'kMc1a'), i_mul(Mi11, cv1, 'kMc1b'), 'kMc1')
rM0 = i_add(i_mul(r0, Mi00, 'krM0a'), i_mul(r1, Mi01, 'krM0b'), 'krM0')
rM1 = i_add(i_mul(r0, Mi01, 'krM1a'), i_mul(r1, Mi11, 'krM1b'), 'krM1')
for nd_, dn_ in ((Mc0, 'Mc0'), (Mc1, 'Mc1'), (rM0, 'rM0'), (rM1, 'rM1')):
    define(nd_, dn_, f'`{dn_}`')
s_ = i_sub(g33, i_add(i_mul(r0, Mc0, 'kS0'), i_mul(r1, Mc1, 'kS1'), 'kSr'), 'kS')
define(s_, 'schur', 'Schur complement `s = g₃₃ − r M⁻¹ c`')
is_ = define(i_inv(s_, 'kIs'), 'ischur', '`s⁻¹`')
# Ginv[a][b] = Mi_ab + Mc_a rM_b / s ; Ginv[a][2] = -Mc_a/s ; Ginv[2][b] = -rM_b/s ; Ginv[2][2] = 1/s ;  H = Ginv^T
Mi = [[Mi00, Mi01], [Mi01, Mi11]]; Mc = [Mc0, Mc1]; rM = [rM0, rM1]
McS = [define(i_mul(Mc[a], is_, f'kMcS{a}'), f'McS{a}', f'`Mc_{a}/s`') for a in range(2)]
dHM = [[define(i_mul(McS[j], rM[i], f'kdHM{i}{j}'), f'dHM{i}{j}', f'`H_{i}{j} − M⁻¹_{j}{i} = Mc_{j} rM_{i}/s`') for j in range(2)] for i in range(2)]          # Mc_j rM_i / s  = H_ij - Minv_ji
Hn = [[None] * 3 for _ in range(3)]
for i in range(2):
    for j in range(2):
        Hn[i][j] = i_add(Mi[j][i], dHM[i][j], f'kH{i}{j}')        # H_ij = Ginv_ji = Mi_ji + Mc_j rM_i / s
for j in range(2):
    Hn[j][2] = i_neg(i_mul(rM[j], is_, f'krMS{j}'), f'kH{j}2')    # H_j2 = Ginv_2j = -rM_j/s
    Hn[2][j] = i_neg(McS[j], f'kH2{j}')                          # H_2j = Ginv_j2 = -Mc_j/s
Hn[2][2] = is_
for i in range(3):
    for j in range(3):
        if not (i == 2 and j == 2):
            define(Hn[i][j], f'H{i}{j}', f'`H_{{{i}{j}}}` (block formula)')
Hm = [[i_mag(Hn[i][j], f'Hm{i}{j}', f'`|H_{{{i}{j}}}|`') for j in range(3)] for i in range(3)]
H_HI = [[(float(Hn[i][j].lo.v), float(Hn[i][j].hi.v)) for j in range(3)] for i in range(3)]

# ---------------------------------------------------------------------------------------------- G-b: projected Gram box (exact, as mod_replay.py)
sys.path.insert(0, G0 + 'tools')
from ivq import Iv as GIv, isum as gisum
GR = [[GIv(Dn(G8[i][j][0]), U(G8[i][j][1])) for j in range(8)] for i in range(8)]
GM = [[GR[6][6], GR[6][7]], [GR[7][6], GR[7][7]]]
gdet = GM[0][0] * GM[1][1] - GM[0][1] * GM[1][0]
GMi = [[GM[1][1] / gdet, -GM[0][1] / gdet], [-GM[1][0] / gdet, GM[0][0] / gdet]]
Gp = [[GR[a][b] - gisum(GR[a][6 + i] * GMi[i][j] * GR[6 + j][b] for i in range(2) for j in range(2)) for b in range(2)] for a in range(2)]
Gp01 = Gp[0][1].inter(Gp[1][0])
GB = J['g0_run1']['G_b_Ghat_pi']['box']
def gpb(name, iv, k, doc):
    llo = keep(name + 'lo', iv.lo, iv.lo, False); lhi = keep(name + 'hi', iv.hi, iv.hi, True)
    lo = R.add(name + 'lo', llo, doc + ', lower end (outward of the exact interval and of the gate float)', tag('g0_run1', f'G_b_Ghat_pi.box.{k}.0', GB[k][0], llo, 'down'))
    hi = R.add(name + 'hi', lhi, doc + ', upper end', tag('g0_run1', f'G_b_Ghat_pi.box.{k}.1', GB[k][1], lhi, 'up'))
    return I(lo, hi, 'p_' + name, 'v.' + name)
gp00 = gpb('gp00', Gp[0][0], 0, 'projected Gram `Ĝ_π[0,0]` box (G-b)'); gp01 = gpb('gp01', Gp01, 1, 'projected Gram `Ĝ_π[0,1]` box (G-b)')
gp11 = gpb('gp11', Gp[1][1], 2, 'projected Gram `Ĝ_π[1,1]` box (G-b)')
GPB = [[gp00, gp01], [gp01, gp11]]

# ---------------------------------------------------------------------------------------------- leads
EPS1 = C2('EPS1')
def qform(h0, h1, G, name):
    t0 = i_mul(G[0][0], i_sq(h0, name + 'a'), name + 'b')
    t1 = i_mul(G[0][1], i_mul(h0, h1, name + 'c'), name + 'd')
    t2 = i_mul(G[1][1], i_sq(h1, name + 'e'), name + 'f')
    return i_add(i_add(t0, i_add(t1, t1, name + 'g'), name + 'h'), t2, name + 'v')
leadS = []; lead = []; QV = []
for i in range(3):
    v = qform(Hn[i][0], Hn[i][1], GPB, f'kL{i}'); QV.append(v)
    s = s_sqrt(v.hi, f'leadS{i}', f'`(h_{i}ᵀ G′ h_{i})^{{1/2}}` (lead, `j = 1, 2` part)')
    leadS.append(s)
    lead.append(s_up(f'lead{i}', s + Hm[i][2] * EPS1, f'`lead_{i} = (h_iᵀG′h_i)^{{1/2}} + |H_{{{i}2}}|ε₁`'))
# vector lead (a,b): S2 = C G' C^T, C = [[H00, H01], [H10, H11]]
S2 = {}
for (a, b) in ((0, 0), (0, 1), (1, 1)):
    terms = []
    for k in range(2):
        for l in range(2):
            terms.append(i_mul(i_mul(Hn[a][k], GPB[k][l], f'kV{a}{b}{k}{l}a'), Hn[b][l], f'kV{a}{b}{k}{l}b'))
    t = terms[0]
    for n_, u in enumerate(terms[1:]):
        t = i_add(t, u, f'kV{a}{b}s{n_}')
    S2[(a, b)] = t
def lam2(p_hi, q_mag, r_hi, name, doc):
    """λ_max upper bound Λ of a symmetric 2x2 with p ≤ p_hi, r ≤ r_hi, |q| ≤ q_mag: Λ ≥ p_hi, Λ ≥ r_hi, (Λ−p_hi)(Λ−r_hi) ≥ q_mag²."""
    p, q, r = p_hi.v, q_mag.v, r_hi.v
    lam = (p + r) / 2 + Fr(math.isqrt(int(((p - r) ** 2 / 4 + q * q) * 10 ** 60)) + 1, 10 ** 30)
    while (lam - p) * (lam - r) < q * q:
        lam += Fr(1, 10 ** 30)
    L = der(name, lam, True, doc)
    F.le(name + '_p', p_hi, L); F.le(name + '_r', r_hi, L); F.le(name + '_q', q_mag * q_mag, (L - p_hi) * (L - r_hi))
    return L
S2q = i_mag(S2[(0, 1)], 'S2m01', '`|(C G′ Cᵀ)_{01}|`')
Lv = lam2(S2[(0, 0)].hi, S2q, S2[(1, 1)].hi, 'lamV', '`λ_max(C G′ Cᵀ)` (vector lead)')
LvS = s_sqrt(Lv, 'lamVS', '`λ_max^{1/2}`')
H3n = s_sqrt(Hm[0][2] * Hm[0][2] + Hm[1][2] * Hm[1][2], 'H3n', '`(H₀₂² + H₁₂²)^{1/2}`')
leadV = s_up('leadV', LvS + H3n * EPS1, '`lead_(a,b)` (vector lead)')

# ---------------------------------------------------------------------------------------------- forcing (Gram of f1, f2, f3)
nf3sq = s_up('nf3sq', nf3 * nf3, '`nf₃²`')
f33 = I(R.add('zero', 0, 'the literal `0`'), nf3sq, 'g_f33', 'v.f33')
GF = [[m00, m01, cv0], [m01, m11, cv1], [cv0, cv1, f33]]
cF = []; FV = []
for i in range(3):
    terms = []
    for a in range(3):
        for b in range(3):
            if a == b:
                terms.append(i_mul(GF[a][a], i_sq(Hn[i][a], f'kF{i}{a}{a}a'), f'kF{i}{a}{a}b'))
            elif a < b:
                tt = i_mul(GF[a][b], i_mul(Hn[i][a], Hn[i][b], f'kF{i}{a}{b}a'), f'kF{i}{a}{b}b')
                terms.append(i_add(tt, tt, f'kF{i}{a}{b}c'))
    t = terms[0]
    for n_, u in enumerate(terms[1:]):
        t = i_add(t, u, f'kF{i}s{n_}')
    FV.append(t)
    cF.append(s_sqrt(t.hi, f'cF{i}', f'`c_F,{i} ≥ ‖Σ_j H_{{{i}j}} f_j‖_ρ`'))

# ---------------------------------------------------------------------------------------------- E matrix, Neumann
def li(name, key, doc):
    return ing(name, 'lem_int', key, LI[key], True, doc)
nfc = [s_sqrt(m00.hi, 'nfc0', '`‖f₁‖_ρ`'), s_sqrt(m11.hi, 'nfc1', '`‖f₂‖_ρ`'), nf3]
H2N = C2('NH2R')
Ea = [[li(f'e1_{j}', f'e1_{j + 1}', f'α-part `|⟨χA₁(u₀), f_{j + 1}⟩| ≤ e1·|α|`') for j in range(3)],
      [li(f'e2_{j}', f'e2_{j + 1}', f'α-part `|⟨χB₁(u₀), f_{j + 1}⟩| ≤ e2·|α|`') for j in range(3)],
      [s_up(f'e3_{j}', 2 * H2N * nfc[j], f'`2‖χĥ₂‖‖f_{j + 1}‖`') for j in range(3)]]
Ew1 = [[li(f'Pq1_{j}', f'Pq1_{j + 1}', f'`‖q f_{j + 1}/α_g‖` (core)') for j in range(3)], [li(f'Pc1_{j}', f'Pc1_{j + 1}', f'`‖cos θ f_{j + 1}/α_g‖` (core)') for j in range(3)]]
Ew2 = [[li(f'Pq0_{j}', f'Pq0_{j + 1}', f'`‖q f k u₀′/(α α_g²)‖` (core)') for j in range(3)], [li(f'Pc0_{j}', f'Pc0_{j + 1}', f'`‖cos θ f k u₀′/(α α_g²)‖` (core)') for j in range(3)]]
Es1 = [[li(f'ISq_{j}', f'ISq_{j + 1}', f'strip `∫ρ|f_{j + 1} q|/α_g`') for j in range(3)], [li(f'ISc_{j}', f'ISc_{j + 1}', f'strip `∫ρ|f_{j + 1} cos θ|/α_g`') for j in range(3)]]
Es0 = [[li(f'ISqk_{j}', f'ISqk_{j + 1}', f'strip `∫ρ|f q k u₀′|/(α α_g²)`') for j in range(3)], [li(f'ISck_{j}', f'ISck_{j + 1}', f'strip `∫ρ|f cos θ k u₀′|/(α α_g²)`') for j in range(3)]]
ZERO = X(0, '0')
AL = Fr('5e-4'); WMAX = Fr('1e-3'); AMAX = Fr('1e-3'); SREF = Fr('0.02'); ETA = Fr('0.02'); AM = Fr('2.5e-4')
def Nm_of(Em, tagn):
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for k in range(3):
            if k == 2 and Em is not Ea:
                out[i][k] = ZERO
                continue
            out[i][k] = s_up(f'N{tagn}_{i}{k}', xsum(Hm[i][j] * Em[k][j] for j in range(3)), f'`Σ_j |H_{{{i}j}}| E{tagn}_{{{k}j}}`')
    return out
N0 = Nm_of(Ea, 'a'); N1 = Nm_of(Ew1, 'w'); N2 = Nm_of(Ew2, 'v'); N3 = Nm_of(Es1, 's'); N4 = Nm_of(Es0, 'k')
d_chain = [Fr(x) for x in J['final']['neumann']['d']]
d = [R.add(f'd{k}', dec_str_fix, f'Neumann weight `d_{k}` (Lean choice: the chain float, as a decimal)') for k, dec_str_fix in
     enumerate([Fr(dec_str(Fr(float(x)).limit_denominator(10 ** 18))) if False else cpu(x) for x in d_chain])]
Nref = [[N0[i][k] * AL + N1[i][k] * WMAX + N2[i][k] * (AL * AMAX) + N3[i][k] * SREF + N4[i][k] * (AL * SREF) for k in range(3)] for i in range(3)]
nu_v = max(sum(Nref[i][k].v * d[k].v for k in range(3)) / d[i].v for i in range(3))
nu = der('nu', nu_v, True, 'Neumann ratio `ν`')
for i in range(3):
    F.le(f'nu_{i}', xsum(Nref[i][k] * d[k] for k in range(3)), nu * d[i])
F.le('nu_lt', nu, 1, strict=True)
for k in range(3):
    F.le(f'd_pos{k}', 0, d[k], strict=True)
fac = der('fac', 1 / (1 - nu.v), True, '`1/(1 − ν)`')
F.le('fac_ub', 1, fac * (1 - nu))
nvec = {}
for tg, Nm in (('0', N0), ('1', N1), ('2', N2), ('3', N3), ('4', N4)):
    nvec[tg] = [s_up(f'n{tg}_{i}', xsum(Nm[i][k] * d[k] for k in range(3)), f'`n{tg}_{i} = Σ_k N{tg}_{{{i}k}} d_k`') for i in range(3)]

# ---------------------------------------------------------------------------------------------- NlPair data (G-g): the chain's literals
RN = J['run_n8']; comps = ['a', 'b', 'beta']; KEYS = ('00', '01', '11', '02', '12', '22')
mI = [ing(f'mI{i}', 'run_n8', f'm_i.{c}', RN['m_i'][c], True, f'NlPair: `α`-linear coefficient `m_{c}`') for i, c in enumerate(comps)]
offab = ing('offab', 'run_n8', 'offdiag_ab', RN['offdiag_ab'], True, 'NlPair: off-diagonal Gram entry of the `α`-linear (a, b) test pair')
gam = [{k: ing(f'gq{i}_{k}', 'run_n8', f'core.{c}.gam.{k}', RN['core'][c]['gam'][k], True, f'NlPair: quadratic coefficient `γ^{c}_{k}`') for k in KEYS} for i, c in enumerate(comps)]
MM = [[ing(f'Mc{i}_{m}', 'run_n8', f'core.{c}.M{m}', RN['core'][c][f'M{m}'], True, f'NlPair: cubic remainder `M{m}^{c}`') for m in (1, 2, 3)] for i, c in enumerate(comps)]
def Jform(i):
    M1_, M2_, M3_ = MM[i]
    Cc = {'00': M3_ / 3, '01': 2 * M3_ / 3, '11': M3_ / 3, '02': M2_, '12': M2_, '22': 2 * M1_}
    return {k: gam[i][k] + ETA * Cc[k] for k in KEYS}
JF = [Jform(i) for i in range(3)]
MULT = {'00': 1, '01': 2, '11': 1, '02': 2, '12': 2, '22': 1}
IDX = {'00': (0, 0), '01': (0, 1), '11': (1, 1), '02': (0, 2), '12': (1, 2), '22': (2, 2)}


def copos(Jd, q, name, doc, dry=False):
    """certificate of  Σ J_kl N_k N_l ≤ q (N₀+N₁+N₂)²  on N ≥ 0:  A = q·11ᵀ − sym(J) = L D Lᵀ + R, D ≥ 0, R ≥ 0 entrywise.
    l, d rational (short decimals); facts: d_k ≥ 0, R_kl(C) ≥ 0."""
    import numpy as np
    A = {}
    for k in KEYS:
        a, b = IDX[k]
        A[(a, b)] = q - (Jd[k] if a == b else Jd[k] / 2)
    Af = np.array([[float(A[(min(a, b), max(a, b))].v) for b in range(3)] for a in range(3)])
    # choose nonneg part: keep negative off-diagonals in the PSD part, move positive off-diagonals as far as needed
    best = None
    for t in [x / 20 for x in range(21)]:
        P = Af.copy()
        for a in range(3):
            for b in range(3):
                if a != b and P[a, b] > 0:
                    P[a, b] *= t
        ev = np.linalg.eigvalsh(P)
        if best is None or ev[0] > best[0]:
            best = (ev[0], t, P)
    if best[0] <= 0:
        if dry:
            return False
        raise AssertionError((name, best[0]))
    P = best[2]
    # T = P with off-diagonals lowered by 1e-9 relative and the diagonal lowered by half the least eigenvalue
    dl_ = float(0.5 * best[0])
    from modm_dsl import dec_round
    Tq = {}
    for a in range(3):
        for b in range(a, 3):
            base = Fr(repr(float(P[a, b])))
            if a == b:
                base = base - Fr(repr(dl_))
            else:
                base = base - abs(base) * Fr(1, 10 ** 9) - Fr(1, 10 ** 40)
            Tq[(a, b)] = dec_round(base, 17, False)
    d0 = Tq[(0, 0)]
    l10 = dec_round(Tq[(0, 1)] / d0, 15, False); l20 = dec_round(Tq[(0, 2)] / d0, 15, False)
    d1 = Tq[(1, 1)] - d0 * l10 ** 2
    l21 = dec_round((Tq[(1, 2)] - d0 * l10 * l20) / d1, 15, False)
    d2 = Tq[(2, 2)] - d0 * l20 ** 2 - d1 * l21 ** 2
    dd = [d0, d1, d2]; ll = [l10, l20, l21]
    if dry:
        LDLv = {(0, 0): d0, (0, 1): d0 * l10, (0, 2): d0 * l20, (1, 1): d0 * l10 * l10 + d1, (1, 2): d0 * l10 * l20 + d1 * l21,
                (2, 2): d0 * l20 * l20 + d1 * l21 * l21 + d2}
        return min(dd) >= 0 and all(LDLv[k] <= A[k].v for k in LDLv)
    Dx = [R.add(f'{name}_d{k}', cpd(dd[k]), f'{doc}: LDLᵀ weight `d{k}`') for k in range(3)]
    Lx = [R.add(f'{name}_l{k}', ll[k], f'{doc}: LDLᵀ entry `l{k}`') for k in range(3)]
    l10x, l20x, l21x = Lx; d0x, d1x, d2x = Dx
    LDL = {(0, 0): d0x, (0, 1): d0x * l10x, (0, 2): d0x * l20x, (1, 1): d0x * l10x * l10x + d1x,
           (1, 2): d0x * l10x * l20x + d1x * l21x, (2, 2): d0x * l20x * l20x + d1x * l21x * l21x + d2x}
    for k in range(3):
        F.le(f'{name}_dn{k}', 0, Dx[k])
    for k in KEYS:
        a, b = IDX[k]
        F.le(f'{name}_r{k}', LDL[(a, b)], A[(a, b)])
    return True


# q_joint (intermediate, component forms without feedback): J_i(N) <= q_i Q
qj = [ing(f'qj{i}', 'final', f'final.core.{c}.q_ibp_joint', J['final']['final']['core'][c]['q_ibp_joint'], True,
          f'`q^{c}_joint`: `J_{c}(N) ≤ q (A + W₁ + B)²` (copositivity, `ModArith`)') for i, c in enumerate(comps)]
for i in range(3):
    copos(JF[i], qj[i], f'cpJ{i}', f'copositivity of `q_joint·Q − J_{i}`')

# taus
tA0 = der('tauA0', max(lead[k].v / d[k].v for k in range(3)), True, '`τ_A0 ≥ lead_k/d_k`')
tA1 = der('tauA1', max(mI[k].v / d[k].v for k in range(3)), True, '`τ_A1 ≥ m_k/d_k`')
tQ = der('tauQ', max(qj[k].v / d[k].v for k in range(3)), True, '`τ_Q ≥ q_k/d_k`')
tP = der('tauP', max(cF[k].v / d[k].v for k in range(3)), True, '`τ_P ≥ c_F,k/d_k`')
for k in range(3):
    F.le(f'tauA0_{k}', lead[k], tA0 * d[k]); F.le(f'tauA1_{k}', mI[k], tA1 * d[k])
    F.le(f'tauQ_{k}', qj[k], tQ * d[k]); F.le(f'tauP_{k}', cF[k], tP * d[k])
tA = tA0 + tA1 * AL
n0, n1, n2, n3, n4 = (nvec[t] for t in '01234')
gamF = [s_up(f'gam{i}', (n0[i] * AL + n1[i] * WMAX + n2[i] * (AL * AMAX) + n3[i] * SREF + n4[i] * (AL * SREF)) * fac,
              f'feedback factor `γ_{i} = (α n0 + W n1 + αA n2 + S n3 + αS n4)/(1 − ν)`') for i in range(3)]
dm = [s_up(f'dm{i}', (n0[i] * tA0 + n0[i] * tA1 * AL) * fac, f'`dm_{i}` (α A feedback)') for i in range(3)]
dl = [s_up(f'dlead{i}', (n3[i] + n4[i] * AL) * SREF * tA * fac, f'`dlead_{i}` (strip × A feedback, uses τ_A0 + τ_A1 α)') for i in range(3)]
cPhi = [s_up(f'cPhi{i}', cF[i] + gamF[i] * tP, f'`c_Φ,{i} = c_F + γ τ_P`') for i in range(3)]
# total quadratic forms with feedback
JT = []
for i in range(3):
    Jt = dict(JF[i])
    Jt['01'] = Jt['01'] + n1[i] * tA * fac
    Jt['00'] = Jt['00'] + n2[i] * AL * tA * fac
    for k in KEYS:
        Jt[k] = Jt[k] + MULT[k] * (gamF[i] * tQ)
    JT.append(Jt)
# EIC nodes (β)
F.le('BETA0_ub', lead[2], CE('BETA0')); F.le('BETA0d_ub', dl[2], CE('BETA0_dlead'))
F.le('BETA1_ub', mI[2] + dm[2], CE('BETA1')); F.le('BETAF_ub', cPhi[2], CE('BETAF'))
copos(JT[2], CE('QB'), 'cpQB', 'copositivity of `Q_B·Q − J^T_β`')
# (a, b)
F.le('CAB0_ub', leadV, CE('CAB0'))
dlv = s_sqrt(dl[0] * dl[0] + dl[1] * dl[1], 'dleadV', '`(dlead_a² + dlead_b²)^{1/2}`'); F.le('CAB0d_ub', dlv, CE('CAB0_dlead'))
Lm = lam2(mI[0] * mI[0], offab, mI[1] * mI[1], 'lamM', '`λ_max` of the α-linear (a, b) Gram'); mab = s_sqrt(Lm, 'mab', '`m_ab`')
dmv = s_sqrt(dm[0] * dm[0] + dm[1] * dm[1], 'dmV', '`(dm_a² + dm_b²)^{1/2}`'); F.le('MAB_ub', mab + dmv, CE('MAB'))
cPv = s_sqrt(cPhi[0] * cPhi[0] + cPhi[1] * cPhi[1], 'cPhiV', '`(c_Φ,a² + c_Φ,b²)^{1/2}`'); F.le('PHIAB_ub', cPv, CE('PHIAB'))
# QAB: componentwise copositivity (q^T_a, q^T_b) and Minkowski: |(J^T_a, J^T_b)| <= (q_a^2 + q_b^2)^{1/2} Q
def copos_min(Jd):
    lo_, hi_ = Fr(0), Fr(400)
    for _ in range(50):
        mid_ = (lo_ + hi_) / 2
        if copos(Jd, X(mid_, '?'), 'tmp', '', dry=True):
            hi_ = mid_
        else:
            lo_ = mid_
    return cpu(hi_ * (1 + Fr(1, 10 ** 9)))
qT = []
for i in range(2):
    qv = copos_min(JT[i])
    qT.append(der(f'qT{i}', qv, True, f'`q^T_{i}`: `J^T_{i}(N) ≤ q^T_{i} (A + W₁ + B)²` (copositivity, LDLᵀ certificate)'))
    copos(JT[i], qT[i], f'cpT{i}', f'copositivity of `q^T_{i}·Q − J^T_{i}`')
qTv = s_sqrt(qT[0] * qT[0] + qT[1] * qT[1], 'qTV', '`(q^T_a² + q^T_b²)^{1/2}`'); F.le('QAB_ub', qTv, CE('QAB'))

# ---------------------------------------------------------------------------------------------- strip forms (R-2 and U-3)
Mst = J['mod_ibp']['alpha_max_5e-4']['strip']; assert J['mod_ibp']['alpha_max_5e-4']['eta'] == 0.02
MSRC = 'mod_ibp'
sg = [{k: ing(f'sg{i}_{k}', MSRC, f'alpha_max_5e-4.strip.{c}.quad_gamma_L1.{k}', Mst[c]['quad_gamma_L1'][k], True, f'NlPair strip: `γS^{c}_{k}`') for k in KEYS} for i, c in enumerate(comps)]
sM = [[ing(f'sM{i}_{m}', MSRC, f'alpha_max_5e-4.strip.{c}.cubic_M{m}_L1', Mst[c][f'cubic_M{m}_L1'], True, f'NlPair strip: `M{m}S^{c}`') for m in (1, 2, 3)] for i, c in enumerate(comps)]
sl = [ing(f'sl{i}', MSRC, f'alpha_max_5e-4.strip.{c}.linear_alpha_S0', Mst[c]['linear_alpha_S0'], True, f'NlPair strip: `α`-linear `S₀` coefficient `{c}`') for i, c in enumerate(comps)]
KAPold = [[li(f'kap{j}_{r}', f'kappa_{j + 1}.{r}', f'strip commutator `κ_{{{j + 1},{r}}} = ∫_strip ρ|f_{j + 1}||c_{r}|`') if False else
           ing(f'kap{j}_{r}', 'lem_int', f'kappa_{j + 1}.{r}', LI[f'kappa_{j + 1}'][r], True, f'strip commutator `κ_{{{j + 1},{r}}} = ∫_strip ρ|f_{j + 1}||c_{r}|` (U-3)') for r in range(4)] for j in range(3)]
KR2 = J['r2']['kappa_new']
KAPr2 = [[KAPold[j][0], KAPold[j][1], ing(f'kapR{j}_2', 'r2', f'kappa_new.{j + 1}.2', KR2[str(j + 1)][2], True,
                                          f'R-2 strip commutator `κ′_{{{j + 1},2}}` (one integration by parts; `κ′_{{j,3}} = 0`)'), ZERO] for j in range(3)]
def nlS(i):
    """the linearised NlPair strip coefficients of S0, S1, S2 (S_r <= SREF), as expressions in the NlPair fields."""
    M1_, M2_, M3_ = sM[i]; g = sg[i]
    cub01 = ETA * (2 * SREF * M3_ / 3 + SREF * M2_)
    return [SREF * (g['00'] + g['01'] + g['02']) + cub01, SREF * (g['11'] + g['12']) + cub01, SREF * g['22'] + 2 * ETA * SREF * M1_]
def strip_forms(KAP, tg):
    kapH = [[(xsum(Hm[i][j] * KAP[j][r] for j in range(3)) if not (r == 3 and KAP is KAPr2) else ZERO) for r in range(4)] for i in range(3)]
    cst = [[kapH[i][r] + (nlS(i)[r] if r < 3 else ZERO) for r in range(4)] for i in range(3)]
    cstF = [[s_up(f'cst{tg}{i}_{r}', cst[i][r], f'strip coefficient `{tg}` comp {i}, sup {r}') if not (r == 3 and KAP is KAPr2) else ZERO for r in range(4)] for i in range(3)]
    tS = []
    for r in range(4):
        if r == 3 and KAP is KAPr2:
            tS.append(ZERO); continue
        t = der(f'tauS{tg}{r}', max(cstF[k][r].v / d[k].v for k in range(3)), True, f'`τ_S,{r}` ({tg})')
        for k in range(3):
            F.le(f'tauS{tg}{r}_{k}', cstF[k][r], t * d[k])
        tS.append(t)
    tL = der(f'tauL{tg}', max(sl[k].v / d[k].v for k in range(3)), True, f'`τ_L` ({tg})')
    for k in range(3):
        F.le(f'tauL{tg}_{k}', sl[k], tL * d[k])
    fb = [[(cstF[i][r] + gamF[i] * tS[r]) for r in range(4)] for i in range(3)]
    fbl = [sl[i] + gamF[i] * tL for i in range(3)]
    return fb, fbl
fbR, fblR = strip_forms(KAPr2, 'R')
SBR2 = R.add('stripBR2', TAB['strip'], '`STRIP_BETA_R2` (copy of `Cells.strip`)',
             tag('r2', 'STRIP_BETA_R2', J['r2']['STRIP_BETA_R2'], TAB['strip'], 'up'))
SABR2 = R.add('stripABR2', OLDC['stripABR2'], '`STRIP_AB_R2` (new literal, `r2_strip_ibp.json`)',
              tag('r2', 'STRIP_AB_R2', J['r2']['STRIP_AB_R2'], OLDC['stripABR2'], 'up'))
F.le('stripBR2_ub', SREF * (fbR[2][0] + fbR[2][1] + fbR[2][2]) + AL * SREF * fblR[2], SBR2)
abR = [s_sqrt(fbR[0][r] * fbR[0][r] + fbR[1][r] * fbR[1][r], f'abR{r}', f'`|(fb_a, fb_b)|` R-2, sup {r}') for r in range(3)]
ablR = s_sqrt(fblR[0] * fblR[0] + fblR[1] * fblR[1], 'ablR', '`|(fbl_a, fbl_b)|` R-2')
F.le('stripABR2_ub', SREF * (abR[0] + abR[1] + abR[2]) + AL * SREF * ablR, SABR2)
fbU, fblU = strip_forms(KAPold, 'U')
for r in range(4):
    F.le(f'SFb{r}_ub', fbU[2][r], CE(f'SF_beta_{r}'))
    abU = s_sqrt(fbU[0][r] * fbU[0][r] + fbU[1][r] * fbU[1][r], f'abU{r}', f'`|(fb_a, fb_b)|` U-3, sup {r}')
    F.le(f'SFab{r}_ub', abU, CE(f'SF_ab_{r}'))
F.le('SFbal_ub', fblU[2], CE('SF_beta_al'))
ablU = s_sqrt(fblU[0] * fblU[0] + fblU[1] * fblU[1], 'ablU', '`|(fbl_a, fbl_b)|` U-3'); F.le('SFabal_ub', ablU, CE('SF_ab_al'))

# ---------------------------------------------------------------------------------------------- E0 composites (E02C)
lc = J['e0_lemma']; BL = J['bloop']
n3p = R.add('N3Pi', keep('N3Pi', None, Fr(lc['n3_proj']['n3_123_intersectedG33']), True), '`n₃,₁₂₃` with the intersected `G₃₃` (`N3Pi`, G0 §3 item 2)',
            tag('e0_lemma', 'n3_proj.n3_123_intersectedG33', lc['n3_proj']['n3_123_intersectedG33'], keep('N3Pi', None, Fr(lc['n3_proj']['n3_123_intersectedG33']), True), 'up'))
gAb = I(ing('gAlo', 'pair_f3', 'gA.0', PF['gA'][0], False, '`⟨g_A, f₃⟩_ρ` box, lower'), ing('gAhi', 'pair_f3', 'gA.1', PF['gA'][1], True, '`⟨g_A, f₃⟩_ρ` box, upper'), 'g_gA', 'v.gA')
gBb = I(ing('gBlo', 'pair_f3', 'gB.0', PF['gB'][0], False, '`⟨g_B, f₃⟩_ρ` box, lower'), ing('gBhi', 'pair_f3', 'gB.1', PF['gB'][1], True, '`⟨g_B, f₃⟩_ρ` box, upper'), 'g_gB', 'v.gB')
e13m = i_mag(gAb, 'e13m', '`|⟨g_A, f₃⟩|`'); e23m = i_mag(gBb, 'e23m', '`|⟨g_B, f₃⟩|`')
r1b = ing('rA1', 'bloop', 'alpha2_remainders.r1', BL['alpha2_remainders']['r1'], True, '`α²` remainder `r₁` (`bloop.json`)')
r2b = ing('rA2', 'bloop', 'alpha2_remainders.r2', BL['alpha2_remainders']['r2'], True, '`α²` remainder `r₂`')
h2chi = ing('h2chi', 'pair_f3', 'h2c.1', PF['h2c'][1], True, '`⟨χĥ₂, f₃⟩_ρ` box, upper')
Qfull = ing('Qfull', 'bloop', 'Qfull_f123perp.abs_upper', BL['Qfull_f123perp']['abs_upper'], True, '`Q_full` form sup (G-d, gate sign form)')
c13lo = ing('c13lo', 'bloop', 'H33*e13.0', BL['H33*e13'][0], False, '`Q_full` coefficient box: `c₁₃ = H₃₃⟨g_A, f₃⟩`, lower')
c13hi = ing('c13hi', 'bloop', 'H33*e13.1', BL['H33*e13'][1], True, '`c₁₃` box, upper')
c23lo = ing('c23lo', 'bloop', 'H33*e23.0', BL['H33*e23'][0], False, '`c₂₃ = −H₃₃⟨g_B, f₃⟩` box, lower')
c23hi = ing('c23hi', 'bloop', 'H33*e23.1', BL['H33*e23'][1], True, '`c₂₃` box, upper')
h33 = is_.hi
en = s_sqrt(e13m * e13m + e23m * e23m, 'en', '`(e₁₃² + e₂₃²)^{1/2}`'); rn = s_sqrt(r1b * r1b + r2b * r2b, 'rn', '`(r₁² + r₂²)^{1/2}`')
E33a = 2 * h2chi
F.le('H33_ub', h33, C2('H33')); F.le('OFFD_ub', leadS[2], C2('OFFD'))
F.le('LOOPC_ub', n3p * h33 * (en + AM * rn), C2('LOOPC'))
F.le('HOB_ub', 2 * H2N + n3p * h33 * E33a, C2('HOB'))
sAB0 = s_sqrt(Ea[0][0] * Ea[0][0] + Ea[1][0] * Ea[1][0], 'sAB0', '`(e1₁² + e2₁²)^{1/2}`'); sAB1 = s_sqrt(Ea[0][1] * Ea[0][1] + Ea[1][1] * Ea[1][1], 'sAB1', '`(e1₂² + e2₂²)^{1/2}`')
F.le('H12AB_ub', n3p * (Hm[2][0] * sAB0 + Hm[2][1] * sAB1), C2('H12AB'))
F.le('H12B_ub', n3p * (Hm[2][0] * Ea[2][0] + Hm[2][1] * Ea[2][1]), C2('H12B'))
L_, HOB_, H12AB_, H12B_ = C2('LOOPC'), C2('HOB'), C2('H12AB'), C2('H12B')
fparts = (1 + n3p * CE('BETAF')) + CE('PHIAB') * C2('GABN') * AM + 2 * AM * H2N * CE('BETAF') + AM * L_ * CE('PHIAB') \
    + AM * n3p * h33 * E33a * CE('BETAF') + AM * (H12AB_ * CE('PHIAB') + H12B_ * CE('BETAF')) + AM * AM * (C2('RA2') + C2('RB2')) * CE('PHIAB')
F.le('FNEED_ub', fparts, C2('FNEED'))
# Qfull coefficient-box excess (G0 §4): true c13 = H33 <gA,f3>, c23 = -H33 <gB,f3>
c13t = i_mul(is_, gAb, 'kQ13'); c23t = i_mul(is_, i_neg(gBb, 'kQnB'), 'kQ23')
ex13 = der('ex13', max(Fr(0), c13lo.v - c13t.lo.v, c13t.hi.v - c13hi.v), True, 'excess of the true `c₁₃` over the `Q_full` box')
ex23 = der('ex23', max(Fr(0), c23lo.v - c23t.lo.v, c23t.hi.v - c23hi.v), True, 'excess of the true `c₂₃` over the `Q_full` box')
for nm_, ex_, cl_, ch_, ct_ in (('ex13', ex13, c13lo, c13hi, c13t), ('ex23', ex23, c23lo, c23hi, c23t)):
    F.le(nm_ + '_n', 0, ex_); F.le(nm_ + '_l', cl_ - ex_, ct_.lo); F.le(nm_ + '_u', ct_.hi, ch_ + ex_)
# Ylead = lambda_max(Mi^T G' Mi)^{1/2}
Sy = {}
for (a, b) in ((0, 0), (0, 1), (1, 1)):
    terms = [i_mul(i_mul(Mi[k][a], GPB[k][l], f'kY{a}{b}{k}{l}a'), Mi[l][b], f'kY{a}{b}{k}{l}b') for k in range(2) for l in range(2)]
    t = terms[0]
    for n_, u in enumerate(terms[1:]):
        t = i_add(t, u, f'kY{a}{b}s{n_}')
    Sy[(a, b)] = t
Syq = i_mag(Sy[(0, 1)], 'Sym01', '`|(Mᵀ⁻¹G′M⁻¹)_{01}|`')
LY_ = lam2(Sy[(0, 0)].hi, Syq, Sy[(1, 1)].hi, 'lamY', '`λ_max(M⁻ᵀG′M⁻¹)`'); Ylead = s_sqrt(LY_, 'Ylead', '`Y_lead`')
exn = s_sqrt(ex13 * ex13 + ex23 * ex23, 'exn', '`(ex₁₃² + ex₂₃²)^{1/2}`')
BETA0p = CE('BETA0') + CE('BETA0_dlead')
c0n = s_up('Nc0', Qfull + n3p * mI[2] + 2 * H2N * BETA0p + n3p * h33 * E33a * BETA0p + C2('C_DR_CORE')
           + (C2('DAB') + CE('CAB0_dlead')) * (C2('GABN') + L_), '`N(α) = c₀ + c₁α + c₂α²`: `c₀`')
c1n = s_up('Nc1', h33 * (r1b * lead[0] + r2b * lead[1]) * n3p + CE('MAB') * C2('GABN') + h33 * en * CE('MAB') * n3p + exn * Ylead * n3p / AM,
           '`c₁` (incl. the `Q_full` coefficient-box term `|Δc|·Y_lead·n₃,₁₂₃`, an `|α|A²` term)')
c2n = s_up('Nc2', h33 * rn * CE('MAB') * n3p, '`c₂`')
F.le('Nc1_n', 0, c1n); F.le('Nc2_n', 0, c2n)
F.le('NEEDE_ub', c0n + c1n * AM + c2n * AM * AM, C2('NEEDE'))
F.le('PI3T_ub', n3p * (C2('OFFD') + CE('BETA0_dlead')) + h33 * (EPS1 * C2('N3E2') + C2('XU3')) / 2, C2('PI3T'))
# DAB with the exact cancellation H_ij - Minv_ji = Mc_j rM_i / s
cj = [s_sqrt(gp00.hi, 'cj0', '`(G′₀₀)^{1/2}`'), s_sqrt(gp11.hi, 'cj1', '`(G′₁₁)^{1/2}`')]
dHMm = [[i_mag(dHM[i][j], f'dHMm{i}{j}', f'`|H_{{{i}{j}}} − M⁻¹_{{{j}{i}}}|`') for j in range(2)] for i in range(2)]
dlD = [dHMm[i][0] * cj[0] + dHMm[i][1] * cj[1] + Hm[i][2] * EPS1 for i in range(2)]
dabv = s_sqrt(dlD[0] * dlD[0] + dlD[1] * dlD[1], 'dabV', '`(dl₀² + dl₁²)^{1/2}`'); F.le('DAB_ub', dabv, C2('DAB'))
# M5: (A + W1 + B)^2 <= qblSup Λ via AM-GM at λ = 58
QBLS = R.add('qblSup', TAB['qblSup'], '`qblSup` (copy of `Cells.qblSup`)')
lamq = Fr(58); epsq = Fr(1, 100000)
pq = 1 + lamq / 2 + CE('c1') / (2 * lamq); rq_ = 1 + 1 / (2 * lamq)
F.le('qbl_ub', pq * pq + rq_ * rq_ / epsq, QBLS)

# nonnegativity facts of the scalar data used by the assembly (Assemble.lean)
NNPAT = re.compile(r'^(N[awvsk]_\d\d|gq\d_\d\d|Mc\d_\d|offab|lamV|lamM|lamY|n\d_\d|tauA0|tauA1|tauQ|tauP|tauS[UR]\d|tauL[UR]|fac|gam\d|dm\d|dlead\d|cst[UR]\d_\d|mI\d|cF\d|lead\d|sl\d|qj\d|qT\d|cPhi\d|e[123]_\d|Pq[01]_\d|Pc[01]_\d|ISq_\d|ISc_\d|ISqk_\d|ISck_\d|kap\d_\d|kapR\d_2|Hm\d\d|d\d|nu|leadS\d)$')
for (n_, v_, doc_, tg_) in list(R.fields):
    if NNPAT.match(n_):
        assert v_ >= 0, n_
        F.le(n_ + '_nn', 0, X(v_, f'C.{n_}'))
# signs of the shared EIC constants used by the monotonicity steps of the exports; C.zero <= 0
for nm_ in ('SF_beta_0', 'SF_beta_1', 'SF_beta_2', 'SF_beta_3', 'SF_beta_al', 'SF_ab_0', 'SF_ab_1', 'SF_ab_2', 'SF_ab_3', 'SF_ab_al',
            'BETAF', 'PHIAB', 'QB', 'QAB', 'BETA0', 'BETA0_dlead', 'BETA1', 'CAB0', 'CAB0_dlead', 'MAB', 'c1', 'FN0', 'FN1', 'C3'):
    F.le(f'CE_{nm_}_nn', 0, CE(nm_))
F.le('zero_le', R.byname and X(R.byname['zero'], 'C.zero'), 0)
# ---------------------------------------------------------------------------------------------- report
names_main = [n for n in F.names if n.endswith('_ub') and not re.match(r'^(k|N[awvsk]_|n\d_|lead\d|leadV|nf3sq|e3_|dm\d|dlead\d|cPhi\d|gam\d|cst|Nc)', n)]
rooms = {it['name']: it['room'] for it in F.items}
for n_ in sorted(names_main, key=lambda z: rooms[z]):
    print(f'{n_:16s} room {rooms[n_]:.4e}')
print('copositivity (min LDL residual room is structural); qT', [float(x.v) for x in qT], 'QAB room', rooms['QAB_ub'])
print('fields', len(R.fields), 'facts', len(F.items), 'runtime', round(time.time() - T0, 1))
PRE = dict(rooms={n: rooms[n] for n in names_main}, nfields=len(R.fields), nfacts=len(F.items),
           H=H_HI, inputs={k: dict(path=p, sha256=SHA[k]) for k, p in SRC.items()},
           args=dict(argv=sys.argv, python=sys.version.split()[0], DIG=__import__('modm_dsl').DIG,
                     scripts={f: hashlib.sha256(open(os.path.join(HERE, f), 'rb').read()).hexdigest() for f in ('gen_c4.py', 'modm_dsl.py')}))
json.dump(PRE, open(os.path.join(OUTD, 'precheck.json'), 'w'), indent=1, sort_keys=True)
qBmin = copos_min(JT[2])
PRE['rooms']['QB_copositive'] = float((EIC['QB'] - qBmin) / EIC['QB'])
for i in range(3):
    PRE['rooms'][f'qjoint{i}_copositive'] = float((qj[i].v - copos_min(JF[i])) / qj[i].v)
for n_ in ('BETA0_ub', 'BETA0d_ub'):
    PRE['rooms'][n_] = rooms[n_]
json.dump(PRE, open(os.path.join(OUTD, 'precheck.json'), 'w'), indent=1, sort_keys=True)
print({k: PRE['rooms'][k] for k in ('QB_copositive', 'qjoint0_copositive', 'qjoint1_copositive', 'qjoint2_copositive', 'BETA0_ub', 'BETA0d_ub')})

# ============================================================================================== Lean emission
EXPORTS = []           # (field, type text) of ChainOut
def exp_mem(node, fname, doc):
    fname = 'o_' + fname
    EXPORTS.append((fname, f'Mem {node.proof} C.{node.lo.l[2:]} C.{node.hi.l[2:]}', doc, node.name))
def exp_abs(have_name, rx, Mname, fname, doc):
    fname = 'o_' + fname
    EXPORTS.append((fname, f'|{rx}| ≤ C.{Mname}', doc, have_name))
for i in range(3):
    for j in range(3):
        exp_mem(Hn[i][j], f'H{i}{j}', f'`H_{{{i}{j}}}` box')
        exp_abs(f'Hm{i}{j}', Hn[i][j].proof, f'Hm{i}{j}', f'Hm{i}{j}', f'`|H_{{{i}{j}}}|`')
for i in range(2):
    for j in range(2):
        exp_abs(f'dHMm{i}{j}', dHM[i][j].proof, f'dHMm{i}{j}', f'dHMm{i}{j}', f'`|Mc_j rM_i/s|`')
exp_mem(det, 'det', '`det M` box'); exp_mem(s_, 'schur', 'Schur complement box')
for i in range(3):
    exp_mem(QV[i], f'qv{i}', f'lead quadratic form value, comp {i}')
for (a, b) in ((0, 0), (0, 1), (1, 1)):
    exp_mem(S2[(a, b)], f'S2_{a}{b}', f'`(C G′ Cᵀ)_{{{a}{b}}}`')
exp_abs('S2m01', S2[(0, 1)].proof, 'S2m01', 'S2m01', '`|(C G′ Cᵀ)_{01}|`')
for i in range(3):
    exp_mem(FV[i], f'fv{i}', f'forcing quadratic form value, comp {i}')
for (a, b) in ((0, 0), (0, 1), (1, 1)):
    exp_mem(Sy[(a, b)], f'Sy_{a}{b}', f'`(M⁻ᵀ G′ M⁻¹)_{{{a}{b}}}`')
exp_abs('Sym01', Sy[(0, 1)].proof, 'Sym01', 'Sym01', '`|(M⁻ᵀG′M⁻¹)_{01}|`')
exp_mem(c13t, 'c13t', 'true `c₁₃ = H₃₃⟨g_A, f₃⟩`'); exp_mem(c23t, 'c23t', 'true `c₂₃ = −H₃₃⟨g_B, f₃⟩`')
exp_abs('e13m', 'v.gA', 'e13m', 'e13m', '`|⟨g_A, f₃⟩|`'); exp_abs('e23m', 'v.gB', 'e23m', 'e23m', '`|⟨g_B, f₃⟩|`')

GVARS = ['m00', 'm01', 'm11', 'c0', 'c1', 'r0', 'r1', 'g33', 'gp00', 'gp01', 'gp11', 'f33', 'gA', 'gB']
GVDOC = dict(m00='`⟨f₁, f₁⟩`', m01='`⟨f₁, f₂⟩`', m11='`⟨f₂, f₂⟩`', c0='`⟨f₁, f₃⟩`', c1='`⟨f₂, f₃⟩`', r0='`⟨g₀, f₁⟩`',
             r1='`⟨g₀, f₂⟩`', g33='`⟨g₀, f₃⟩`', gp00='`G′₀₀` (G-b witness)', gp01='`G′₀₁`', gp11='`G′₁₁`', f33='`⟨f₃, f₃⟩`',
             gA='`⟨g_A, f₃⟩`', gB='`⟨g_B, f₃⟩`')
INBOX = dict(m00=m00, m01=m01, m11=m11, c0=cv0, c1=cv1, r0=r0, r1=r1, g33=g33, gp00=gp00, gp01=gp01, gp11=gp11, f33=f33, gA=gAb, gB=gBb)
HDR = """/-!
# {title}

GENERATED by `writeup/lean_wp/UNITM_S1/tools/gen_modm.py` (sha256 of the generator in `UNITM_S1/out/precheck.json`
`args.scripts`). Do not edit by hand; rerun the generator. Unit M stage 1 (M-S1), design `R_WP20S2/DESIGN_NUMMOD.md`,
route of the gate `UNITM_G0/G0_REPORT.md` §3.
{body}
-/
"""
def lit(q):
    t = dec_str(q)
    return f'({t} : ℝ)'
# ---- Const.lean
L = ['import Mathlib.Data.Real.Basic', '']
L.append(HDR.format(title='Unit M: the constants `ModC` and the hair-clip literals `modC`', body="""
* Ingredient fields carry a certificate tag (format of `numerics_table.py`): the certificate double widened one ulp
  outward (box ends outward), then rounded outward to 20 significant digits. `dir=up`: used as an upper bound.
* Derived fields (no tag) are checkpoints of the closed arithmetic: each is justified by a field of `ModArith`
  (`Arith.lean`), proved by `norm_num` at `modC`.
* Shared constants of `EIS.eiC` (`CE`) and `E02S.e02C` (`C2`) are not repeated here."""))
L += ['noncomputable section', '', 'namespace CWFlow.Hairclip.ModM', '']
CH = 200
chunks = [R.fields[k:k + CH] for k in range(0, len(R.fields), CH)]
for ci, ch in enumerate(chunks):
    L.append(f'/-- Unit-M constants, part {ci} (the record is split only to stay below the elaborator\'s recursion depth). -/')
    L.append(f'structure ModC{ci} where')
    for (n_, v_, doc_, tg_) in ch:
        dd = doc_.replace('-/', '- /')
        if tg_:
            L.append(f'  /-- {dd}\n    {tg_} -/')
        else:
            L.append(f'  /-- {dd} -/')
        L.append(f'  {n_} : ℝ')
    L.append('')
L += ['/-- The unit-M constants (ingredients with certificate tags; derived checkpoints). -/',
      'structure ModC extends ' + ', '.join(f'ModC{ci}' for ci in range(len(chunks)))]
L += ['', '/-- The hair-clip literals. -/', 'def modC : ModC where']
for (n_, v_, doc_, tg_) in R.fields:
    L.append(f'  {n_} := {dec_str(v_)}')
L += ['', 'end CWFlow.Hairclip.ModM', '']
open(os.path.join(OUTD, 'Const.lean'), 'w').write('\n'.join(L))
# ---- Arith.lean
def subst(t):
    t = re.sub(r'\bC\.(\w+)', lambda m: lit(R.byname[m.group(1)]), t)
    t = re.sub(r'\bCE\.(\w+)', lambda m: lit(EIC[m.group(1)]), t)
    t = re.sub(r'\bC2\.(\w+)', lambda m: lit(E02[m.group(1)]), t)
    return t
L = ['import CWFlow.Hairclip.ModM.Const', 'import CWFlow.Hairclip.E02S.Const', '']
L.append(HDR.format(title='Unit M: the closed arithmetic `ModArith` (generated) and its proof at the literals', body=f"""
`ModArith C CE C2` is the conjunction of the {len(F.items)} closed facts of unit M over the fields of `C : ModC`,
`CE : EIS.EIC`, `C2 : E02S.E02C`: the interval nodes of the block inverse `H` (corner facts of products, end facts of
sums, inverses), the lead / forcing / `Y_lead` quadratic forms, the Neumann data (`ν < 1` with Lean's weight `d`),
the `τ`'s, the `EIC` modulation constants (`BETA0 … PHIAB`, `QB`, `QAB` by LDLᵀ copositivity certificates, the U-3
strip forms `SF_*`), the R-2 strip constants, the E0 composites (`H33`, `OFFD`, `LOOPC`, `HOB`, `H12AB`, `H12B`,
`FNEED`, `NEEDE` with `N(α) = c₀ + c₁α + c₂α²`, `c₁, c₂ ≥ 0`, `PI3T`, `DAB` with the exact cancellation) and
`K(58) ≤ qblSup`. `modArith_hair` proves every field by `norm_num` (after `show` with the literals)."""))
L += ['noncomputable section', '', 'namespace CWFlow.Hairclip.ModM', '', 'open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S', '']
FCH = 150
fchunks = [F.items[k:k + FCH] for k in range(0, len(F.items), FCH)]
for ci, ch in enumerate(fchunks):
    L.append(f'/-- The closed arithmetic of unit M, part {ci} (generated). -/')
    L.append(f'structure ModArith{ci} (C : ModC) (CE : EIC) (C2 : E02C) : Prop where')
    for it in ch:
        L.append(f'  {it["name"]} : {it["lhs"].l} {it["rel"]} {it["rhs"].l}')
    L.append('')
L += ['/-- **The closed arithmetic of unit M** (see the module doc). -/',
      'structure ModArith (C : ModC) (CE : EIC) (C2 : E02C) : Prop extends ' + ', '.join(f'ModArith{ci} C CE C2' for ci in range(len(fchunks))), '']
for ci, ch in enumerate(fchunks):
    L.append(f'theorem modArith{ci}_hair : ModArith{ci} modC eiC e02C where')
    for it in ch:
        L.append(f'  {it["name"]} := by\n    show {subst(it["lhs"].l)} {it["rel"]} {subst(it["rhs"].l)}\n    norm_num')
    L.append('')
L += ['/-- **The closed arithmetic holds at the hair-clip literals** (`norm_num`). -/',
      'theorem modArith_hair : ModArith modC eiC e02C := { ' + ', '.join(f'toModArith{ci} := modArith{ci}_hair' for ci in range(len(fchunks))) + ' }',
      '', "/-- info: 'CWFlow.Hairclip.ModM.modArith_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/",
      '#guard_msgs in #print axioms modArith_hair', '', 'end CWFlow.Hairclip.ModM', '']
open(os.path.join(OUTD, 'Arith.lean'), 'w').write('\n'.join(L))
# ---- Chain.lean
L = ['import CWFlow.Hairclip.ModM.Arith', 'import CWFlow.Hairclip.ModM.Iv', 'import CWFlow.Hairclip.ModM.HDefs', '']
L.append(HDR.format(title='Unit M: the block inverse `H` and the interval chain (real side, generated)', body="""
`GV` holds the fourteen real numbers the chain starts from (Gram entries of `f₁, f₂, f₃, g₀`, the G-b witness `G′`,
`⟨g_A, f₃⟩`, `⟨g_B, f₃⟩`). `H` is the block-formula inverse transpose of `G = (⟨φ_k, f_j⟩)` (`Defs` below); `chain`
derives from boxes of the fourteen inputs (`Mem`) and `ModArith` the boxes of every node (`ChainOut`). Every step is
one `Iv.lean` lemma whose side conditions are `ModArith` fields."""))
LH = ['import Mathlib.Data.Real.Basic', '']
LH.append(HDR.format(title='Unit M: the inputs `GV` and the block-formula inverse `H` (generated)', body='''
`G = (⟨φ_k, f_j⟩_ρ)_{k,j}`, rows `φ = (f₁, f₂, g₀)` (unknowns `a, b, β`), columns `f₁, f₂, f₃`;
`G = [[M, c], [rᵀ, g₃₃]]`, `M` the Gram of `f₁, f₂` (symmetric), `c = (⟨f₁,f₃⟩, ⟨f₂,f₃⟩)`, `r = (⟨g₀,f₁⟩, ⟨g₀,f₂⟩)`.
`G⁻¹ = [[M⁻¹ + M⁻¹c s⁻¹ rᵀM⁻¹, −M⁻¹c s⁻¹], [−s⁻¹rᵀM⁻¹, s⁻¹]]`, `s = g₃₃ − rᵀM⁻¹c`; `H = (G⁻¹)ᵀ` (`Solve.lean`:
`G·G⁻¹ = I`, the solve identity).'''))
LH += ['noncomputable section', '', 'namespace CWFlow.Hairclip.ModM', '',
      '/-- The inputs of the chain. -/', 'structure GV where']
for g in GVARS:
    LH.append(f'  /-- {GVDOC[g]} -/\n  {g} : ℝ')
LH.append('')
for (dn_, rx_, doc_) in DEFS:
    LH.append(f'/-- {doc_} -/\ndef {dn_} (v : GV) : ℝ := {rx_}')
LH += ['', 'end CWFlow.Hairclip.ModM', '']
open(os.path.join(OUTD, 'HDefs.lean'), 'w').write('\n'.join(LH))
L += ['noncomputable section', '', 'namespace CWFlow.Hairclip.ModM', '', 'open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S', '']
L += ['', '/-- The boxes and magnitudes the consumers of the chain use. -/', 'structure ChainOut (C : ModC) (v : GV) : Prop where']
for (fn_, ty_, doc_, hv_) in EXPORTS:
    L.append(f'  /-- {doc_} -/\n  {fn_} : {ty_}')
L += ['', '/-- **The interval chain** (generated). -/',
      'theorem chain {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (v : GV)']
for g in GVARS:
    b_ = INBOX[g]
    L.append(f'    ({b_.name} : Mem v.{g} C.{b_.lo.l[2:]} C.{b_.hi.l[2:]})')
L[-1] = L[-1] + ' :'
L.append('    ChainOut C v := by')
L += PROOF
L.append('  exact { ' + ', '.join(f'{fn_} := {hv_}' for (fn_, ty_, doc_, hv_) in EXPORTS) + ' }')
L += ['', "/-- info: 'CWFlow.Hairclip.ModM.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/",
      '#guard_msgs in #print axioms chain', '', 'end CWFlow.Hairclip.ModM', '']
open(os.path.join(OUTD, 'Chain.lean'), 'w').write('\n'.join(L))
seen_ = {}
for n_, o_, r_, l_, u_ in CHG: seen_[n_] = dict(old=dec_str(o_), c4_raw=float(r_), new=dec_str(l_), dir='up' if u_ else 'down')
json.dump(seen_, open(os.path.join(OUTD, 'changed.json'), 'w'), indent=1)
print('emitted Const.lean, Arith.lean, Chain.lean:', len(R.fields), 'fields,', len(F.items), 'facts,', len(PROOF), 'chain steps,', len(EXPORTS), 'exports')
