#!/usr/bin/env python3
"""cert5_lemmaU: independent rigorous (python-flint arb, 128-bit) verifier of the fixed-number facts of Lemma U (module M10).

Source of the definitions: s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex (`LU:n` below), and for the forcing
constants c'_j: archive/s1spec/writeup/step3_proof_v32/step3_proof_v32.tex l.241-245 (Prop. B').  Every quantity marked
"recomputed" is re-derived HERE from those definitions (weights W, D, phi, eta, sweeps, launch constants, forcing, Lemma N,
the (R-sup) rule, the Prop. U sum B_j, window Sobolev), NOT by importing or re-running the generating scripts
(u1_ghat.py, u2_K.py, u34_sweeps.py, assemble_U.py, zone3.py).  The scripts were read only to fix conventions where the
paper is terse (which centre of a y_c-cell, which cells); every such point is stated in README.md.

Statuses
  PASS        recomputed from the definitions; the stored/paper value is a valid bound (our rigorous bound is at least as good)
  PASS-COND   recomputed from the definitions, but consuming inputs that are NOT recomputed here (named in the row)
  INCONCL     our rigorous enclosure is looser than the stored value (stored value neither confirmed nor refuted)
  UNVERIFIED  not recomputed (reason given); only provenance / consistency of the stored value is checked
  FAIL        a stored or quoted value is refuted, or an input file hash does not match its pin
  FAIL-KNOWN  a Lean literal in a declaration already marked deprecated (LemmaU/Closure.lean) is on the wrong side;
              reported, not counted in the exit status
Exit status 1 iff some row is FAIL or INCONCL.  Floats are used only to ORDER branch-and-bound cells, never for values.

Run:  python certificates/cert5_lemmaU/verify_lemmaU.py          (about 2-4 min, < 300 MB)
Writes certificates/cert5_lemmaU/lemmaU_cert.json (outward-rounded bounds, @cert-citable keys).
"""
import hashlib
import heapq
import json
import sys
import time
from decimal import Decimal
from fractions import Fraction as Fr
from pathlib import Path

import sympy as sp
from flint import arb, acb, ctx, fmpq

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from certificates.arb_print import lambdify_arb  # noqa: E402

ctx.prec = 128
T0 = time.time()
HERE = Path(__file__).resolve().parent
CHAIN = ROOT / 's1spec/writeup/lemmaU/bulk/fix13_v37chain'
INPUTS = {   # name: (path, pinned sha256 or None)
    'CERT_U': (CHAIN / 't4_cert/out/U_cert_v36_pass2.json', '645b3a80ac2fc0427dbd78faa9ee963366d12d7d5752ea45f0ea488495171517'),
    'U1G': (CHAIN / 't4_cert/out/u1_ghat.json', '6f9790f82927e7cd5160443c863e6cfbe834e7b857b949988c1d1ac18545cd4f'),
    'U2K': (CHAIN / 't4_cert/out/u2_K.json', 'd559a3e48bb1e2360053ae2243213e48f09b46ee719116a8f67b7fe5d5e27d8e'),
    'U34': (CHAIN / 't4_cert/out/u34_primary.json', 'a97046dc9eba82140aeb4cd4e33ceffcd10057671e241eeb006f9282158bc98f'),
    'CERT_Z': (CHAIN / 't5_zone3/out/zone3_interface.json', '9fcafb6bcbe8da9770218ba319e70f89ee92b66f3ac1b58011abc45b3d1ea600'),
    'A_INT': (CHAIN / 't2_A/out/A_interface.json', 'c48791b2eb78ff7bd7d87944651d726f41029f91cb629a945e97e6fafa967b42'),
    'PAPER': (ROOT / 's1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex', None),
    'V32': (ROOT / 'archive/s1spec/writeup/step3_proof_v32/step3_proof_v32.tex', None),
}
SHA = {}
ROWS = []
OUT = {}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def row(fid, name, ref, cls, status, mine='', stored='', note=''):
    ROWS.append(dict(id=fid, name=name, ref=ref, cls=cls, status=status, mine=str(mine), stored=str(stored), note=note))


# ------------------------------------------------------------------ exact / arb helpers
def fa(x):
    """exact rational (Fraction, int, str decimal) -> arb ball containing it"""
    x = Fr(x) if not isinstance(x, Fr) else x
    return arb(fmpq(x.numerator, x.denominator))


def up(x):
    return arb(x.upper())


def lo(x):
    return arb(x.lower())


def iv(a, b):
    """arb ball containing the exact rational interval [a, b]"""
    return fa(a).union(fa(b))


def parse(v):
    """stored number -> arb (arb string, {'arb':..}, decimal string, float = exact double)"""
    if isinstance(v, dict):
        return arb(v['arb'])
    if isinstance(v, str):
        return arb(v) if v.startswith('[') else fa(v)
    return fa(Fr(v))


def _bump(s, n, sign):
    """move the n-significant-digit decimal string s by one unit in its last place (sign = +1 up, -1 down)"""
    d = Decimal(s)
    if d == 0:
        return s
    q = Decimal(1).scaleb(d.adjusted() - n + 1)
    return str((d + sign * q).normalize())


def ustr(x, n=8):
    """n-significant-digit decimal string that certainly dominates every point of the ball x (outward up)"""
    s = x.upper().str(n, radius=False)
    s = str(Decimal(s.strip('[]')).normalize()) if s.startswith('[') else s
    while not (fa(Fr(s)).lower() >= x.upper().upper()):
        s = _bump(s, n, +1)
    return s


def lstr(x, n=8):
    """n-significant-digit decimal string certainly below every point of the ball x (outward down)"""
    s = x.lower().str(n, radius=False)
    s = str(Decimal(s.strip('[]')).normalize()) if s.startswith('[') else s
    while not (fa(Fr(s)).upper() <= x.lower().lower()):
        s = _bump(s, n, -1)
    return s


def le(x, y):
    """certainly x <= y"""
    return bool(x.upper() <= y.lower())


def record(key, x, bound, status, note='', paper=None, stored=None, src=None):
    """store a verified bound: key -> {arb, double(outward), bound, ...} in lemmaU_cert.json"""
    d = dict(arb=x.str(22, radius=True), bound=bound, status=status)
    d['decimal'] = ustr(x, 10) if bound == 'up' else lstr(x, 10)
    f = float(Fr(d['decimal']))
    d['double'] = f
    if paper is not None:
        d['paper'] = paper
    if stored is not None:
        d['stored'] = stored
    if src:
        d['source'] = src
    if note:
        d['note'] = note
    cur = OUT
    parts = key.split('.')
    for p_ in parts[:-1]:
        cur = cur.setdefault(p_, {})
    cur[parts[-1]] = d


# ------------------------------------------------------------------ 0. inputs and pins
for nm, (pth, pin) in INPUTS.items():
    if not pth.is_file():
        row('IN-' + nm, 'input file ' + str(pth.relative_to(ROOT)), '-', '-', 'FAIL', note='missing')
        continue
    h = sha(pth)
    SHA[nm] = h
    ok = pin is None or h == pin
    row('IN-' + nm, 'input ' + str(pth.relative_to(ROOT)).replace('\\', '/'), 'LU:47-49' if pin else '-', '-',
        'PASS' if ok else 'FAIL', mine=h[:16] + '...', stored=(pin[:16] + '...') if pin else 'unpinned (read only)')
CU_ = json.loads(INPUTS['CERT_U'][0].read_text())
U1G = json.loads(INPUTS['U1G'][0].read_text())
U2K = json.loads(INPUTS['U2K'][0].read_text())
U34 = json.loads(INPUTS['U34'][0].read_text())
CZ = json.loads(INPUTS['CERT_Z'][0].read_text())
AI = json.loads(INPUTS['A_INT'][0].read_text())
PAPER = INPUTS['PAPER'][0].read_text(encoding='utf-8')
V32 = INPUTS['V32'][0].read_text(encoding='utf-8')
# the paper pins the certificate hashes it cites
for nm in ('CERT_U', 'U1G', 'U34', 'CERT_Z', 'A_INT'):
    if INPUTS[nm][1] not in PAPER:
        row('IN-PIN-' + nm, 'paper cites sha256 of ' + nm, 'LU:47-49', '-', 'FAIL', note='sha not found in lemmaU_v44.tex')
assert 'p(p-1)U}{(1+U^2)^2}-\\frac{3p^2U^3}{(1+U^2)^3}' in V32 and '(0.0520,\\,0.1446,\\,0.4324,\\,1.2807)' in V32, \
    'step3_proof_v32.tex Prop. B\' text changed'

# ------------------------------------------------------------------ 1. constants of the paper (exact)
P = fa('1.0246')           # LU:66; Lean pExp = 5123/5000
CU = fa('1.3056')          # Lean cU = 816/625
AL1 = fa('1.5e-4')         # alpha_1 [hyp]
ABAR = fa('2.14039e-7')    # abar = bbar, D1 verifier output [input (U6)]
BBAR = ABAR
BETAB = fa('2.35488e-9')
LAMT = fa('-0.2561532224577463')
LAMT_TYPED = fa('-0.2561532')
AW = fa('3/10')
KB = fa('1/1000')
G = arb(361147)            # LU:94 (CERT-U key g)
UMAX = fa('9/100')
H2 = [fa('1e-8'), fa('1e-6'), fa('1e-3')]       # hand-off thresholds [hyp] (LU:148)
H3 = [fa('2e-7'), fa('1e-5'), fa('1e-5')]
M0B, M1B, M0ZB, M1ZB = fa('0.15'), fa('0.52'), fa('0.16'), fa('267/500')
LN2, LN28, LN56 = arb(2).log(), arb(28).log(), arb(56).log()
ELL = (arb(3) / 2).log()
CM = arb(1) / 4 - ABAR
CPB = arb(1) / 4 + ABAR + BBAR / 28
QQ = 1 / (1 - 4 * ABAR)
assert int(CU_['g']) == 361147 and Fr(CU_['inputs']['abar']) == Fr('2.14039e-7') and Fr(CU_['inputs']['betabar']) == Fr('2.35488e-9')


def W(sig):
    e1 = (-4 * (sig + AW)).exp()
    e2 = (4 * (sig - ELL - AW)).exp()
    return 1 / (e1 + 1 + e2)


def WpW(sig):
    """W'/W, decreasing in sigma (W log-concave, LU:93)"""
    e1 = (-4 * (sig + AW)).exp()
    e2 = (4 * (sig - ELL - AW)).exp()
    return 4 * (e1 - e2) / (e1 + 1 + e2)


SIGMAX = ELL / 2   # W increasing on sigma <= l/2, decreasing beyond (symmetric about l/2)


def Wsup(slo, shi):
    """upper bound of W on [slo, shi] (unimodal, max at l/2)"""
    if shi.upper() < SIGMAX.lower():
        return up(W(shi))
    if slo.lower() > SIGMAX.upper():
        return up(W(slo))
    return up(W(SIGMAX))


def Dy(y):
    return 1 + G / y ** 4


def phy(y):
    return (KB / y).exp()


def theta(y):
    return G / (y ** 4 + G)


def U1(y):   # y in units of lambda_1
    y = y if isinstance(y, arb) else fa(y)
    return CU * AL1 * (P * y.log()).exp()


def Sst(t):
    return t ** 3 * (10 - 15 * t + 6 * t ** 2)


def Sp(t):
    return 30 * t ** 2 * (1 - t) ** 2


def Spp(t):
    return 60 * t * (1 - t) * (1 - 2 * t)


def Spmax(t0, t1):   # sup of S' on [t0, t1] (Fractions), unimodal with max at 1/2
    if t1 <= Fr(1, 2):
        return up(Sp(fa(t1)))
    if t0 >= Fr(1, 2):
        return up(Sp(fa(t0)))
    return fa(Fr(30, 16))


# ------------------------------------------------------------------ 2. branch and bound for sup
def bb_sup(ub, pt, a, b, rtol=Fr(1, 10 ** 10), n0=32, maxit=400000):
    """rigorous [lb, ub] for sup_{x in [a,b]} f(x); ub(c0,c1) -> arb upper bound on cell, pt(x) -> arb value"""
    heap = []
    best = None
    for i in range(n0):
        c0, c1 = a + (b - a) * Fr(i, n0), a + (b - a) * Fr(i + 1, n0)
        u = ub(c0, c1)
        heapq.heappush(heap, (-float(u.upper()), c0, c1, u))
        v = pt((c0 + c1) / 2)
        best = v if best is None or v.lower() > best.lower() else best
    for v in (pt(a), pt(b)):
        best = v if v.lower() > best.lower() else best
    it = 0
    while it < maxit:
        it += 1
        negu, c0, c1, u = heap[0]
        if -negu <= float(best.lower()) * (1 + float(rtol)) + 1e-300:
            break
        heapq.heappop(heap)
        m = (c0 + c1) / 2
        for d0, d1 in ((c0, m), (m, c1)):
            uu = ub(d0, d1)
            heapq.heappush(heap, (-float(uu.upper()), d0, d1, uu))
            v = pt((d0 + d1) / 2)
            if v.lower() > best.lower():
                best = v
    U = heap[0][3]
    for e in heap:                       # exact maximum of the cell bounds (floats only ordered the heap)
        if e[3].upper() > U.upper():
            U = e[3]
    return lo(best), up(U), it


def cmp_up(fid, name, ref, cls, x, stored=None, paper=None, key=None, inputs_note='', status_ok='PASS', lb=None):
    """x: our rigorous upper bound. stored/paper: decimals claimed as upper bounds. lb: our rigorous lower bound (sup)."""
    st = status_ok
    notes = []
    for lab, val in (('stored', stored), ('paper', paper)):
        if val is None:
            continue
        V = parse(val) if not isinstance(val, arb) else val
        if le(x, V):
            continue
        if x.overlaps(V) or (lab == 'stored' and abs(x - V).upper() <= abs(V).upper() * arb('1e-12')):
            notes.append('agrees with %s value (same quantity; enclosures overlap or differ < 1e-12 rel.)' % lab)
            continue
        if lb is not None and V.upper() < lb.lower():
            st = 'FAIL'
            notes.append('%s value %s is BELOW our rigorous lower bound %s' % (lab, val, lstr(lb)))
        else:
            if st != 'FAIL':
                st = 'INCONCL'
            notes.append('our bound %s does not reach %s %s' % (ustr(x), lab, val))
    row(fid, name, ref, cls, st, mine=ustr(x), stored=('%s / paper %s' % (stored if not isinstance(stored, arb) else ustr(stored), paper)),
        note='; '.join(notes + ([inputs_note] if inputs_note else [])))
    if key:
        record(key, x, 'up', st, note=inputs_note, paper=paper, stored=(stored if not isinstance(stored, arb) else ustr(stored)))
    return st


def cmp_lo(fid, name, ref, cls, x, stored=None, paper=None, key=None, inputs_note='', status_ok='PASS'):
    st = status_ok
    notes = []
    for lab, val in (('stored', stored), ('paper', paper)):
        if val is None:
            continue
        V = parse(val)
        if x.overlaps(V) or (lab == 'stored' and abs(x - V).upper() <= abs(V).upper() * arb('1e-12')):
            notes.append('agrees with %s value (same quantity; enclosures overlap or differ < 1e-12 rel.)' % lab)
            continue
        if not le(V, x):
            st = 'INCONCL' if st != 'FAIL' else st
            notes.append('our lower bound %s does not reach %s %s' % (lstr(x), lab, val))
    row(fid, name, ref, cls, st, mine=lstr(x), stored='%s / paper %s' % (stored, paper), note='; '.join(notes + ([inputs_note] if inputs_note else [])))
    if key:
        record(key, x, 'lo', st, note=inputs_note, paper=paper, stored=stored)
    return st


def stored_up(path, obj=None):
    """stored value at a dotted path of CERT-U (or obj) as arb"""
    cur = CU_ if obj is None else obj
    for p_ in path.split('.'):
        cur = cur[int(p_)] if isinstance(cur, list) else cur[p_]
    return parse(cur)


print('[cert5] inputs read (%.1fs)' % (time.time() - T0), flush=True)
# ====================================================================== A. weight, profile, forcing
W0 = W(arb(0))
WL = W(ELL)
WMIN = lo(W0).min(lo(WL)) if hasattr(arb, 'min') else (lo(W0) if W0.lower() < WL.lower() else lo(WL))
assert abs(W0 - WL).upper() < arb('1e-30'), 'W symmetric about l/2'
cmp_lo('U01', 'w_min = min_[0,l1] W = W(0) >= 0.73492', 'LU:93', 'a (Lean WU_ge_wmin)', WMIN,
       stored=CU_['launch']['wmin']['arb'], paper='0.73492', key='weight.wmin',
       inputs_note='min at the ends by log-concavity [P]; Lean: LemmaU/Weight.lean WU_ge_wmin')
row('U01b', 'stored double of launch.wmin is <= true w_min (direction of rounding)', 'CERT-U launch.wmin.double', '-',
    'PASS' if le(fa(Fr(CU_['launch']['wmin']['double'])), WMIN) else 'FAIL', mine=lstr(WMIN),
    stored=repr(CU_['launch']['wmin']['double']),
    note='assemble_U.py divides by this double; it must be a lower bound')

DL = abs(LAMT + P / 4)
DL2 = abs(LAMT_TYPED + P / 4)
DLm = DL if DL.lower() > DL2.upper() else DL.union(DL2)
assert abs(DL - fa('3.2224577463e-6')).upper() < arb('1e-30')
CDU = CU * (BETAB + DLm * AL1 + P * ABAR * AL1) / (P * (arb(1) / 4 - ABAR))
cmp_up('U02', 'c_dU = 1.3056(bbeta + D_L a1 + p abar a1)/(p(1/4-abar)) <= 1.46343e-8', 'LU:80', 'a (Lean cdU_le)', CDU,
       stored=CU_['launch']['c_dU']['arb'], paper='1.46343e-8', key='profile.c_dU',
       inputs_note='inputs abar, bbeta (D1, (U6)) and alpha_1 (H1) are hypotheses')
CDU = up(CDU)
D28p = Dy(arb(28)) * phy(arb(28))
cmp_up('U03a', 'D(28) = 1 + g/28^4', 'LU:94; tab:cert', 'b', Dy(arb(28)), stored=CU_['D28']['arb'], paper='1.5876', key='weight.D28')
cmp_up('U03b', 'D(56)', 'tab:cert', 'b', Dy(arb(56)), stored=CU_['D56']['arb'], paper='1.0368', key='weight.D56')
cmp_up('U03c', 'theta(28) = g/(28^4+g) <= 0.37011 <= 3/5', '(U2)', 'b', theta(arb(28)), stored=CU_['theta28']['arb'], paper='0.37011',
       key='weight.theta28')
cmp_up('U03d', 'phi(28) = exp(K_b/28)', 'LU:94', 'b', phy(arb(28)), stored=U1G['weight']['phi_max']['arb'], key='weight.phi28')

# ---- c'_j of Prop. B' (v3.2): sup_{0<U<=0.1} |(D-4)^j (D-2)(D-3) Phi(U)| / U, D = p U d/dU
Us = sp.Symbol('U')
p_ = sp.Rational(10246, 10000)
PhiU = p_ * (p_ - 1) * Us / (1 + Us ** 2) ** 2 - 3 * p_ ** 2 * Us ** 3 / (1 + Us ** 2) ** 3


def Dop(F):
    return sp.together(p_ * Us * sp.diff(F, Us))


Gx = sp.together(Dop(Dop(PhiU)) - 5 * Dop(PhiU) + 6 * PhiU)
CPRIME = []
CPRIME_PAPER = ['0.0520', '0.1446', '0.4324', '1.2807']
for j in range(4):
    Hj = sp.cancel(Gx / Us)
    fj = lambdify_arb((Us,), Hj)
    lbj, ubj, _ = bb_sup(lambda c0, c1: up(abs(fj(iv(c0, c1)))), lambda x: abs(fj(fa(x))), Fr(0), Fr(1, 10), rtol=Fr(1, 10 ** 9))
    st = cmp_up('U04.%d' % j, "c'_%d = sup_{0<U<=0.1} |(D-4)^%d(D-2)(D-3)Phi|/U" % (j, j), 'v32 l.245; LU:275', 'c', ubj,
                paper=CPRIME_PAPER[j], key='forcing.cprime_%d' % j, lb=lbj,
                inputs_note='Phi from step3_proof_v32.tex l.241 (|U| <= 0.1 covers U_max = 0.09)')
    CPRIME.append(fa(CPRIME_PAPER[j]) if st == 'PASS' else ubj)
    Gx = sp.together(Dop(Gx) - 4 * Gx)

# ---- int W e^{-2 sigma} over R (Step 9)


def Wc(z):
    return 1 / ((-4 * (z + AW)).exp() + 1 + (4 * (z - ELL - AW)).exp())


AA, BB_ = 30, 15
Iw = acb.integral(lambda z, an: Wc(z) * (-2 * z).exp(), -AA, BB_).real
tailL = (4 * AW).exp() * arb(-2 * AA).exp() / 2          # W <= e^{4(s+a)}
tailR = (4 * (ELL + AW)).exp() * arb(-6 * BB_).exp() / 6  # W <= e^{-4(s-l-a)}
IW = up(Iw + tailL + tailR)
cmp_up('U05', 'int_R W(s) e^{-2s} ds <= 1.28799', 'LU:Step 9', 'c', IW, stored=U34['launch']['int_W_em2s']['arb'], paper='1.28799',
       key='forcing.int_W_em2s')


def Phi_of(yc):
    yc = fa(yc)
    t1 = BBAR * P * UMAX / yc * (D28p * IW).sqrt()
    return [up((t1 + CPRIME[j] * UMAX * (2 * AW).exp() * D28p.sqrt() / (4 * arb(28) ** 4) * (28 / yc) ** 2) / CM) for j in range(3)]


PHI56 = Phi_of(56)
for j in range(3):
    cmp_up('U06.%d' % j, 'forcing Phi_%d (late centre, y_c = 56)' % j, 'Prop. U; LU:Step 9', 'c', PHI56[j],
           stored=CU_['launch']['Phi'][j]['arb'], paper=['6.387e-9', '1.4169e-8', '3.8357e-8'][j], key='forcing.Phi_late_%d' % j,
           inputs_note="c'_j as verified in U04")

# ---- inner-ramp weight constants L_max, R, C_eta (Step 4/5; Xi = eps Theta phi on [ln28, ln56], all centres s_rho >= ln56)


def Lneg_at(y):   # -L at sigma_max = ln(y/56): the largest |L| over admissible sigma
    return 4 + 4 * theta(y) + KB / y - WpW((y / 56).log())


lbL, ubL, _ = bb_sup(lambda a, b: up(4 + 4 * theta(fa(a)) + KB / fa(a) - WpW((fa(b) / 56).log())), lambda x: Lneg_at(fa(x)),
                     Fr(28), Fr(56), rtol=Fr(1, 10 ** 11))
cmp_up('U07a', 'L_max = sup |Xi\'/Xi| on the inner ramp <= 3.5352', 'LU:Step 4', 'c', ubL, stored=CU_['L_max']['arb'], paper='3.5352',
       key='ramp.L_max', lb=lbL, inputs_note='L = -4 + W\'/W - 4 theta - K_b/y < 0; W\'/W decreasing in sigma [P]')
LMAX = ubL
RR = up((LN2 * LMAX).exp())
cmp_up('U07b', 'R = sup Xi/inf Xi on [ln28,ln56] <= exp(L_max ln2) <= 11.593', 'LU:Step 4', 'c', RR, stored=CU_['R_ratio']['arb'],
       paper='11.593', key='ramp.R_ratio')


def ceta_cell(t):   # t: arb ball in [0,1]
    y = 28 * (t * LN2).exp()
    A_ = Sst(t) * Sp(t) / LN2
    B_ = (Sp(t) ** 2 + Sst(t) * Spp(t)) / LN2 ** 2
    Llo = -(4 + 4 * theta(y) + KB / y - WpW((y / 56).log()))
    Lhi = -(4 * theta(y) + KB / y)
    return abs(Llo * A_ + B_), abs(Lhi * A_ + B_)


def ceta_ub(a, b):
    u1, u2 = ceta_cell(iv(a, b))
    return up(u1) if u1.upper() > u2.upper() else up(u2)


def ceta_pt(x):
    u1, u2 = ceta_cell(fa(x))
    return u1 if u1.lower() > u2.lower() else u2


lbC, ubC, _ = bb_sup(ceta_ub, ceta_pt, Fr(0), Fr(1), rtol=Fr(1, 10 ** 9), n0=256)
cmp_up('U07c', 'C_eta = sup_ramp |L eta eta\' + eta\'^2 + eta eta\'\'| <= 13.376', 'LU:Step 5', 'c', ubC, stored=CU_['C_eta']['arb'],
       paper='13.376', key='ramp.C_eta', lb=lbC)
print('[cert5] weight / forcing / ramp constants done (%.1fs)' % (time.time() - T0), flush=True)

# ====================================================================== B. launch constants (Lemma launch, LU:143-157)
lbCA, ubCA, _ = bb_sup(lambda a, b: up(Wsup((fa(a) / 56).log(), (fa(b) / 56).log()) * Dy(fa(a)) * phy(fa(a)) * fa(b) / 28),
                       lambda x: W((fa(x) / 56).log()) * Dy(fa(x)) * phy(fa(x)) * fa(x) / 28, Fr(28), Fr(350), rtol=Fr(1, 10 ** 11))
cmp_up('U08a', 'C_A^D = sup_[28,350] W(ln(y/56)) D phi y/28 <= 2.2429', 'LU:155', 'c', ubCA, stored=CU_['launch']['CA_D']['arb'],
       paper='2.2429', key='launch.CA_D', lb=lbCA)
CAD = ubCA
sig0 = (arb(350) / 56).log()
qs = arb(0)
NQ = 40
for i in range(NQ + 1):
    qs += W(sig0 + i * ELL)
r_ = arb(16) / 81
qs += (-4 * (sig0 - ELL - AW)).exp() * r_ ** (NQ + 1) / (1 - r_)     # W(s) <= e^{-4(s-l-a)}
Qv = up(qs / WMIN)
QD = up(Dy(arb(350)) * phy(arb(350)) * Qv)
cmp_up('U08b', 'q = sum_i W(sigma_0 + i l1)/w_min', 'LU:155', 'c', Qv, stored=CU_['launch']['q']['arb'], key='launch.q')
cmp_up('U08c', 'q^D = D(350)phi(350) q <= 0.018509', 'LU:155', 'c', QD, stored=CU_['launch']['qD']['arb'], paper='0.018509', key='launch.qD')


def din_integrand(z, an):
    return Wc(z - LN56) * (1 + G * (-4 * z).exp()) * (KB * (-z).exp()).exp() * (2 * P * z).exp()


IDIN = acb.integral(din_integrand, acb(LN28), acb(arb(350).log())).real
DIN = []
for j in range(3):
    dj = up(P ** (2 * j) * CDU ** 2 * IDIN)
    DIN.append(dj)
    cmp_up('U08d.%d' % j, 'Delta^in_%d = p^{2j} c_dU^2 int W(s-ln56) D phi e^{2ps}' % j, 'LU:155', 'c', dj,
           stored=CU_['launch']['Delta_in'][j]['arb'], paper=['2.271e-12', '2.384e-12', '2.502e-12'][j], key='launch.Delta_in_%d' % j)

CELLS = [tuple(Fr(x) for x in c) for c in CU_['launch']['c23_cells']]
CELLKEY = lambda c: 'c%s_%s' % (str(c[0]).replace('/', 'o'), str(c[1]).replace('/', 'o'))
YK = [Fr(50) * Fr(3, 2) ** k for k in range(5)]


def c2_of(a):
    a_ = fa(a)
    return bb_sup(lambda c0, c1: up(W((fa(c1) / a_).log()) * Dy(fa(c0)) * phy(fa(c0)) * fa(c1) / 28),
                  lambda x: W((fa(x) / a_).log()) * Dy(fa(x)) * phy(fa(x)) * fa(x) / 28, Fr(28), Fr(60), rtol=Fr(1, 10 ** 11))


def c3_of(a, b):
    s = arb(0)
    for yk in YK:
        s += Wsup((fa(yk) / fa(b)).log(), (fa(Fr(3, 2) * yk) / fa(a)).log()) * fa(Fr(3, 2) * yk) / 28 * Dy(fa(yk)) * phy(fa(yk))
    return up(s)


LAUNCH = {}
for ic, c in enumerate(CELLS):
    lb2, ub2, _ = c2_of(c[0])
    c3 = c3_of(*c)
    LAUNCH[c] = (ub2, c3)
    k = CELLKEY(c)
    cmp_up('U08e.%s' % k, 'c_2 on y_c-cell [%s,%s] (value at left end)' % (c[0], c[1]), 'LU:146', 'c', ub2,
           stored=CU_['launch']['c2'][ic]['arb'], key='launch.%s.c2' % k, lb=lb2, inputs_note='sup over the cell at its left end [P]')
    cmp_up('U08f.%s' % k, 'c_3 on y_c-cell [%s,%s]' % c, 'LU:146', 'c', c3, stored=CU_['launch']['c3'][ic]['arb'], key='launch.%s.c3' % k)
print('[cert5] launch constants done (%.1fs)' % (time.time() - T0), flush=True)

# ====================================================================== C. sweeps (Def. sweeps, LU:200-210)
GH_IMP = [[up(parse(CU_['Ghat'][j][k])) for k in range(j + 1)] for j in range(3)]   # imported (UNVERIFIED) Ghat
NY = 600
XGRID = []
for (xa, xb, h) in ((Fr(0), Fr(1), Fr(1, 250)), (Fr(1), Fr(4), Fr(1, 50)), (Fr(4), Fr(8), Fr(1, 20))):
    n = int((xb - xa) / h)
    XGRID += [(xa + i * h, h) for i in range(n)]
XMAX = Fr(8)
YCELLS = []
for i in range(NY):
    t0, t1 = Fr(i, NY), Fr(i + 1, NY)
    ylo, yhi = 28 * (fa(t0) * LN2).exp(), 28 * (fa(t1) * LN2).exp()
    Dp = up(Dy(ylo) * phy(ylo))           # D, phi decreasing in y
    br = up(GH_IMP[2][2] * Dy(ylo) - (1 - 4 * ABAR) * G)
    brp = br if br > 0 else arb(0)
    YCELLS.append(dict(shi=LN28 + fa(t1) * LN2, yhi=up(yhi),
                       f=dict(X=up(Dp * yhi / 28), E=up((28 / ylo) ** 3 * Dp),
                              inn=up(2 * Sst(fa(t1)) * Spmax(t0, t1) / LN2 * Dp * yhi / 28),
                              rs=up(ylo ** -4 * brp * Sst(fa(t1)) ** 2 * phy(ylo) * yhi / 28))))
for k_ in (0, 1):
    assert (GH_IMP[k_][k_] * D28p - (1 - 4 * ABAR) * G).upper() < 0   # (R<2) => Sigma_rs^(0,1) = 0
KINDS = ('inn', 'E', 'X', 'rs')


def sweeps(yc):
    lyc = fa(yc).log()
    pre = []
    for c in YCELLS:
        pre.append((c['f'], (-4 * (c['shi'] - lyc + AW)).exp(), (4 * (c['shi'] - lyc - ELL - AW)).exp()))
    tot = {k: arb(0) for k in KINDS}
    smax_top = (arb(56) / fa(yc)).log()
    for (x, h) in XGRID:
        E = (4 * fa(x)).exp()
        Ei = 1 / E
        m = {k: arb(0) for k in KINDS}
        for f, A_, B_ in pre:
            w = 1 / (A_ * E + 1 + B_ * Ei)
            for k in KINDS:
                v = f[k] * w
                if v.upper() > m[k].upper():
                    m[k] = v
        kl = lo(WpW(smax_top - fa(x)))
        assert kl > 0
        F = up((1 - (-kl * fa(h)).exp()) / kl)   # int_0^h e^{-k u} du, decreasing in k
        for k in KINDS:
            tot[k] += up(m[k]) * F
    for k in KINDS:   # tail x > XMAX: W(s) <= e^{4(s+a)}
        sm = arb(0)
        for c in YCELLS:
            v = c['f'][k] * (c['yhi'] / fa(yc)) ** 4
            sm = v if v.upper() > sm.upper() else sm
        tot[k] += up(sm * (4 * AW).exp() * (-4 * fa(XMAX)).exp() / 4)
    res = {('Sigma_in' if k == 'inn' else 'Sigma_E' if k == 'E' else 'Sigma_X' if k == 'X' else 'Sigma_rs2'): up(tot[k] / CM) for k in KINDS}
    a_ = fa(yc)
    lbS, ubS, _ = bb_sup(lambda c0, c1: up(Dy(fa(c0)) * phy(fa(c0)) * fa(c1) / 28 * W((fa(c1) / a_).log())),
                         lambda x: Dy(fa(x)) * phy(fa(x)) * fa(x) / 28 * W((fa(x) / a_).log()), Fr(28), Fr(56), rtol=Fr(1, 10 ** 11))
    res['S_X'] = ubS
    res['S_X_lb'] = lbS
    return res


SWP = {}
YCS = sorted(set([Fr(56)] + [c[0] for c in CELLS]))
for yc in YCS:
    SWP[yc] = sweeps(yc)
    skey = str(yc).replace('/', 'o')
    st_key = str(yc)
    stored = CU_['sweeps']['per_yc'].get(st_key)
    for nm in ('Sigma_in', 'Sigma_E', 'S_X', 'Sigma_X', 'Sigma_rs2'):
        sv = None if stored is None else stored[nm]
        pv = None
        if yc == 56:
            pv = dict(Sigma_in='5.0892', Sigma_E='0.30846', S_X='1.5243', Sigma_X='3.0081', Sigma_rs2='4.3350e-3')[nm]
        cmp_up('U09.%s.%s' % (skey, nm), '%s at y_c = %s' % (nm, yc), 'LU:204-210', 'c' if nm != 'Sigma_rs2' else 'c (uses imported G22)',
               SWP[yc][nm], stored=(None if sv is None else fa(Fr(sv))), paper=pv, key='sweeps.yc%s.%s' % (skey, nm),
               lb=SWP[yc].get('S_X_lb') if nm == 'S_X' else None,
               inputs_note=('Ghat_22 imported (UNVERIFIED)' if nm == 'Sigma_rs2' else ''),
               status_ok=('PASS-COND' if nm == 'Sigma_rs2' else 'PASS'))
    print('[cert5]   sweeps y_c=%s done (%.1fs)' % (yc, time.time() - T0), flush=True)

# ====================================================================== D. rates, absorber, Gamma(Theta phi) (conditional on imported Ghat / Gamma(Theta))
G22 = GH_IMP[2][2]
rm = (1 - 4 * ABAR) * arb(56) ** 4 / (G22 * (KB / 28).exp())
cmp_lo('U10a', '(R2) margin (1-4abar)56^4/(G22 e^{K_b/28}) >= 28.231', '(U2)', 'b | Ghat', rm, stored=CU_['rate_margin']['arb'],
       paper='28.231', key='rates.R2_margin', inputs_note='Ghat_22 imported (UNVERIFIED)', status_ok='PASS-COND')
r2ok = le(G22 * (1 + G / arb(56) ** 4) * (KB / 28).exp(), (1 - 4 * ABAR) * G)
row('U10b', '(R2) (1-4abar) g >= G22 (1 + g 56^-4) e^{K_b/28}', '(U2)', 'b | Ghat', 'PASS-COND' if r2ok else 'FAIL',
    note='Ghat_22 imported (UNVERIFIED)')
SURP = []
for k_ in (0, 1):
    mk = (1 - 4 * ABAR) * G / (GH_IMP[k_][k_] * D28p)
    SURP.append(lo((1 - 4 * ABAR) * G - GH_IMP[k_][k_] * D28p))
    cmp_lo('U10c.%d' % k_, '(R<2) margin level %d >= %s' % (k_, ['4.432', '6.697'][k_]), '(U2)', 'b | Ghat', mk,
           stored=CU_['R_lt2_margin'][k_]['arb'], paper=['4.432', '6.697'][k_], key='rates.Rlt2_margin_%d' % k_,
           inputs_note='Ghat imported (UNVERIFIED)', status_ok='PASS-COND')
GAM1 = up(parse(U1G['weight']['Theta']['Gamma'][0]))   # Gamma_1(Theta) <= 4 + 5.4e-22, imported
C2b = GAM1 + 4
absf = CM * KB / (2 * BBAR * (C2b + KB / 28))
cmp_lo('U11', 'b-absorber c^- K_b >= 2 bbar (C_2 + K_b/28): factor >= 71', 'LU:122', 'b | Gamma_1', absf, paper='71', key='rates.b_absorber_factor',
       inputs_note='Gamma_1(Theta) imported (UNVERIFIED)', status_ok='PASS-COND')
BDEN = lo(CM * KB - BBAR * (GAM1 + 1 + KB / 28))
# Leibniz: Gamma_m(Theta phi) <= sum_k C(m,k) Gamma_k(Theta) phi_{m-k}, phi'/phi = -beta, beta = K_b e^{-s} <= K_b/28
beta = KB / 28
phis = [arb(1), beta, beta ** 2 + beta, beta ** 3 + 3 * beta ** 2 + beta]
GT = [arb(1)] + [up(parse(U1G['weight']['Theta']['Gamma'][m])) for m in range(3)]
for m in (1, 2, 3):
    gm = sum((arb(int(sp.binomial(m, k_))) * GT[k_] * phis[m - k_] for k_ in range(m + 1)), arb(0))
    cmp_up('U12.%d' % m, 'Gamma_%d(Theta phi) by Leibniz from Gamma(Theta)' % m, 'LU:139', 'b | Gamma(Theta)', gm,
           stored=CU_['Gamma'][m - 1]['arb'], paper=['4.0000358', '16.000322', '64.00218'][m - 1], key='weight.Gamma_Thetaphi_%d' % m,
           inputs_note='Gamma_m(Theta) imported (UNVERIFIED: 2-D sup over (s, sigma) not recomputed)', status_ok='PASS-COND')
print('[cert5] rates done (%.1fs)' % (time.time() - T0), flush=True)

# ====================================================================== E. Lemma N, (K1) by rule (R-sup), C0, C1
BH = [fa(Fr(x)) for x in CU_['supersolution']['Bhat']]       # the certified constant B^ (exact doubles)
BHF = [fa(Fr(x)) for x in CU_['ufine']['Bhat']]
NIII = [up(parse(x)) for x in CZ['n_III']]
N2 = [up(2 * ((2 * BH[k_] / WMIN).sqrt() + P ** k_ * CDU * (P * arb(700).log()).exp() * ELL.sqrt()) ** 2 + NIII[k_]) for k_ in range(3)]
for k_ in range(3):
    cmp_up('U13.%d' % k_, 'Lemma N: Nbar^2_%d at beta = 2, B^' % k_, 'LU:67,72', 'b | n_III', N2[k_], stored=CU_['supersolution']['N2'][k_]['arb'],
           paper=['0.071471', '0.33011', '5.0426'][k_], key='lemmaN.N2bar_%d' % k_,
           inputs_note='n_III (CERT-Z, zone III, Lemma O) imported (UNVERIFIED)', status_ok='PASS-COND')
S_ = AI['res']['tight']
N2REF = [fa(x) for x in S_['N2_ref']]
okN = all(le(N2[k_], 4 * N2REF[k_]) for k_ in range(3))
row('U13.4', 'Nbar^2 <= 4 x N2_ref (domination of SA_4)', 'LU:72', 'b', 'PASS-COND' if okN else 'FAIL',
    mine=[ustr(N2[k_] / (4 * N2REF[k_]), 4) for k_ in range(3)], note='ratios Nbar^2/(4 N2_ref)')
A0R = [up(parse(x)) for x in S_['A0_Rsup']]
FGR = [up(parse(x)) for x in S_['Fg']]
KO = [[up(parse(x)) for x in rw] for rw in S_['kappa_o']]
GP = [lo(parse(x)) for x in S_['gp']]
EA0 = [up(parse(x)) for x in S_['EA0']]
GHC = [[up(parse(x)) for x in rw] for rw in AI['interface28']['Ghat_core']]
DSRC = [up(parse(x)) for x in S_['Dsrc']]
RX = [fa(x) for x in S_['r_export']]
AC = lo(parse(S_['amin_c']))
C10 = [up(parse(x)) for x in S_['C1_0']]
EAc = []
for j in range(3):
    cpl = sum((GHC[j][k_] * arb(28) ** -4 * (EAc[k_] - EA0[k_]) for k_ in range(j)), arb(0))
    Aj = A0R[j] + (sum((KO[j][k_] * N2[k_] for k_ in range(3)), arb(0)) + cpl) / GP[j]
    EAc.append(up(Aj + 2 * FGR[j] ** 2 + 2 * FGR[j] * (Aj + FGR[j] ** 2).sqrt()))
EAH = [fa(Fr(x['double'])) for x in CU_['supersolution']['EA']]   # the certified E^ := the stored doubles (as used by Prop. U)
for j in range(3):
    cmp_up('U14.%d' % j, '(K1) A_%d(2) <= E^_%d by rule (R-sup)' % (j, j), 'LU:113,117,127', 'b | (A)-interface', EAc[j],
           stored=EAH[j], paper=['1.2004e-6', '1.0442e-4', '0.056789'][j], key='K1.A2_%d' % j,
           inputs_note='A-interface keys A0_Rsup, Fg, kappa_o, gp, EA0, Ghat_core imported (Lemma S(A) chain, UNVERIFIED here)',
           status_ok='PASS-COND')
C0 = [up((EAH[k_] + DSRC[k_]) / (RX[k_] * AC)) for k_ in range(2)]
C1 = [up(C10[k_] + sum((KO[k_][i] * N2[i] for i in range(3)), arb(0)) / (RX[k_] * AC)) for k_ in range(2)]
for k_ in range(2):
    cmp_up('U15a.%d' % k_, 'C0_%d = (E^_k + Dsrc_k)/(r_k a_c)' % k_, 'LU:187', 'b | (A)', C0[k_], stored=CU_['supersolution']['C0'][k_]['arb'],
           paper=['1.1328e-6', '1.6626e-4'][k_], key='lemmaD.C0_%d' % k_, inputs_note='Dsrc, r, a_c imported', status_ok='PASS-COND')
    cmp_up('U15b.%d' % k_, 'C1_%d = C1^0 + sum kappa^o Nbar^2/(r a_c)' % k_, 'LU:193', 'b | (A)', C1[k_], stored=CU_['supersolution']['C1'][k_]['arb'],
           paper=['1.5226e-9', '5.5258e-8'][k_], key='lemmaD.C1_%d' % k_, inputs_note='C1_0, kappa^o imported', status_ok='PASS-COND')

# ====================================================================== F. Prop. U sum B_j per centre; (K2), U-fine, (K3)
KT = {int(j): {int(k_): fa(Fr(v)) for k_, v in d.items()} for j, d in U2K['K_aug'].items()}
for j in range(3):
    for k_ in KT[j]:
        assert Fr(CU_['K'][str(j)][str(k_)]) == Fr(U2K['K_aug'][str(j)][str(k_)])
FOOTW = [up(parse(U2K['foot'][str(j)]['footw'])) for j in range(3)]
C33, C223 = up(parse(U2K['c33'])), up(parse(U2K['c223']))
DR = [up(parse(x)) for x in CZ['DeltaR']]
NSQ = [up(parse(x)) for x in CZ['DeltaR_detail']['N_sq']]
DRB = [up(8 * BBAR * (fa('1.875') / ELL) / (253 * (1 - 4 * ABAR)) * Dy(arb(253)) * phy(arb(253)) * NSQ[j]) for j in range(3)]
for j in range(3):
    cmp_up('U16.%d' % j, 'Delta^{R,b}_%d = 8 bbar sup|chi\'|/(r_chi(1-4abar)) sup(D phi) N_j^2' % j, 'LU:129', 'b | N^2', DRB[j],
           stored=CZ['DeltaR_b'][j]['arb'], paper=['2.60e-12', '3.18e-9', '4.25e-8'][j], key='outer.DeltaR_b_%d' % j,
           inputs_note='N_j^2 (CERT-Z) imported (UNVERIFIED); sup(D phi) = D(253)phi(253) at g = 361147', status_ok='PASS-COND')
DRT = [up(DR[j] * Dy(arb(253)) * phy(arb(253)) + DRB[j]) for j in range(3)]
dU = [up((P ** j * CDU * (P * LN56).exp()) ** 2 * LN2) for j in range(3)]


def centre(yc, launch, phi, parts=False):
    sw = SWP[yc]
    J = up(arb(28) ** -4 * sw['Sigma_E'])
    Ek = [up((EAH[j].sqrt() + dU[j].sqrt()) ** 2) for j in range(3)]
    Dk = [up(sw['S_X'] * C0[k_] + C1[k_] * sw['Sigma_X']) for k_ in range(2)]
    X = {1: up(J * Ek[1])}
    x2a, x2b = J * Ek[2], (Dk[0].sqrt() + (J * P ** 4 * dU[0]).sqrt()) ** 2
    X[2] = up(x2a) if x2a.upper() <= x2b.upper() else up(x2b)
    X[3] = up((Dk[1].sqrt() + (J * P ** 6 * dU[0]).sqrt()) ** 2)
    JF = up(J * Ek[2])
    JG = up(2 * (X[3] + LMAX ** 2 * JF / 4))
    P2 = up(2 * RR * D28p * Ek[2])
    S33 = up(C33 * P2.sqrt() * (JF / LN2.sqrt() + arb(2).sqrt() * (JF ** 3 * JG).sqrt().sqrt()))
    T223 = up(C223 * (P2 * (JF / LN2 + 2 * (JF * JG).sqrt())).sqrt() * X[3].sqrt())
    B = []
    PT = []
    for j in range(3):
        d = dict(launch=launch[j], inflow=CPB * sw['Sigma_in'] * Ek[j],
                 rampE=sum((KT[j][k_] * J * Ek[k_] for k_ in KT[j] if k_ <= j), arb(0)),
                 rampX=sum((KT[j][k_] * X[k_] for k_ in KT[j] if k_ > j), arb(0)),
                 rs=(sw['Sigma_rs2'] * Ek[2] if j == 2 else arb(0)),
                 foot=(FOOTW[j] * JF if j >= 1 else arb(0)), S33=(S33 if j == 2 else arb(0)), T223=(T223 if j == 2 else arb(0)),
                 coupling=sum((GH_IMP[j][k_] * (J * Ek[k_] + D28p * B[k_] / SURP[k_]) for k_ in range(j)), arb(0)),
                 b=(BBAR * B[1] / BDEN if j == 2 else arb(0)), outer=DRT[j])
        tot = sum(d.values(), arb(0))
        B.append(up((tot.sqrt() + phi[j]) ** 2))
        d['forcing_Phi'] = phi[j]
        PT.append(d)
    return (B, PT, dict(Dk=Dk, J=J, Ek=Ek)) if parts else B


late_launch = [up(((CAD * EAH[j]).sqrt() + DIN[j].sqrt()) ** 2 + QD * 2 * BH[j]) for j in range(3)]
BL, PL, INFO = centre(Fr(56), late_launch, PHI56, parts=True)
for k_ in range(2):
    cmp_up('U17.%d' % k_, 'data term D_%d = S_X C0 + C1 Sigma_X (late)' % k_, 'LU:217', 'b', INFO['Dk'][k_],
           stored=CU_['data_terms_late']['D'][k_], paper=['1.7312e-6', '2.5358e-4'][k_], key='propU.late.D_%d' % k_, status_ok='PASS-COND',
           inputs_note='C0, C1 from U15')
BCELL = {}
for c in CELLS:
    l2, l3 = LAUNCH[c]
    BCELL[c] = centre(c[0], [up(l2 * H2[j] + l3 * H3[j]) for j in range(3)], Phi_of(c[0]))
IMPORTS_K2 = ('Ghat, K, footw, c33, c223 (u1_ghat/u2_K), DeltaR, N^2, n_III (CERT-Z), E^ and the (A)-interface (CERT-A) imported; '
              'everything else recomputed here')
worst = None
allok = True
for nm, Bc in [('late', BL)] + [(CELLKEY(c), BCELL[c]) for c in CELLS]:
    for j in range(3):
        ok = le(Bc[j], BH[j])
        allok &= ok
        slack = BH[j] / Bc[j]
        if worst is None or slack.lower() < worst[0].lower():
            worst = (slack, nm, j)
        record('propU.%s.B_%d' % (nm, j), Bc[j], 'up', 'PASS-COND' if ok else 'FAIL', note=IMPORTS_K2)
row('U18', '(K2) U_j(2) = B_j(centre) <= B^_j for the late centre and all 18 present cells of [56,253]', 'LU:118,127,456', 'c | tables',
    'PASS-COND' if allok else 'FAIL', mine='min B^/B = %s at %s level %d' % (lstr(worst[0], 8), worst[1], worst[2]),
    stored='B^ = (%s)' % ', '.join(repr(x) for x in CU_['supersolution']['Bhat']), note=IMPORTS_K2)
row('U18b', 'certified B^ <= Lean hBh (4.8735e-6, 5.5941e-4, 0.36712)', 'B3bcStrict.lean:296', 'b',
    'PASS' if all(le(BH[j], fa(v)) for j, v in enumerate(('4.8735e-6', '5.5941e-4', '0.36712'))) else 'FAIL')
for j in range(3):
    record('Bhat.B_%d' % j, BH[j], 'up', 'PASS-COND', note='the certified constant B^ (CERT-U supersolution.Bhat); (K2) checked in propU.*')
# U-fine
UF = [None] * 3
for c in CELLS:
    if c[0] >= 150 and c[1] <= Fr(16867, 100):
        for j in range(3):
            UF[j] = BCELL[c][j] if UF[j] is None or BCELL[c][j].upper() > UF[j].upper() else UF[j]
for j in range(3):
    cmp_up('U19.%d' % j, 'U-fine B^fine_%d = max of B_j over cells [150,159],[159,168.67]' % j, 'LU:474-477', 'c | tables', UF[j],
           stored=BHF[j], paper=['4.8722e-6', '2.6267e-4', '0.025848'][j], key='ufine.Bfine_%d' % j, inputs_note=IMPORTS_K2,
           status_ok='PASS-COND')


def S01(B):
    S0 = (B[0] / (WMIN * ELL) + 2 * (B[0] * B[1]).sqrt() / WMIN).sqrt()
    S1 = (B[1] / (WMIN * ELL) + 2 * (B[1] * B[2]).sqrt() / WMIN).sqrt()
    return up(S0), up(S1)


S0l, S1l = S01(BL)
Ul = U1(84)
mins = dict(M0=[], M1=[], M0z=[])
k3ok = True
for nm, Bc, Ub in [('late', BL, Ul)] + [(CELLKEY(c), BCELL[c], U1(Fr(3, 2) * c[1])) for c in CELLS if c[1] <= Fr(16867, 100)]:
    S0, S1 = S01(Bc)
    m0, m1, m0z = lo(M0B / (Ub + S0)), lo(M1B / (P * Ub + S1)), lo(M0ZB / S0)
    k3ok &= bool(m0 > 1 and m1 > 1 and m0z > 1)
    if nm != 'late':
        mins['M0'].append((m0, nm))
        mins['M1'].append((m1, nm))
        mins['M0z'].append((m0z, nm))
    else:
        cmp_lo('U20.late.M0', '(K3) late window M0 margin 0.15/(U(84)+S0)', 'LU:127', 'c | tables', m0, stored=CU_['margins']['late_M0']['arb'],
               paper='4.893', key='K3.late.M0', status_ok='PASS-COND', inputs_note=IMPORTS_K2)
        cmp_lo('U20.late.M1', '(K3) late window M1 margin 0.52/(pU(84)+S1)', 'LU:127', 'c | tables', m1, stored=CU_['margins']['late_M1']['arb'],
               paper='2.353', key='K3.late.M1', status_ok='PASS-COND')
        cmp_lo('U20.late.M0z', '(K3) late window M0z margin 0.16/S0', 'LU:127', 'c | tables', m0z, stored=CU_['margins']['late_M0z']['arb'],
               paper='12.99', key='K3.late.M0z', status_ok='PASS-COND')
for nm_, pv, sk in (('M0', '2.225', 'present_M0_min'), ('M1', '2.770', 'present_M1_min'), ('M0z', '14.37', 'present_M0z_min')):
    mn = min(mins[nm_], key=lambda t: t[0].lower())
    cmp_lo('U20.present.%s' % nm_, '(K3) min over present cells of [56,168.67]: %s margin (at %s)' % (nm_, mn[1]), 'LU:127', 'c | tables', mn[0],
           stored=repr(CU_['margins'][sk]['value']), paper=pv, key='K3.present_min.%s' % nm_, status_ok='PASS-COND')
row('U20', '(K3) all window margins > 1 (late + present cells of [56,168.67])', 'LU:119', 'c | tables', 'PASS-COND' if k3ok else 'FAIL')
S0h, S1h = S01([2 * x for x in BH])
cmp_up('U21a', 'M1z check zones I/II: S_1(2B^) <= 0.28593 <= M1z = 0.534', 'LU:254,356', 'b', S1h,
       stored=repr(CU_['supersolution']['M1z_hyp_check']['zones_I_II']['S1_2Bhat']), paper='0.28593', key='M1z.S1_2Bhat')
b1 = up(parse(CZ['box_III_380']['b1']))
z1III = up(b1 + P * U1(fa('379.5')))
cmp_up('U21b', 'M1z check zone III: b1 + p U1(379.5) <= 0.50786', 'LU:254', 'b | Z1', z1III,
       stored=repr(CU_['supersolution']['M1z_hyp_check']['zone_III']['b1_plus_pU1']), paper='0.50786', key='M1z.zoneIII',
       inputs_note='b1 (CERT-Z box_III_380, Lemma O) imported (UNVERIFIED)', status_ok='PASS-COND')
core = up(fa('0.52') + P * U1(60) + P * CDU * (P * arb(60).log()).exp())
cmp_up('U21c', 'M1z check core: 0.52 + p U1(60) + p c_dU 60^p < 0.534', 'LU:356', 'b', core, paper='0.534', key='M1z.core')
TAU3 = up((arb(700) / 253).log() / CM)
cmp_up('U22', 'tau_III = ln(700/r_chi)/c^- <= 4.0708', 'LU:370', 'b', TAU3, stored=CZ['tau_III']['arb'], paper='4.0708', key='zone3.tau_III')
print('[cert5] assembly done (%.1fs)' % (time.time() - T0), flush=True)

# ====================================================================== G. U-fine -> ray-to-cylinder numbers (zone3.py formulas, LU:475)
Eu = [x / WMIN for x in BHF]
S0f = up((Eu[0] / ELL + 2 * (Eu[0] * Eu[1]).sqrt()).sqrt())
S1f = up((Eu[1] / ELL + 2 * (Eu[1] * Eu[2]).sqrt()).sqrt())
s0 = fa('0.08')   # (H5) hand-off cone slope [hyp]
WINF = [(fa(150), fa(225), fa(150), fa(253) / fa('1.5')), (fa(253) / fa('1.5'), fa(253), fa(253) / fa('1.5'), fa(253))]
ws = [dict(y0=y0, y1=y1, F0=U1(yb) + S0f, D1=P * U1(yb) + S1f, Ub=U1(yb)) for (_, yb, y0, y1) in WINF]
Lc = arb(50)
K2u = max((Lc * w['D1'] / w['y0'] for w in ws), key=lambda v: v.upper())
s_str = (s0.atan() + 2 * S0f).tan()
K2c = up((1 + s_str ** 2) ** fa('1.5') * K2u)
F0s = max((w['F0'] for w in ws), key=lambda v: v.upper())
acc = arb(0)
for w in ws:
    pw = ((w['y0'] ** -3 - w['y1'] ** -3) / 3).sqrt()
    nw = w['y0'] ** fa('-1.5') * (Eu[2].sqrt() + Eu[1].sqrt()) + ((P * P - P) * w['Ub'] + 3 * (w['F0'] + s_str) * w['D1'] ** 2) * pw
    acc += nw ** 2
K3s = up((1 + s_str ** 2) ** 2 * (1 + F0s ** 2) ** fa('0.25') * Lc ** fa('1.5') * acc.sqrt())
HZ = CZ['cone_family']['H6']['at_Bhat_ref']
NOTE_Z = 'formula re-implemented from zone3.py l.150-207 (paper LU:475 quotes only the result); s0 = 0.08 is (H5) [hyp]; input B^fine'
cmp_up('U23a', 'U-fine K2 (no frame factor) <= 0.046957', 'LU:475', 'b', up(K2u), stored=repr(CZ['ufine']['K2_at_Bhat_ref']), paper='0.046957',
       key='zone3.ufine_K2', inputs_note=NOTE_Z, status_ok='PASS-COND')
cmp_up('U23b', 'cone slope.ufine = tan(atan s0 + 2 S0(B^fine))', 'LO:79-94', 'b', up(s_str), stored=repr(HZ['cone']['slope']['ufine']),
       key='zone3.cone_slope_ufine', inputs_note=NOTE_Z, status_ok='PASS-COND')
cmp_up('U23c', 'cone K2.ufine = (1+s^2)^{3/2} K2', 'LO:82', 'b', K2c, stored=repr(HZ['cone']['K2']['ufine']), key='zone3.cone_K2_ufine',
       inputs_note=NOTE_Z, status_ok='PASS-COND')
cmp_up('U23d', 'cone K3.parts.ufine (strip part) <= 0.054146', 'LU:475', 'b', K3s, stored=repr(HZ['cone']['K3']['parts']['ufine']),
       paper='0.054146', key='zone3.cone_K3_strip_ufine', inputs_note=NOTE_Z, status_ok='PASS-COND')

# ====================================================================== G2. the proposed NumU literal set suffices for (K2) and U-fine
# Every recomputed input of the Prop. U sum is replaced by a 6-significant-digit outward decimal (the literals proposed for
# `NumU` in README.md), the imported tables likewise, and (K2) / U-fine are re-checked with these literals only.


def r6(x):
    return fa(Fr(ustr(x, 6)))


def l6(x):
    return fa(Fr(lstr(x, 6)))


NUMU = {}


def lit(name, x, f=r6):
    v = f(x)
    NUMU[name] = (ustr(x, 6) if f is r6 else lstr(x, 6))
    return v


SWP_ = SWP
SWP = {}
for yc, d in SWP_.items():
    nm = str(yc).replace('/', 'o')
    SWP[yc] = {k: lit('sweep_%s_yc%s' % (k, nm), v) for k, v in d.items() if k != 'S_X_lb'}
LMAX = lit('L_max', LMAX)
RR = lit('R_ratio', RR)
D28p = lit('D28phi28', D28p)
CDU6 = fa('1.46343e-8')
dU = [lit('deltaU_%d' % j, up((P ** j * CDU6 * (P * LN56).exp()) ** 2 * LN2)) for j in range(3)]
CAD = lit('CA_D', CAD)
QD = lit('qD', QD)
DIN = [lit('Delta_in_%d' % j, DIN[j]) for j in range(3)]
C0 = [lit('C0_%d' % k_, C0[k_]) for k_ in range(2)]
C1 = [lit('C1_%d' % k_, C1[k_]) for k_ in range(2)]
DRT = [lit('outer_%d' % j, DRT[j]) for j in range(3)]
C33, C223 = lit('c33', C33), lit('c223', C223)
FOOTW = [lit('footw_%d' % j, FOOTW[j]) for j in range(3)]
KT = {j: {k_: lit('K_%d%d' % (j, k_), v) for k_, v in d.items()} for j, d in KT.items()}
GH_IMP = [[lit('Ghat_%d%d' % (j, k_), GH_IMP[j][k_]) for k_ in range(j + 1)] for j in range(3)]
SURP = [l6((1 - 4 * ABAR) * G - GH_IMP[k_][k_] * D28p) for k_ in (0, 1)]
BDEN = l6(CM * KB - BBAR * (GAM1 + 1 + KB / 28))
IW6 = lit('int_W_em2s', IW)
EAH = [lit('EA_%d' % j, EAH[j]) for j in range(3)]
OK6 = True
late6 = [up(((CAD * EAH[j]).sqrt() + DIN[j].sqrt()) ** 2 + QD * 2 * BH[j]) for j in range(3)]
PHI6 = {yc: [lit('Phi_%d_yc%s' % (j, str(yc).replace('/', 'o')), v) for j, v in enumerate(Phi_of(yc))] for yc in YCS}
B6 = {'late': centre(Fr(56), late6, PHI6[Fr(56)])}
for c in CELLS:
    l2, l3 = LAUNCH[c]
    l2, l3 = lit('c2_%s' % CELLKEY(c), l2), lit('c3_%s' % CELLKEY(c), l3)
    B6[CELLKEY(c)] = centre(c[0], [up(l2 * H2[j] + l3 * H3[j]) for j in range(3)], PHI6[c[0]])
OK6 = all(le(B6[n][j], BH[j]) for n in B6 for j in range(3))
w6 = min(((BH[j] / B6[n][j]).lower(), n, j) for n in B6 for j in range(3))
row('U24', '(K2) re-checked with the 6-digit NumU literals only', 'README NumU', 'b', 'PASS-COND' if OK6 else 'FAIL',
    mine='min B^/B = %s at %s level %d' % (w6[0].str(8, radius=False), w6[1], w6[2]), note=IMPORTS_K2)
UF6 = [max((B6[CELLKEY(c)][j] for c in CELLS if c[0] >= 150 and c[1] <= Fr(16867, 100)), key=lambda v: v.upper()) for j in range(3)]
okf6 = all(le(UF6[j], fa(v)) for j, v in enumerate(('4.8722e-6', '2.6267e-4', '0.025848')))
row('U25', 'U-fine re-checked with the 6-digit NumU literals: B_j <= Lean BhFine', 'README NumU', 'b', 'PASS-COND' if okf6 else 'FAIL',
    mine=[ustr(x, 6) for x in UF6])
OUT['numU_literals'] = dict(note='6-significant-digit outward decimals of every input of the Prop. U sum (upper bounds); '
                                 '(K2) and U-fine re-checked with exactly these (rows U24, U25). Keys of imported tables '
                                 '(Ghat, K, footw, c33, c223, outer, C0, C1) are NOT certified by this verifier.', values=NUMU)
print('[cert5] NumU literal re-check done (%.1fs)' % (time.time() - T0), flush=True)

# ====================================================================== H. UNVERIFIED facts: provenance / paper-vs-certificate consistency
PAPER_VS = [  # (id, name, stored arb/number, paper decimal, dir, reason not recomputed)
    ('V01', 'Ghat_00', CU_['Ghat'][0][0], '51322.6', 'up', 'T_GHAT'), ('V02', 'Ghat_11', CU_['Ghat'][1][1], '33962.9', 'up', 'T_GHAT'),
    ('V03', 'Ghat_22', CU_['Ghat'][2][2], '348341.1', 'up', 'T_GHAT'), ('V04', 'Ghat_10', CU_['Ghat'][1][0], '4.938', 'up', 'T_GHAT'),
    ('V05', 'Ghat_20', CU_['Ghat'][2][0], '27.984', 'up', 'T_GHAT'), ('V06', 'Ghat_21', CU_['Ghat'][2][1], '458.53', 'up', 'T_GHAT'),
    ('V07', 'K_00', CU_['K']['0']['0'], '8034.21', 'up', 'T_K'), ('V08', 'K_01', CU_['K']['0']['1'], '724.89', 'up', 'T_K'),
    ('V09', 'K_10', CU_['K']['1']['0'], '0.08152', 'up', 'T_K'), ('V10', 'K_11', CU_['K']['1']['1'], '6336.94', 'up', 'T_K'),
    ('V11', 'K_12', CU_['K']['1']['2'], '545.59', 'up', 'T_K'), ('V12', 'K_13', CU_['K']['1']['3'], '0.58700', 'up', 'T_K'),
    ('V13', 'K_20', CU_['K']['2']['0'], '0.87186', 'up', 'T_K'), ('V14', 'K_21', CU_['K']['2']['1'], '528.62', 'up', 'T_K'),
    ('V15', 'K_22', CU_['K']['2']['2'], '23425.98', 'up', 'T_K'), ('V16', 'K_23', CU_['K']['2']['3'], '555.62', 'up', 'T_K'),
    ('V17', 'footw_1', CU_['footw'][1], '2.6361', 'up', 'T_K'), ('V18', 'footw_2', CU_['footw'][2], '2663.3', 'up', 'T_K'),
    ('V19', 'c33', CU_['c33'], '108.02', 'up', 'T_K'), ('V20', 'c223', CU_['c223'], '7.3284', 'up', 'T_K'),
    ('V21', 'Gamma_1(Theta) - 4 <= 5.4e-22', U1G['weight']['Theta']['Gamma'][0], '4.00000000000000000000054', 'up', 'T_GAM'),
    ('V22', 'kappa~ (Theta phi)', CU_['kappa'], '8.0000358', 'up', 'T_GAM'), ('V23', 'kappa~_2 (Theta phi)', CU_['kappa2'], '64.00061', 'up', 'T_GAM'),
    ('V24', 'Y_next primary_0', U1G['cases']['primary']['Y_next'][0], '457.092', 'up', 'T_GHAT'),
    ('V25', 'Y_next primary_1', U1G['cases']['primary']['Y_next'][1], '356.940', 'up', 'T_GHAT'),
    ('V26', 'Y_next primary_2', U1G['cases']['primary']['Y_next'][2], '1320.220', 'up', 'T_GHAT'),
    ('V27', 'outer-ramp N^2_0', CZ['DeltaR_detail']['N_sq'][0], '8.280e-5', 'up', 'T_Z'), ('V28', 'N^2_1', CZ['DeltaR_detail']['N_sq'][1], '0.10149', 'up', 'T_Z'),
    ('V29', 'N^2_2', CZ['DeltaR_detail']['N_sq'][2], '1.3567', 'up', 'T_Z'), ('V30', 'N^2_3', CZ['DeltaR_detail']['N_sq'][3], '25350', 'up', 'T_Z'),
    ('V31', 'Z1 b0', CZ['box_III_380']['b0'], '0.10032', 'up', 'T_Z'), ('V32', 'Z1 b1', CZ['box_III_380']['b1'], '0.41974', 'up', 'T_Z'),
    ('V33', 'Z1 bz', CZ['box_III_380']['bz'], '0.014291', 'up', 'T_Z'),
    ('V34', 'DeltaR_0', CZ['DeltaR'][0], '4.4986e-8', 'up', 'T_Z'), ('V35', 'DeltaR_1', CZ['DeltaR'][1], '6.7972e-6', 'up', 'T_Z'),
    ('V36', 'DeltaR_2', CZ['DeltaR'][2], '0.011480', 'up', 'T_Z'),
    ('V37', 'n_III_0', CZ['n_III'][0], '0.071444', 'up', 'T_Z'), ('V38', 'n_III_1', CZ['n_III'][1], '0.32707', 'up', 'T_Z'),
    ('V39', 'n_III_2', CZ['n_III'][2], '3.0445', 'up', 'T_Z'),
    ('V40', 'E^_0 (=A(2), certified)', CU_['supersolution']['EA'][0], '1.2004e-6', 'up', 'T_A'),
    ('V41', 'E^_1', CU_['supersolution']['EA'][1], '1.0442e-4', 'up', 'T_A'), ('V42', 'E^_2', CU_['supersolution']['EA'][2], '0.056789', 'up', 'T_A'),
    ('V43', 'abar = bbar (D1 verifier)', CU_['inputs']['abar'], '2.14039e-7', 'up', 'T_D1'),
    ('V44', 'bbeta (D1 verifier)', CU_['inputs']['betabar'], '2.35488e-9', 'up', 'T_D1'),
]
REASON = dict(
    T_GHAT='Ghat/Y_next need the exact divergence-form tables of (A) (tables_exact.pkl) and the L4_general_weight.md class '
           'weights; not re-derived in this pass',
    T_K='K/footw/c33/c223: branch-and-bound over the (A) tables (u2_K.py) with g in [3e5,6.4e5]; not re-derived in this pass',
    T_GAM='Gamma_m(Theta), kappa~, kappa~_2: 2-D sup over (s, sigma) with infinite tails; not re-derived (only the phi-Leibniz step, U12)',
    T_Z='zone III (D5a): Lemma O members, ramp_U.py outer K^o tables; outside Lemma U proper; not re-derived',
    T_A='Lemma S(A) chain output (A_interface.json); only the (R-sup) rule is re-applied (U14)',
    T_D1='D1 verifier outputs: hypotheses (U6) of Prop. U, not Lemma U facts',
)
for fid, nm, sv, pv, dr, rs in PAPER_VS:
    if isinstance(sv, (int, float)) or (isinstance(sv, str) and not sv.startswith('[')):   # numbers / decimal strings: exact
        sq = Fr(sv) if isinstance(sv, str) else Fr(repr(sv))
        ok = (sq <= Fr(pv)) if dr == 'up' else (sq >= Fr(pv))
        S = fa(sq)
    else:
        S = parse(sv)
        ok = le(S, fa(pv)) if dr == 'up' else le(fa(pv), S)
    row(fid, nm, 'tab:cert', 'c', 'UNVERIFIED' if ok else 'FAIL', mine='-', stored='%s / paper %s' % (ustr(S, 10), pv),
        note=REASON[rs] + ('' if ok else ' ; PAPER VALUE IS NOT A VALID ROUNDING OF THE STORED VALUE'))
# CERT-U copies of the u1/u2/zone3 tables are byte-consistent
cons = (all(parse(CU_['Ghat'][j][k_]).overlaps(parse(U1G['cases']['primary']['Ghat'][j][k_])) for j in range(3) for k_ in range(j + 1))
        and all(Fr(CU_['inputs']['DeltaR'][j]) == Fr(CZ['DeltaR'][j]['double']) for j in range(3)))
row('V45', 'CERT-U copies of Ghat (u1_ghat) and DeltaR (CERT-Z) agree with their sources', '-', '-', 'PASS' if cons else 'FAIL')

# ====================================================================== I. Lean literals against the verified / stored values
LEAN = [  # (file:line, literal(s), quantity, our/stored arb, dir)
    ('LemmaU/Weight.lean:21 wminU', '0.73492', WMIN, 'down'),
    ('LemmaU/Profile.lean:50 cdU_le', '1.46343e-8', CDU, 'up'),
    ('LemmaU/Spec.lean:37 BhFine 0', '4.8722e-6', UF[0], 'up'), ('LemmaU/Spec.lean BhFine 1', '2.6267e-4', UF[1], 'up'),
    ('LemmaU/Spec.lean BhFine 2', '0.025848', UF[2], 'up'),
    ('LemmaU/B3bcStrict.lean:296 hBh 0', '4.8735e-6', BH[0], 'up'), ('hBh 1', '5.5941e-4', BH[1], 'up'), ('hBh 2', '0.36712', BH[2], 'up'),
    ('LemmaU/Spec.lean:44 rampN2 0', '8.280e-5', NSQ[0], 'up'), ('rampN2 1', '0.10149', NSQ[1], 'up'), ('rampN2 2', '1.3567', NSQ[2], 'up'),
    ('rampN2 3', '25350', NSQ[3], 'up'),
    ('LemmaU/Spec.lean zoneIIIBox_input |f|', '0.10032', up(parse(CZ['box_III_380']['b0'])), 'up'),
    ('zoneIIIBox_input |y f_y|', '0.41974', b1, 'up'), ('zoneIIIBox_input |v|', '0.014291', up(parse(CZ['box_III_380']['bz'])), 'up'),
    ('SA/Consts.lean:168 abar', '2.140390000000001e-7', Fr('2.14039e-7'), 'up'), ('SA/Consts.lean:172 betabar', '2.354880000000001e-9', Fr('2.35488e-9'), 'up'),
    ('SA/Consts.lean:381 DL', '3.2224577463e-6', max(abs(Fr('-0.2561532224577463') + Fr('1.0246') / 4), abs(Fr('-0.2561532') + Fr('1.0246') / 4)), 'up'),
    ('B3bcStrict.lean:11 |U1| on r <= 150 lambda_1', '0.0353', U1(150), 'up'),
    ('Closure.lean:51 |U1| on r < 253 lambda_1', '0.06', U1(253), 'up'),
    ('Closure.lean:316 ray_to_cyl slope', '0.1015028', up(s_str), 'up'),
    ('Closure.lean:316 ray_to_cyl K2', '0.0476842', K2c, 'up'),
    ('Closure.lean:316 ray_to_cyl K3 (Closure.lean is deprecated, GAPS)', '0.0541452', K3s, 'up'),
]
for i, (wh, lit, val, dr) in enumerate(LEAN):
    L_ = fa(lit)
    if isinstance(val, Fr):   # exact rational quantity: exact comparison
        ok = (val <= Fr(lit)) if dr == 'up' else (val >= Fr(lit))
        val = fa(val)
    else:
        ok = le(val, L_) if dr == 'up' else le(L_, val)
    known = 'Closure.lean' in wh   # LemmaWStep2Hyp is deprecated (GAPS.md snapshot; SCOPE_LEMMA_U.md 1.4)
    row('L%02d' % (i + 1), 'Lean literal %s = %s (%s bound)' % (wh, lit, dr), 'lean/CWFlow/Hairclip/' + wh.split()[0], '-',
        'PASS' if ok else ('FAIL-KNOWN' if known else 'FAIL'), mine=(ustr(val) if dr == 'up' else lstr(val)), stored=lit,
        note='' if ok else 'Lean literal is on the wrong side of the certified value')

# ====================================================================== output
nfail = sum(r['status'] in ('FAIL', 'INCONCL') for r in ROWS)
OUT_META = dict(
    note='cert5_lemmaU: independent arb (128-bit) re-verification of the Lemma U numeric facts; see README.md. Each leaf '
         '{arb, decimal, double, bound, status}: `bound` up = the quantity is <= decimal (decimal >= arb upper end), lo = >= .',
    generator='certificates/cert5_lemmaU/verify_lemmaU.py', prec=ctx.prec, inputs={k: dict(path=str(v[0].relative_to(ROOT)).replace('\\', '/'),
                                                                                              sha256=SHA.get(k)) for k, v in INPUTS.items()},
    counts={s: sum(r['status'] == s for r in ROWS) for s in ('PASS', 'PASS-COND', 'INCONCL', 'UNVERIFIED', 'FAIL', 'FAIL-KNOWN')},
)
RUNTIME = round(time.time() - T0, 1)
full = dict(meta=OUT_META, **OUT)
full['rows'] = ROWS
(HERE / 'lemmaU_cert.json').write_text(json.dumps(full, indent=1, sort_keys=False) + chr(10), encoding='utf-8', newline=chr(10))

print('\n%-*s %-*s %-*s %-*s %s' % (12, 'id', 64, 'fact', 11, 'status', 24, 'ours', 'stored / paper'))
for r in ROWS:
    print('%-12s %-64s %-11s %-24s %s%s' % (r['id'], r['name'][:64], r['status'], r['mine'][:24], r['stored'][:60],
                                          ('   # ' + r['note']) if r['status'] in ('FAIL', 'INCONCL', 'FAIL-KNOWN') and r['note'] else ''))
print('\ncounts:', OUT_META['counts'], ' runtime %.1fs' % RUNTIME)
print('wrote', (HERE / 'lemmaU_cert.json').relative_to(ROOT))
sys.exit(1 if nfail else 0)
