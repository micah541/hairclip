#!/usr/bin/env python3
"""bhat101: certified re-tune of Lemma U's Bhat by a factor (1 + delta), delta = 1e-2 (fallback 5e-3, 1e-3).

  cd tools && PYTHONHASHSEED=0 nice -n 19 python3 -B retune.py --out ../out/retune_run1.json

Basis: the LU_GATE port (copied verbatim into this directory, gate_core.py = run_gate.py with argparse fixed to the gate's
defaults and the output section removed).  Importing gate_core reruns the whole gate (own Ghat/K/zone III/primitives,
every input sha256 asserted against manifest_v39 or cert5's README hash).  This driver then:

  1. sets Bhat_new = up6((1 + delta) Bhat_cert) (Bhat_cert = U_cert_v36_pass2 supersolution.Bhat, = cert5 BhatLit);
  2. Lemma N at Bhat_new (n_III = max(own, chain)) -> N2sup_new (17-digit outward decimals, the style of SA/Consts.lean);
  3. (K1) in BOTH forms: the gate's (R-sup) with A_interface res.tight (A0_Rsup, Fg, Ghat_core, EA0), and the Lean form
     SAConsts.EhVec / C0of / C1of with the SA/Consts.lean literals (parsed from the repo, exact rationals) and the LeafBox
     witness chain;  -> new Ehat, C0, C1 literals (old literal kept when still valid, else 6 significant digits outward);
  4. the Prop. U closure (K2) at Bhat_new with the 6-digit literal table (the gate's literal_inputs) and the NEW Ehat/C0/C1
     literals (max of the NumU and Lean literal), U-fine, (K3), M1z, Lemma N, b-absorber;
  5. S(A) leaf items (B2', z1 lemma), K6 Lemma D level-0 constants, b3bc (true and Lean routes);
  6. F-2: H6 / ray_to_cyl numbers at Lean BhFine and at the lowered BhFine;  O-1: outer foot at primary class weights;
  7. the literal table (Lean file:line, old, new, enclosure, room) and a cert5-style JSON.
Python only; arb (python-flint, 128 bit, outward) + exact fmpq; no float shortcuts in any certified number."""
import os, sys, json, math, re, argparse, subprocess, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); ap.add_argument('--cert', default=None)
ap.add_argument('--table', default=None); A_ = ap.parse_args()
sys.argv = [sys.argv[0]]          # gate_core does not parse argv
import gate_core as G
from flint import arb, fmpq, ctx
import common as C
from common import Q, A, AD, upf, lof, use, astr
import g_closure as GC, g_prim as GPR
ctx.prec = 128

REPO = C.REPO; LEAN = REPO + '/lean/CWFlow/Hairclip'
STAGE = os.path.dirname(HERE)

# ----------------------------------------------------------------------------------------------- repo inputs (git-pinned)
def git(*a):
    return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True, check=True).stdout.strip()
HEAD = git('rev-parse', 'HEAD')
assert HEAD.startswith('fa9efc4'), HEAD
MANI = {}
for ln in open(use(REPO + '/MANIFEST.tsv', pin_required=False)).read().splitlines()[1:]:
    f = ln.split('\t')
    if len(f) >= 3: MANI[f[2]] = f[0]
LEAN_FILES = ['SA/Consts.lean', 'SA/Statement.lean', 'SA/Defs.lean', 'SAProof/LeafBox.lean', 'SAProof/LeafCore.lean', 'SAProof/Leaf.lean',
              'K6/NumericsK6.lean', 'K6/LemmaD.lean', 'LemmaU/B3bcStrict.lean', 'LemmaU/Spec.lean', 'LemmaU/Closure.lean',
              'LemmaU/Weight.lean', 'LemmaU/WindowSob.lean', 'BSMembers.lean', 'HandOff.lean', 'Defs2Far.lean', 'Glue/InitGapInst.lean',
              'H6/Closure.lean', 'H6/Numbers.lean', 'H6/EndFace.lean', 'H6/Defs.lean']
REPO_PIN = {}
for f in LEAN_FILES + ['../../../certificates/cert5_lemmaU/lemmaU_cert.json']:
    p = os.path.normpath(LEAN + '/' + f); rel = os.path.relpath(p, REPO)
    blob = git('rev-parse', 'HEAD:' + rel); dirty = git('status', '--porcelain', '--', rel)
    assert dirty == '', ('repo file modified vs HEAD', rel, dirty)
    m = MANI.get(rel)
    h = C.sha(p)
    st = 'git HEAD %s blob %s (clean)' % (HEAD[:12], blob[:12]) + ('; MANIFEST.tsv match' if m == h else ('; MANIFEST.tsv differs (file newer than manifest)' if m else '; not in MANIFEST.tsv'))
    C.INPUTS[p] = dict(sha256=h, pin=st); REPO_PIN[rel] = h
use(C.CH + '/t4_cert/out/U_cert_v36_pass2.json')

# ----------------------------------------------------------------------------------------------- rounding helpers
def _dec(m, e):
    return Q(m) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
def upN(x, n):
    """smallest n-significant-digit decimal >= upper(x) (exact fmpq)"""
    v = arb(x.upper()) if isinstance(x, arb) else A(Q(x))
    f = upf(v); e = math.floor(math.log10(f)) - (n - 1)
    t = Q(f) / _dec(1, e); m = int(t.p // t.q) + (1 if t.p % t.q else 0)
    q = _dec(m, e)
    while A(q) < v: m += 1; q = _dec(m, e)
    while m > 1 and A(_dec(m - 1, e)) >= v and len(str(m - 1)) == len(str(m)): m -= 1; q = _dec(m, e)
    return q
def downN(x, n):
    v = arb(x.lower()); f = lof(v); e = math.floor(math.log10(f)) - (n - 1)
    t = Q(f) / _dec(1, e); m = int(t.p // t.q)
    q = _dec(m, e)
    while A(q) > v: m -= 1; q = _dec(m, e)
    return q
def fstr(q, exp=False):
    """exact decimal string of an fmpq whose denominator is a power of 10 (Lean literal style)"""
    q = Q(q) if not isinstance(q, fmpq) else q
    p, d = int(q.p), int(q.q); k = 0
    while d % 2 == 0 or d % 5 == 0:          # terminating decimal: scale to a power of 10
        if d % 10 == 0: d //= 10
        elif d % 2 == 0: d //= 2; p *= 5
        else: d //= 5; p *= 2
        k += 1
    assert d == 1, q
    neg = p < 0; s = str(abs(p)); E = len(s) - 1 - k        # value = 0.s * 10^(E+1)
    s = s.rstrip('0') or '0'
    if -2 <= E < 6 and not exp:
        if E >= 0:
            ip = s[:E + 1].ljust(E + 1, '0'); fp = s[E + 1:]
            out = ip + ('.' + fp if fp else '')
        else:
            out = '0.' + '0' * (-E - 1) + s
    else:
        out = s[0] + ('.' + s[1:] if len(s) > 1 else '') + 'e' + str(E)
    return ('-' if neg else '') + out
def room_up(lit, enc): return lof(A(Q(lit)) / arb(enc.upper()))
def room_lo(lit, enc): return lof(arb(enc.lower()) / A(Q(lit)))
def amax(*xs): return max(xs, key=lambda x: x.upper())

# ----------------------------------------------------------------------------------------------- Lean SA constants (parsed)
LCON = {}
for f in ('SA/Consts.lean',):
    for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+-]+)\s*$', open(LEAN + '/' + f).read(), re.M):
        LCON[m.group(1)] = Q(m.group(2))
for k in ('gp0', 'gp1', 'gp2', 'F2_0', 'F2_1', 'F2_2', 'Dsrc0', 'Dsrc1', 'Dsrc2', 'Ds0', 'Ds1', 'Ds2', 'G10', 'G20', 'G21', 'N2_0', 'N2_1', 'N2_2',
          'dC0', 'dC1', 'chiC1'):
    assert k in LCON, k
for i in range(3):
    for j in range(3): assert 'kap%d%d' % (i, j) in LCON
txt = open(LEAN + '/HandOff.lean').read()
assert re.search(r'def H2thr : ℕ → ℝ\n  \| 0 => 1e-8\n  \| 1 => 1e-6\n  \| _ => 1e-3', txt) and re.search(r'def H2fthr : ℕ → ℝ\n  \| 0 => 1e-6\n  \| 1 => 5e-6\n  \| _ => 1e-5', txt)
txt = open(LEAN + '/SA/Defs.lean').read()
assert 'def ac : ℝ := ((1 + 0.11 ^ 2) ^ 2)⁻¹' in txt and 'def rExp : Fin 3 → ℝ := ![1249 / 1000, 1249 / 1000, 1 / 1000]' in txt
assert 'HO j + K.Dsrc j + (coupOf K.Gh E j + ohOf K.kap N2 j) / K.gp j' in txt
assert 'A + 2 * (F2 / gp ^ 2) + 2 * (√F2 / gp) * √(A + F2 / gp ^ 2)' in txt
assert '(2 * K.F2 k / K.gp k + coupOf K.Gh (K.EhVec N2 HO) k + ohOf K.kap N2 k + K.Ds k) / (rExp k * ac)' in txt
assert 'def S0core (E : Fin 3 → ℝ) : ℝ :=\n  √((60 / 28 * E 0) / ellCore + 2 * √((60 / 28 * E 0) * (60 / 28 * E 1)))' in txt
assert 'def S1core (E : Fin 3 → ℝ) : ℝ :=\n  √((60 / 28 * E 1) / ellCore + 2 * √((60 / 28 * E 1) * (60 / 28 * E 1 + 60 / 28 * E 2)))' in txt
assert "def wminU : ℝ := 73492 / 100000" in open(LEAN + '/LemmaU/Weight.lean').read()
assert 'def pExp : ℝ := 5123 / 5000' in open(LEAN + '/Defs2Far.lean').read() and 'def cU : ℝ := 816 / 625' in open(LEAN + '/Defs2Far.lean').read()
HO = [A(Q('1e-8') + Q('1e-6')), A(Q('1e-6') + Q('5e-6')), A(Q('1e-3') + Q('1e-5'))]
GP = [A(LCON['gp%d' % j]) for j in range(3)]; F2 = [A(LCON['F2_%d' % j]) for j in range(3)]
DSRC = [A(LCON['Dsrc%d' % j]) for j in range(3)]; DS = [A(LCON['Ds%d' % j]) for j in range(3)]
GH = [[arb(0)] * 3, [A(LCON['G10']), arb(0), arb(0)], [A(LCON['G20']), A(LCON['G21']), arb(0)]]
KAP = [[A(LCON['kap%d%d' % (i, j)]) for j in range(3)] for i in range(3)]
E28 = 1 / arb(28) ** 4; AC = 1 / (1 + A(Q('0.11')) ** 2) ** 2; REXP = [A(Q(1249, 1000)), A(Q(1249, 1000)), A(Q(1, 1000))]
WMIN = A(Q(73492, 100000)); ELL1 = (arb(3) / 2).log(); PEXP = A(Q(5123, 5000)); CU = A(Q(816, 625)); AL1 = A(Q('1.5e-4'))

def rsup(gp, f2, a): return a + 2 * (f2 / gp ** 2) + 2 * (f2.sqrt() / gp) * (a + f2 / gp ** 2).sqrt()
def Aof(N2, E, j): return HO[j] + DSRC[j] + (sum((GH[j][k] * E28 * E[k] for k in range(j)), arb(0)) + sum((KAP[j][k] * N2[k] for k in range(3)), arb(0))) / GP[j]
def leaf_chain(N2):
    """the LeafBox witness chain: w_j = up22(rsup(Aof(N2sup, [w_0..w_{j-1}], j))) exactly as LeafBox.lean feeds Eb"""
    w = []; enc = []
    for j in range(3):
        e = rsup(GP[j], F2[j], Aof(N2, w + [arb(0)] * (3 - len(w)), j)); enc.append(e)
        w.append(A(upN(e, 22)))
    return enc, w
def C0of(w, k): return (w[k] + DSRC[k]) / (REXP[k] * AC)
def C1of(w, N2, k): return (2 * F2[k] / GP[k] + sum((GH[k][i] * E28 * w[i] for i in range(k)), arb(0)) + sum((KAP[k][i] * N2[i] for i in range(3)), arb(0)) + DS[k]) / (REXP[k] * AC)
def S0core(E): ec = (A(Q(60, 28))); l = (A(Q(60, 28))).log(); return ((ec * E[0]) / l + 2 * ((ec * E[0]) * (ec * E[1])).sqrt()).sqrt()
def S1core(E): ec = (A(Q(60, 28))); l = (A(Q(60, 28))).log(); return ((ec * E[1]) / l + 2 * ((ec * E[1]) * (ec * E[1] + ec * E[2])).sqrt()).sqrt()
def U1(y): return CU * AL1 * (A(Q(y)).log() * PEXP).exp()
def S0U(B): return (B[0] / (WMIN * ELL1) + 2 * (B[0] * B[1]).sqrt() / WMIN).sqrt()
def S1U(B): return (B[1] / (WMIN * ELL1) + 2 * (B[1] * B[2]).sqrt() / WMIN).sqrt()

# ----------------------------------------------------------------------------------------------- certified Bhat and port checks
UC = G.UC; SS = UC['supersolution']
BHC_Q = [Q(repr(x)) for x in SS['Bhat']]
assert all(BHC_Q[j] == Q(s) for j, s in enumerate(('4.873430319479918e-6', '5.594034731993234e-4', '0.36711511632296523'))) or \
       all(A(BHC_Q[j]) == G.BH_LIT[j] for j in range(3))
BHC = G.BH_LIT
I0 = dict(G.I)
NIII = [amax(arb(G.Zc['nIII'][k].upper()), arb(arb(G.Z3J['n_III'][k]['arb']).upper())) for k in range(3)]
I0['nIII'] = NIII
PORT = {}
# (i) Lemma N at the certified Bhat reproduces the Lean N2sup (= U_cert supersolution.N2) from above or equal
n2c = GC.lemmaN(I0, BHC)
PORT['lemmaN_at_cert_vs_Lean_N2sup'] = [dict(own=astr(n2c[k], 20), lean=fstr(LCON['N2_%d' % k]), own_le_lean=bool(arb(n2c[k].upper()) <= A(LCON['N2_%d' % k])),
                                             rel=upf(abs(n2c[k] / A(LCON['N2_%d' % k]) - 1))) for k in range(3)]
# (ii) the Lean-form witness chain at the current N2sup reproduces the LeafBox witnesses (<= them)
N2L = [A(LCON['N2_%d' % k]) for k in range(3)]
encL, wL = leaf_chain(N2L)
LB_W = [Q('1.200304521369891656037e-6'), Q('1.044130627153121008812e-4'), Q('5.678830240086425955459e-2')]
lbtxt = open(LEAN + '/SAProof/LeafBox.lean').read()
assert '1.200304521369891656037e-6' in lbtxt and '1.044130627153121008812e-4' in lbtxt and '5.678830240086425955459e-2' in lbtxt
PORT['leafbox_witness_reproduced'] = [dict(own=astr(encL[j], 22), lean=fstr(LB_W[j]), ok=bool(arb(encL[j].upper()) <= A(LB_W[j])), rel=upf(abs(encL[j] / A(LB_W[j]) - 1))) for j in range(3)]
assert all(x['ok'] and x['rel'] < 1e-12 for x in PORT['leafbox_witness_reproduced']), PORT['leafbox_witness_reproduced']
PORT['C0C1_lean_form_vs_U_cert'] = dict(C0=[astr(C0of(wL, k), 17) for k in range(2)], C1=[astr(C1of(wL, N2L, k), 17) for k in range(2)],
                                        U_cert_C0=[x['arb'] for x in SS['C0']], U_cert_C1=[x['arb'] for x in SS['C1']])
lctxt = open(LEAN + '/SAProof/LeafCore.lean').read(); assert '1.194897761819817822536e-6' in lctxt
PORT['leafcore_A0'] = dict(own=astr(Aof(N2L, [arb(0)] * 3, 0), 22), lean='1.194897761819817822536e-6', ok=bool(arb(Aof(N2L, [arb(0)] * 3, 0).upper()) <= A(Q('1.194897761819817822536e-6'))))
assert PORT['leafcore_A0']['ok']

# ----------------------------------------------------------------------------------------------- old literals
OLD = dict(Bh=['4.8735e-6', '5.5941e-4', '0.36712'], BhFine=['4.8722e-6', '2.6267e-4', '0.025848'],
           Ehdisp=['1.2004e-6', '1.0442e-4', '0.056789'], EA_numU=[G.NUM['EA_%d' % j] for j in range(3)],
           C0_sa=['1.1328e-6', '1.6626e-4'], C1_sa=['1.5226e-9', '5.5258e-8'], C0_numU=[G.NUM['C0_%d' % k] for k in range(2)], C1_numU=[G.NUM['C1_%d' % k] for k in range(2)],
           N2sup=[fstr(LCON['N2_%d' % k]) for k in range(3)], N2sup_K6=['0.071470377045385746', '0.33010950945996509'],
           leafW=['1.200304521369891656037e-6', '1.044130627153121008812e-4', '5.678830240086425955459e-2'], leafcoreA0='1.194897761819817822536e-6', K6_Eh='1.2003045211715115e-6', K6_oh='9.797e-10', K6_k1='1.8565e-9', K6_k0='1.3812e-6',
           S_crude=['0.0128', '0.2035'], m_crude=['5.222e-5', '0.014331'], lemmaN=['0.071471', '0.33011', '5.0426'], M1z_lit='0.28593')

def keep_or(old, enc, n=6, d='up'):
    """keep the old literal if it is still a valid bound, else a new n-digit outward literal"""
    if old is not None and (arb(enc.upper()) <= A(Q(old)) if d == 'up' else arb(enc.lower()) >= A(Q(old))):
        return old, False
    q = upN(enc, n) if d == 'up' else downN(enc, n)
    return fstr(q), True

# ----------------------------------------------------------------------------------------------- one delta
def evaluate(dlt):
    R = dict(delta=dlt); ROWS = []
    def row(id_, what, enc, lit, d='up', strict=False, note=''):
        L = A(Q(lit))
        ok = bool((arb(enc.upper()) < L if strict else arb(enc.upper()) <= L) if d == 'up' else (arb(enc.lower()) > L if strict else arb(enc.lower()) >= L))
        r = dict(id=id_, what=what, enclosure=astr(enc, 15), upper=upf(enc), lower=lof(enc), literal=lit, dir=d + ('(strict)' if strict else ''),
                 room=room_up(lit, enc) if d == 'up' else room_lo(lit, enc), status='PASS' if ok else 'FAIL', note=note)
        ROWS.append(r); return r
    # 1. Bhat_new
    BhQ = [upN(b * (1 + A(Q(dlt))), 6) for b in BHC]; Bh = [A(q) for q in BhQ]
    R['Bhat_new'] = [fstr(q) for q in BhQ]; R['Bhat_cert'] = [astr(b, 17) for b in BHC]
    for j in range(3):
        row('B.%d' % j, 'producer: certified Bhat_%d (U_cert) <= Bhat_new_%d' % (j, j), BHC[j], fstr(BhQ[j]))
        row('B.ratio.%d' % j, 'Bhat_new/Bhat_cert - 1 >= delta (actual relative raise)', Bh[j] / BHC[j] - 1, dlt, d='lo')
    # 2. Lemma N -> N2sup_new
    n2 = GC.lemmaN(I0, Bh)
    N2Q = [upN(n2[k], 17) for k in range(3)]; N2 = [A(q) for q in N2Q]
    R['N2sup_new'] = [fstr(q) for q in N2Q]
    for k in range(3):
        row('N.%d' % k, 'Lemma N: Nbar^2_%d (beta = 2, Bhat_new, n_III = max(own, chain)) <= N2sup_new' % k, n2[k], fstr(N2Q[k]))
        row('N.4ref.%d' % k, 'Lemma N margin: N2sup_new_%d <= 4 N2ref_%d (SA leaf item 3)' % (k, k), N2[k], fstr(4 * Q(('1/10', '2/10', '5')[k])))
    # NumU Lemma N literals (cert5 U13)
    lN = [keep_or(OLD['lemmaN'][k], n2[k]) for k in range(3)]; R['lemmaN_lit'] = lN
    # 3. (K1) both forms
    enc, w = leaf_chain(N2)
    I2a = dict(I0); I2a['EH'] = list(I0['EH'])
    AG = GC.A_side(I2a, Bh)                      # gate form: A_j(2) (own n_III inside lemmaN: <= max form)
    AGm = GC.A_side(dict(I0), Bh)
    EhEnc = [amax(enc[j], AG['A2'][j]) for j in range(3)]
    R['Ehat_enc'] = dict(lean=[astr(x, 17) for x in enc], gate=[astr(x, 17) for x in AG['A2']])
    EhS = [keep_or(OLD['Ehdisp'][j], EhEnc[j]) for j in range(3)]
    EhN = [keep_or(OLD['EA_numU'][j], EhEnc[j]) for j in range(3)]
    R['Ehdisp_new'] = EhS; R['EA_numU_new'] = EhN
    for j in range(3):
        row('K1.%d' % j, '(K1) Ehat_%d >= A_%d(2) at N2sup_new (max of Lean EhVec form and gate (R-sup) form) vs Lean Ehdisp' % (j, j), EhEnc[j], EhS[j][0])
        row('K1n.%d' % j, '(K1) same vs NumU EA_%d' % j, EhEnc[j], EhN[j][0])
    WQ = [upN(enc[j], 22) for j in range(3)]
    R['leaf_witness_new'] = [fstr(q, exp=True) for q in WQ]
    for j in range(3): row('LW.%d' % j, 'LeafBox witness w_%d >= EhVec_%d (chain with previous witnesses)' % (j, j), enc[j], fstr(WQ[j]))
    a0 = Aof(N2, [arb(0)] * 3, 0); R['leafcore_A0_new'] = (fstr(upN(a0, 22), exp=True), True) if not (arb(a0.upper()) <= A(Q(OLD['leafcoreA0']))) else (OLD['leafcoreA0'], False)
    row('LC', 'LeafCore example: Aof N2sup 0 <= literal', a0, R['leafcore_A0_new'][0])
    # C0/C1 (k = 0, 1): Lean form with witnesses, gate form with Ehat enclosure / N2sup_new
    C0E = []; C1E = []
    for k in range(2):
        c0g = (EhEnc[k] + I0['DSRC'][k]) / (I0['RX'][k] * I0['AC'])
        c1g = I0['C10'][k] + sum((I0['KO'][k][i] * N2[i] for i in range(3)), arb(0)) / (I0['RX'][k] * I0['AC'])
        C0E.append(amax(C0of(w, k), c0g)); C1E.append(amax(C1of(w, N2, k), c1g))
    C0S = [keep_or(OLD['C0_sa'][k], C0E[k]) for k in range(2)]; C1S = [keep_or(OLD['C1_sa'][k], C1E[k]) for k in range(2)]
    C0N = [keep_or(OLD['C0_numU'][k], C0E[k]) for k in range(2)]; C1N = [keep_or(OLD['C1_numU'][k], C1E[k]) for k in range(2)]
    R.update(C0_sa_new=C0S, C1_sa_new=C1S, C0_numU_new=C0N, C1_numU_new=C1N, C0_enc=[astr(x, 17) for x in C0E], C1_enc=[astr(x, 17) for x in C1E])
    for k in range(2):
        row('C0.%d' % k, 'C0_%d = (Ehat_%d + Dsrc_%d)/(r a_c) (Lean leaf + gate forms) <= SA literal' % (k, k, k), C0E[k], C0S[k][0])
        row('C1.%d' % k, 'C1_%d (Lean leaf + gate forms) <= SA literal' % k, C1E[k], C1S[k][0])
    # 4. closure (K2) with the literal table and the new Ehat/C0/C1 literals (max of NumU / Lean literal)
    I2 = G.literal_inputs(Bh)
    mx = lambda a, b: A(max(Q(a), Q(b)))
    I2['EH'] = [mx(EhS[j][0], EhN[j][0]) for j in range(3)]
    I2['C0'] = [mx(C0S[k][0], C0N[k][0]) for k in range(2)]; I2['C1'] = [mx(C1S[k][0], C1N[k][0]) for k in range(2)]
    I2['nIII'] = NIII
    CR = GC.closure(I2, Bh)
    wst = CR['worst']; R['K2_min_slack'] = lof(wst[0]); R['K2_at'] = [wst[1], wst[2]]
    R['K2_slacks'] = {'%s|%d' % k: lof(v) for k, v in sorted(CR['slack'].items())}
    row('K2', '(K2) min Bhat_new/B_j over the late centre and 18 present cells', wst[0], '1', d='lo', note='at %s level %d' % (wst[1], wst[2]))
    row('K2.design', '(K2) min slack >= 1 + 0.9 delta (real slack gained)', wst[0], fstr(1 + Q(9, 10) * Q(dlt)), d='lo')
    late = CR['out']['late']
    R['late_B'] = [upf(x) for x in late[0]]; R['b_absorber'] = lof(late[2]['b_absorber_factor'])
    row('K2.babs', 'b-absorber factor >= 71', late[2]['b_absorber_factor'], '71', d='lo')
    # (K1) inside the closure's own A_side (gate form, closure inputs)
    for j in range(3): row('K1c.%d' % j, '(K1) closure A_side A_%d(2) <= closure Ehat input' % j, CR['Aside']['A2'][j], fstr(max(Q(EhS[j][0]), Q(EhN[j][0]))))
    # U-fine
    UF = CR['ufine']; R['ufine'] = [astr(x, 15) for x in UF]
    for j in range(3): row('UF.%d' % j, 'U-fine max B_j over [150,159],[159,168.67] <= old Lean BhFine_%d' % j, UF[j], OLD['BhFine'][j])
    # (K3)
    K3 = CR['K3']; R['K3_min'] = {k: lof(min((v[k] for v in K3.values()), key=lambda x: x.lower())) for k in ('M0', 'M1', 'M0z')}
    for k in ('M0', 'M1', 'M0z'):
        row('K3.%s' % k, '(K3) min window margin %s over late + zone I/II cells' % k, min((v[k] for v in K3.values()), key=lambda x: x.lower()), '1', d='lo')
    # M1z: S1(2 Bhat) <= 0.28593 literal <= M1z 0.534
    s1h = CR['S1_2Bhat']; R['M1z_lit'] = keep_or(OLD['M1z_lit'], s1h)
    row('M1z', 'S_1(2 Bhat_new) <= cert5 literal (U21a)', s1h, R['M1z_lit'][0])
    row('M1z.534', 'S_1(2 Bhat_new) <= M1z = 0.534 (primary item used in Ghat)', s1h, '0.534')
    # 5a. S(A) leaf items with the new Ehdisp
    EH = [A(Q(EhS[j][0])) for j in range(3)]
    s0c = S0core(EH); s1c = S1core(EH); s1c2 = S1core([2 * x for x in EH])
    dC0, dC1, chiC1 = A(LCON['dC0']), A(LCON['dC1']), A(LCON['chiC1'])
    U60 = U1(60)
    row('SA4a', 'S(A) leaf: S0core(Ehdisp) + dCore0 < 0.0153', s0c + dC0, '0.0153', strict=True)
    row('SA4b', 'S(A) leaf: S1core(Ehdisp) + dCore1 + chiC1 < 0.6', s1c + dC1 + chiC1, '0.6', strict=True)
    row('SA4c', 'S(A) leaf: U(60) + S0core(Ehdisp) < 0.11', U60 + s0c, '0.11', strict=True)
    row('SA4d', 'S(A) leaf: p U(60) + S1core(Ehdisp) < 0.52', PEXP * U60 + s1c, '0.52', strict=True)
    row('SA4e', 'S(A) leaf / Lemma A:lem:z1: S1core(2 Ehdisp) < 0.148', s1c2, '0.148', strict=True)
    # 5b. K6 Lemma D level 0
    ehK6 = amax(enc[0], AG['A2'][0]); R['K6_Eh_new'] = keep_or(OLD['K6_Eh'], ehK6, 17)
    row('K6.Eh', 'NumK6.LemmaD0.Eh_le: Ehat_0 at N2sup_new <= literal', ehK6, R['K6_Eh_new'][0])
    N2K6 = [keep_or(OLD['N2sup_K6'][k], n2[k], 17) for k in range(2)]; R['K6_N2_new'] = N2K6
    kq = [Q('5.84251055786477e-9'), Q('1.70282351482779e-9')]
    oh0 = A(kq[0]) * A(Q(N2K6[0][0])) + A(kq[1]) * A(Q(N2K6[1][0])) + A(Q('1e-20'))
    # Lean-internal intermediate bounds of K6 (oh0_const, the k1 sum): re-chosen with 8 significant digits so that the
    # rounding loss does not eat the 2e-6 room of the C1_0 literal 1.5226e-9 (6 digits would force a new C1_0)
    ohL = keep_or(OLD['K6_oh'], oh0, 8); R['K6_oh_new'] = ohL
    row('K6.oh0', 'oh0_const: kappa_o00 N2_0 + kappa_o01 N2_1 + 1e-20 <= oh0 literal', oh0, ohL[0])
    k1s = A(Q('2.9583e-12')) + A(Q('1e-20')) + A(Q(ohL[0])) + A(Q('8.738272649190335e-10'))
    k1L = keep_or(OLD['K6_k1'], k1s, 8); R['K6_k1_new'] = k1L
    row('K6.k1', 'lemmaD0_constants: 2.9583e-12 + 1e-20 + oh0 literal + Ds0 <= k1 literal', k1s, k1L[0])
    row('K6.k1b', 'lemmaD0_constants k1: k1 literal/(r0 a_c) <= C1_0 SA literal', A(Q(k1L[0])) / (REXP[0] * AC), C1S[0][0])
    row('K6.k0', 'lemmaD0_constants: Eh_le literal + Dsrc_le literal <= 1.3812e-6', A(Q(R['K6_Eh_new'][0])) + A(Q('1.808649164254785e-7')), OLD['K6_k0'])
    row('K6.k0b', 'lemmaD0_constants k0: 1.3812e-6/(r0 a_c) <= C0_0 SA literal', A(Q('1.3812e-6')) / (REXP[0] * AC), C0S[0][0])
    # 5c. b3bc
    s0t, s1t = S0U(Bh), S1U(Bh); u150, u253 = U1(150), U1(253)
    R['b3bc_true'] = dict(S0=upf(s0t), S1=upf(s1t), U1_150=upf(u150), U1_253=upf(u253))
    crude253 = amax((u253 + s0t) / A(Q('0.15')), (PEXP * u253 + s1t) / A(Q('0.52')), s0t / A(Q('0.16')))
    row('b3bc.crude', 'b3bc true ratio, uniform Bhat alone at r -> 253 lambda1 (gate 0.5007): < 0.51', crude253, '0.51', strict=True)
    in150 = amax((u150 + s0t) / A(Q('0.15')), (PEXP * u150 + s1t) / A(Q('0.52')), s0t / A(Q('0.16')))
    row('b3bc.r150', 'b3bc true ratio on r < 150 lambda1 (uniform Bhat) < 0.48', in150, '0.48', strict=True)
    # Lean S_le_crude: ell >= 1/3 route
    a0, a1, a2 = Bh; m0o, m1o = A(Q(OLD['m_crude'][0])), A(Q(OLD['m_crude'][1]))
    mm = [keep_or(OLD['m_crude'][0], (a0 * a1).sqrt()), keep_or(OLD['m_crude'][1], (a1 * a2).sqrt())]
    R['m_crude_new'] = mm
    row('Lc.m0', 'S_le_crude: sqrt(Bh0 Bh1) <= m0', (a0 * a1).sqrt(), mm[0][0]); row('Lc.m1', 'S_le_crude: sqrt(Bh1 Bh2) <= m1', (a1 * a2).sqrt(), mm[1][0])
    S0b = (3 * a0 / WMIN + 2 * A(Q(mm[0][0])) / WMIN).sqrt(); S1b = (3 * a1 / WMIN + 2 * A(Q(mm[1][0])) / WMIN).sqrt()
    SS_ = [keep_or(OLD['S_crude'][0], S0b), keep_or(OLD['S_crude'][1], S1b)]; R['S_crude_new'] = SS_
    row('Lc.S0', 'S_le_crude: sqrt(3a/w + 2m/w) <= S0 literal', S0b, SS_[0][0]); row('Lc.S1', 'S_le_crude: sqrt(3a/w + 2m/w) <= S1 literal', S1b, SS_[1][0])
    LS0, LS1 = A(Q(SS_[0][0])), A(Q(SS_[1][0])); LF0, LF1 = A(Q('0.0109')), A(Q('0.0905'))
    for r_, nm in ((Q(48, 100), '048'), (Q(51, 100), '051'), (Q(52, 100), '052')):
        rr = A(r_)
        row('Lb%s.hc0' % nm, 'Lean b3bc r=%s hc0: 0.0353 + S0 <= r 0.15' % fstr(r_), A(Q('0.0353')) + LS0, fstr(r_ * Q('0.15')))
        row('Lb%s.hc1' % nm, 'Lean b3bc r=%s hc1: p 0.0353 + S1 <= r 0.52' % fstr(r_), PEXP * A(Q('0.0353')) + LS1, fstr(r_ * Q('0.52')))
        row('Lb%s.hc2' % nm, 'Lean b3bc r=%s hc2: S0 <= r 0.16' % fstr(r_), LS0, fstr(r_ * Q('0.16')))
        F0_, F1_ = (LF0, LF1) if nm == '048' else (LS0, LS1)        # 051/052: b3bc_strict_crude (Bf := Bc), not consumed
        row('Lb%s.hf0' % nm, 'Lean b3bc r=%s hf0: 0.06 + S0(%s) <= r 0.15' % (fstr(r_), 'fine' if nm == '048' else 'crude'), A(Q('0.06')) + F0_, fstr(r_ * Q('0.15')))
        row('Lb%s.hf1' % nm, 'Lean b3bc r=%s hf1: p 0.06 + S1(%s) <= r 0.52' % (fstr(r_), 'fine' if nm == '048' else 'crude'), PEXP * A(Q('0.06')) + F1_, fstr(r_ * Q('0.52')))
    R['rows'] = ROWS; R['CR'] = CR; R['I2'] = I2; R['Bh'] = Bh; R['N2'] = N2; R['EH'] = EH
    return R

RES = {}; CHOSEN = None
for dlt in ('1e-2', '5e-3', '1e-3'):
    R = evaluate(dlt); RES[dlt] = R
    fails = [r['id'] for r in R['rows'] if r['status'] != 'PASS' and not r['id'].startswith(('Lb051', 'Lb052'))]
    R['fails_required'] = fails
    R['fails_info'] = [r['id'] for r in R['rows'] if r['status'] != 'PASS' and r['id'].startswith(('Lb051', 'Lb052'))]
    print('delta', dlt, 'K2 min slack', R['K2_min_slack'], 'required fails', fails, 'info fails', R['fails_info'], flush=True)
    if not fails:
        CHOSEN = dlt; break
assert CHOSEN is not None, 'no delta closes'
R = RES[CHOSEN]; CR = R['CR']

# ----------------------------------------------------------------------------------------------- F-2: H6 numbers at Lean BhFine and at the lowered BhFine
def h6(Bf):
    rows = GPR.h6_rows(G.S3, [A(Q(x)) for x in Bf], None)
    d = {r['id']: r for r in rows}
    return dict(K2u=d['U23a'], slope=d['U23b'], coneK2=d['U23c'], K3=d['U23d'])
H6_OLD = h6(OLD['BhFine'])
BF_LOW = [fstr(upN(x, 6)) for x in CR['ufine']]
H6_LOW = h6(BF_LOW)
CONSUMED = dict(slope=['0.1015028', '0.10151'], coneK2=['0.0476842', '0.047685'], K3=['0.0541452', '0.054146'], K2u=['0.046957'])
def h6check(H):
    out = {}
    for k, lits in CONSUMED.items():
        e = arb(H[k]['upper'])
        out[k] = dict(upper=H[k]['upper'], enclosure=H[k]['enclosure'], lits={l: dict(ok=bool(e <= A(Q(l))), room=room_up(l, e)) for l in lits})
    return out
F2 = dict(at_Lean_BhFine=dict(BhFine=OLD['BhFine'], h6=h6check(H6_OLD)), at_lowered_BhFine=dict(BhFine=BF_LOW, h6=h6check(H6_LOW)))
low_ok_all = all(v['ok'] for k, x in F2['at_lowered_BhFine']['h6'].items() for l, v in x['lits'].items())
low_ok_but_K3_0541452 = all(v['ok'] for k, x in F2['at_lowered_BhFine']['h6'].items() for l, v in x['lits'].items() if l != '0.0541452')
UFlow = [arb(x.upper()) <= A(Q(BF_LOW[j])) for j, x in enumerate(CR['ufine'])]
assert all(UFlow)
F2['option_b_valid'] = bool(low_ok_but_K3_0541452); F2['option_b_also_fixes_L23_0541452'] = bool(low_ok_all)
F2['option_a_literals'] = {k: fstr(upN(arb(H6_OLD[k]['upper']), 7)) for k in ('slope', 'coneK2', 'K3', 'K2u')}
F2['choice'] = 'b' if low_ok_but_K3_0541452 else 'a'

# ----------------------------------------------------------------------------------------------- O-1: outer foot with the primary class weights
OF = G.OF_corr; OFc = G.OF_coded
O1 = dict(statement='outer foot of the outer ramp [253, 379.5] stated with the PRIMARY class weights Gamma_m(Theta phi), kappa~_phi and z_1 sup M1z = 0.534 '
                    '(the items Ghat uses), not the contract-convention Gamma(Theta), kappa~(Theta), 0.52',
          primary={str(j): dict(footw_out=astr(OF[j]['footw_out'], 15), Y_add={str(k): astr(v, 15) for k, v in OF[j]['yadd'].items()}, W33=astr(OF[j]['W33'], 15)) for j in range(3)},
          coded_contract={str(j): dict(footw_out=astr(OFc[j]['footw_out'], 15), Y_add={str(k): astr(v, 15) for k, v in OFc[j]['yadd'].items()}, W33=astr(OFc[j]['W33'], 15)) for j in range(3)},
          DeltaR_primary=[astr(x, 15) for x in G.Zc['DR']], DeltaR_coded=[astr(x, 15) for x in G.Zk['DR']],
          DeltaR_literals=['4.4986e-8', '6.7972e-6', '0.011480'],
          DeltaR_rooms=[room_up(l, G.Zc['DR'][j]) for j, l in enumerate(('4.4986e-8', '6.7972e-6', '0.011480'))],
          outer_numU=[dict(enc=astr(G.OUTER[j], 15), lit=G.NUM['outer_%d' % j], room=room_up(G.NUM['outer_%d' % j], G.OUTER[j])) for j in range(3)],
          erratum='ERRATUM (ramp_U.py, fix13_v37chain/t5_zone3): the outer-foot Y adds, footw_out and W33 are computed from the contract-convention class weights '
                  '(Gamma(Theta), kappa~(Theta), z_1 sup 0.52) instead of the primary items (Gamma(Theta phi), kappa~_phi, M1z = 0.534) used by u1_ghat for Ghat; '
                  'with the chain\'s own sups the level-2 Y_3 add moves 0.3738215 -> 0.3744284, footw_out_2 +0.13%, stored Ghat_22 348341.0164 -> 348341.315 '
                  '(above the paper decimal 348341.1, below NumU 348342); no consumed number fails (LU_GATE O-1; bhat101 restates the outer foot with the primary weights).')
assert all(x >= 1 for x in O1['DeltaR_rooms']) and all(x['room'] >= 1 for x in O1['outer_numU'])

# ----------------------------------------------------------------------------------------------- zone III (B-hat independent) rows, carried from the gate port
ZROWS = [r for r in G.ROWS if r['id'] in ('V31', 'V32', 'V33', 'V34', 'V35', 'V36', 'V37', 'V38', 'V39', 'U21b', 'U22', 'V27', 'V28', 'V29', 'V30')]
GATE_COUNTS = {}
for r in G.ROWS: GATE_COUNTS[r['status']] = GATE_COUNTS.get(r['status'], 0) + 1

# ----------------------------------------------------------------------------------------------- literal table (Lean file:line)
def scan(rel, lit):
    """occurrences of a numeric literal in a Lean file: [(line, 'code'|'comment')], token-bounded"""
    out = []; inblk = 0
    pat = re.compile(r'(?<![0-9.eE+\-_a-zA-Z])' + re.escape(lit) + r'(?![0-9])')
    for i, ln in enumerate(open(LEAN + '/' + rel).read().split('\n'), 1):
        # crude comment state: /- ... -/ blocks and -- line comments
        code = ''; j = 0; s = ln
        while j < len(s):
            if inblk:
                k = s.find('-/', j)
                if k < 0: j = len(s); break
                inblk -= 1; j = k + 2; continue
            if s.startswith('/-', j): inblk += 1; j += 2; continue
            if s.startswith('--', j): break
            code += s[j]; j += 1
        for m in pat.finditer(ln):
            kind = 'code' if pat.search(code) else 'comment'
            out.append((i, kind))
    return out

TAB = []
def lit_row(qty, old, new, enc, room, files, d='up', note=''):
    occ = []
    for f in files:
        for (ln, kind) in scan(f, old):
            occ.append('%s:%d%s' % (f, ln, '' if kind == 'code' else ' (comment)'))
    TAB.append(dict(quantity=qty, old=old, new=new, changes=(old != new), dir=d, enclosure=enc, room=room, occurrences=occ, note=note))

ALLF = [f for f in LEAN_FILES]
Bn = R['Bhat_new']
for j in range(3):
    lit_row('Bhat_%d (hBh; K.Bh)' % j, OLD['Bh'][j], Bn[j], 'certified Bhat_%d = %s; closure B_j <= Bhat_new' % (j, R['Bhat_cert'][j]),
            lof(A(Q(Bn[j])) / arb(BHC[j].upper())), ALLF, note='upper bound on K.Bh (B3bcStrict, Spec) and lower bound (Closure.lean:44): set K.Bh := this literal')
bf_new = BF_LOW if F2['choice'] == 'b' else OLD['BhFine']
for j in range(3):
    lit_row('BhFine_%d (Bfine / BhFine / hBf)' % j, OLD['BhFine'][j], bf_new[j], astr(CR['ufine'][j], 12), room_up(bf_new[j], CR['ufine'][j]), ALLF,
            note='F-2 option (b): lowered to the certified per-cell U-fine max' if F2['choice'] == 'b' else '')
if F2['choice'] == 'a':
    for k, (o, Hk) in {'slope': ('0.1015028', 'slope'), 'coneK2': ('0.0476842', 'coneK2'), 'K3': ('0.0541452', 'K3')}.items():
        lit_row('ray_to_cyl %s' % k, o, F2['option_a_literals'][Hk], H6_OLD[Hk]['enclosure'], room_up(F2['option_a_literals'][Hk], arb(H6_OLD[Hk]['upper'])), ['LemmaU/Closure.lean'])
    lit_row('UFineStrip K3 (strip)', '0.054146', F2['option_a_literals']['K3'], H6_OLD['K3']['enclosure'], room_up(F2['option_a_literals']['K3'], arb(H6_OLD['K3']['upper'])), ALLF)
else:
    k3u = arb(H6_LOW['K3']['upper'])
    if not (k3u <= A(Q('0.0541452'))):
        nk = fstr(upN(k3u, 7))
        lit_row('ray_to_cyl K3 (known L23)', '0.0541452', nk, H6_LOW['K3']['enclosure'], room_up(nk, k3u), ['LemmaU/Closure.lean'])
for j in range(3):
    lit_row('Ehat_%d (Ehdisp)' % j, OLD['Ehdisp'][j], R['Ehdisp_new'][j][0], R['Ehat_enc']['lean'][j], room_up(R['Ehdisp_new'][j][0], amax(arb(arb(R['Ehat_enc']['lean'][j]).upper()), arb(arb(R['Ehat_enc']['gate'][j]).upper()))), ALLF)
for k in range(2):
    lit_row('C0_%d (SA leaf, K6)' % k, OLD['C0_sa'][k], R['C0_sa_new'][k][0], R['C0_enc'][k], room_up(R['C0_sa_new'][k][0], arb(arb(R['C0_enc'][k]).upper())), ALLF)
    lit_row('C1_%d (SA leaf, K6)' % k, OLD['C1_sa'][k], R['C1_sa_new'][k][0], R['C1_enc'][k], room_up(R['C1_sa_new'][k][0], arb(arb(R['C1_enc'][k]).upper())), ALLF)
for k in range(3):
    lit_row('N2sup_%d (SA/Consts N2_%d)' % (k, k), OLD['N2sup'][k], R['N2sup_new'][k], 'Lemma N at Bhat_new', room_up(R['N2sup_new'][k], arb([r for r in R['rows'] if r['id'] == 'N.%d' % k][0]['upper'])), ALLF,
            note='17-digit outward (style of the existing literal); @cert tag must point at the new JSON')
for k in range(2):
    lit_row('N2sup_%d in NumK6.oh_le / oh0_const' % k, OLD['N2sup_K6'][k], R['K6_N2_new'][k][0], 'Lemma N at Bhat_new', None, ALLF)
for j in range(3):
    lit_row('LeafBox witness w_%d' % j, OLD['leafW'][j], R['leaf_witness_new'][j], R['Ehat_enc']['lean'][j], None, ALLF, note='22 digits outward; regenerate LeafBox.lean norm_num calls')
lit_row('LeafCore example Aof N2sup 0', OLD['leafcoreA0'], R['leafcore_A0_new'][0], None, None, ALLF)
lit_row('NumK6.LemmaD0.Eh_le', OLD['K6_Eh'], R['K6_Eh_new'][0], R['Ehat_enc']['lean'][0], None, ALLF)
lit_row('K6 oh0_const bound (NumericsK6)', OLD['K6_oh'], R['K6_oh_new'][0], None, None, ['K6/NumericsK6.lean', 'K6/LemmaD.lean'], note='intermediate; 8 digits')
lit_row('K6 lemmaD0_constants k1 sum', OLD['K6_k1'], R['K6_k1_new'][0], None, None, ['K6/LemmaD.lean'], note='intermediate; 8 digits')
for i, nm in enumerate(('S0 crude', 'S1 crude')):
    lit_row('S_le_crude %s output' % nm, OLD['S_crude'][i], R['S_crude_new'][i][0], None, None, ['LemmaU/B3bcStrict.lean'])
    lit_row('S_le_crude m%d' % i, OLD['m_crude'][i], R['m_crude_new'][i][0], None, None, ['LemmaU/B3bcStrict.lean'])

# ----------------------------------------------------------------------------------------------- cert5-style JSON
def fact(enc, lit, d='up', label='cert'):
    e = enc if isinstance(enc, arb) else arb(enc)
    return dict(arb=astr(e, 20), upper=upf(e), lower=lof(e), literal=lit, dir=d, bound=d, label=label,
                room=(room_up(lit, e) if d == 'up' else room_lo(lit, e)) if lit is not None else None)
NUMV = dict(G.NUM)
changed_numU = {}
def setnum(k, v):
    if NUMV.get(k) != v: changed_numU[k] = [NUMV.get(k), v]
    NUMV[k] = v
for j in range(3): setnum('EA_%d' % j, R['EA_numU_new'][j][0])
for k in range(2): setnum('C0_%d' % k, R['C0_numU_new'][k][0]); setnum('C1_%d' % k, R['C1_numU_new'][k][0])
for j in range(3): setnum('Bhat_%d' % j, Bn[j]); setnum('BhFine_%d' % j, bf_new[j]); setnum('lemmaN_N2_%d' % j, R['lemmaN_lit'][j][0])
setnum('S1_2Bhat', R['M1z_lit'][0])
CERT = dict(
    what='Lemma U Bhat re-tune (1 + delta) - certified enclosures and literals (bhat101). Format follows cert5_lemmaU/lemmaU_cert.json: '
         'each fact {arb, upper, lower, literal, dir, room}; @cert tags may cite key paths such as facts.Bhat.0 or numU_literals.values.EA_2.',
    delta=CHOSEN, basis='LU_GATE port (exact copy) + bhat101/tools/retune.py; inputs pinned (see args)',
    facts=dict(
        Bhat={str(j): fact(A(Q(Bn[j])), Bn[j], label='definition (literal = value)') for j in range(3)},
        Bhat_cert={str(j): fact(BHC[j], Bn[j]) for j in range(3)},
        N2sup={str(k): fact(GC.lemmaN(I0, R['Bh'])[k], R['N2sup_new'][k]) for k in range(3)},
        Ehat={str(j): fact(amax(arb(R['Ehat_enc']['lean'][j]), arb(R['Ehat_enc']['gate'][j])), R['Ehdisp_new'][j][0]) for j in range(3)},
        Ehat_numU={str(j): fact(amax(arb(R['Ehat_enc']['lean'][j]), arb(R['Ehat_enc']['gate'][j])), R['EA_numU_new'][j][0]) for j in range(3)},
        C0={str(k): fact(arb(R['C0_enc'][k]), R['C0_sa_new'][k][0]) for k in range(2)},
        C1={str(k): fact(arb(R['C1_enc'][k]), R['C1_sa_new'][k][0]) for k in range(2)},
        leaf_witness={str(j): fact(arb(R['Ehat_enc']['lean'][j]), R['leaf_witness_new'][j]) for j in range(3)},
        ufine={str(j): fact(CR['ufine'][j], bf_new[j]) for j in range(3)},
        K2_min_slack=fact(CR['worst'][0], '1', d='down'),
        S1_2Bhat=fact(CR['S1_2Bhat'], R['M1z_lit'][0]),
        H6_at_BhFine={k: dict(arb=(H6_LOW if F2['choice'] == 'b' else H6_OLD)[k]['enclosure'], upper=(H6_LOW if F2['choice'] == 'b' else H6_OLD)[k]['upper']) for k in ('slope', 'coneK2', 'K3', 'K2u')},
    ),
    rows=R['rows'],
    numU_literals=dict(note='cert5 numU_literals.values with the re-tuned entries replaced (changed: see changed); others are cert5\'s, gate-checked', values=NUMV, changed=changed_numU),
)

# ----------------------------------------------------------------------------------------------- output
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items() if k not in ('CR', 'I2', 'Bh', 'N2', 'EH')}
    if isinstance(o, (list, tuple)): return [clean(x) for x in o]
    if isinstance(o, arb): return astr(o, 17)
    if isinstance(o, fmpq): return str(o)
    if isinstance(o, float) and (o != o or o in (math.inf, -math.inf)): return str(o)
    return o
OUT = dict(chosen_delta=CHOSEN, results={d: clean(v) for d, v in RES.items()}, F2=F2, O1=O1, zone3_rows=ZROWS, port_checks=PORT,
           gate_rerun_counts=GATE_COUNTS, literal_table=TAB, args=C.args_block(dict(repo_head=HEAD, stage=STAGE)))
def dump(obj, path):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    json.dump(obj, open(path + '.tmp', 'w'), indent=1, sort_keys=True, default=str); os.replace(path + '.tmp', path)
dump(OUT, A_.out)
CERT['args'] = OUT['args']
if A_.cert: dump(clean(CERT), A_.cert)
if A_.table:
    L = ['| quantity | old | new | changes | certified enclosure | room | Lean occurrences (repo %s) |' % HEAD[:7], '|---|---|---|---|---|---|---|']
    for t in TAB:
        L.append('| %s | `%s` | `%s` | %s | %s | %s | %s |' % (t['quantity'], t['old'], t['new'], 'YES' if t['changes'] else 'no', t['enclosure'] or '',
                                                           ('%.7g' % t['room']) if isinstance(t['room'], float) else '', '<br>'.join(t['occurrences']) or '(none)'))
    open(A_.table, 'w').write('\n'.join(L) + '\n')
print('chosen', CHOSEN, 'K2', R['K2_min_slack'], R['K2_at'], 'F2', F2['choice'], 'gate counts', GATE_COUNTS)
