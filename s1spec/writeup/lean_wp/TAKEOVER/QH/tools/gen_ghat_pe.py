"""QH: symbolic replay of the field-route base pipeline (u_export.py:197-262 = g_ghat.run_levels + outer_foot + level_YC merged +
inner_footw) over the 25 inputs (Fa_k_base, Fb_k_base, Gamma_1..3(Theta phi), kappa~, kappa~_2, etap, chip), recording an expression DAG
built from + and x only with nonnegative rational constants. Emits LemmaU/QHGhat.lean:
  * the DAG as `PE` terms (one def per shared node),
  * the outputs Ghat_jk, Ynext_j, footw_1,2, W33 as `PE` terms,
  * bottom-up exact evaluation lemmas at the literal input vector `xLit` (NumUHair literals, etap/chip rational upper bounds),
  * `*_le_lit` : eval at xLit <= the NumUHair derived literal (norm_num).
The pipeline functions are copied from the frozen base/g_ghat.py and u_export.py with arb replaced by DAG nodes (constants exact fmpq).
Cross-check: the exact DAG values at xLit vs the export's arb enclosures (must agree to 1e-15 relative up to the etap/chip rounding).
usage: python3 gen_ghat_pe.py OUT.lean"""
import sys, json, math, hashlib
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c_uexport/tools/base')
from flint import fmpq, arb, ctx
import g_ghat as GG
from common import Q

ctx.prec = 200
# ------------------------------------------------------------------ DAG
NODES = []; KEY = {}
class E:
    __slots__ = ('i',)
    def __init__(self, i): self.i = i
def mk(node):
    k = node
    if k in KEY: return E(KEY[k])
    NODES.append(node); KEY[k] = len(NODES) - 1; return E(len(NODES) - 1)
def C(q):
    q = fmpq(q); assert q >= 0, q
    return mk(('c', int(q.p), int(q.q)))
def V(i): return mk(('v', i))
ZERO = C(0)
def is0(e): return NODES[e.i] == ('c', 0, 1)
def add(a, b):
    if is0(a): return b
    if is0(b): return a
    if NODES[a.i][0] == 'c' and NODES[b.i][0] == 'c':
        return C(fmpq(NODES[a.i][1], NODES[a.i][2]) + fmpq(NODES[b.i][1], NODES[b.i][2]))
    return mk(('add', a.i, b.i))
def mul(a, b):
    if is0(a) or is0(b): return ZERO
    if NODES[a.i] == ('c', 1, 1): return b
    if NODES[b.i] == ('c', 1, 1): return a
    if NODES[a.i][0] == 'c' and NODES[b.i][0] == 'c':
        return C(fmpq(NODES[a.i][1], NODES[a.i][2]) * fmpq(NODES[b.i][1], NODES[b.i][2]))
    return mk(('mul', a.i, b.i))
def cm(q, e): return mul(C(q), e)
def ssum(lst):
    r = ZERO
    for x in lst: r = add(r, x)
    return r

# inputs
NAMES = ['Fa_%d_base' % k for k in range(9)] + ['Fb_%d_base' % k for k in range(9)] + ['G1_Theta_phi', 'G2_Theta_phi', 'G3_Theta_phi',
         'kap_Theta_phi', 'kap2_Theta_phi', 'etap', 'chip']
IX = {n: i for i, n in enumerate(NAMES)}
X = {n: V(IX[n]) for n in NAMES}
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
AMIN = (1 + M0q ** 2) ** -2                          # exact rational
DFRAC = Q(2, 25); EPS = Q(1, 10); DEL = Q(1, 10); DELO = Q(1, 1000)
GAM = {0: C(1), 1: X['G1_Theta_phi'], 2: X['G2_Theta_phi'], 3: X['G3_Theta_phi']}
KAP, KAP2, ETAP, CHIP = X['kap_Theta_phi'], X['kap2_Theta_phi'], X['etap'], X['chip']

# ------------------------------------------------------------------ eval_At (GG:113-130) with symbolic sups
def eval_At(Asym):
    vals = {GG.IM1: C(M1q)}
    for k in range(GG.NF):
        if k < 9: vals[GG.IFA + k] = X['Fa_%d_base' % k]; vals[GG.IFB + k] = X['Fb_%d_base' % k]
    out = {}
    for key, lst in Asym.items():
        o = {}
        for poly in lst:
            for e, c in poly.items():
                zk = []; v = C(abs(c))
                for i, ex in enumerate(e):
                    if not ex: continue
                    if i >= GG.IZ: zk += [i - GG.IZ] * ex
                    else:
                        assert i in vals, ('A-sup index beyond k = 8', i)
                        for _ in range(ex): v = mul(v, vals[i])
                zk = tuple(sorted(zk)); o[zk] = add(o.get(zk, ZERO), v)
        out[key] = o
    return out

def YC_base(tab, j, Ab):                                        # GG:121-129
    n = j + 2; YC = {k: ZERO for k in range(n + 1)}
    for (a, b), mons in tab.items():
        if (a, b) == (n, n): continue
        gC = ZERO
        for (m, i, r), co in mons.items(): gC = add(gC, mul(cm(co, GAM[m]), Ab[(i, r)]))
        if a == b: YC[a] = add(YC[a], gC)
        else: YC[a] = add(YC[a], cm(Q(1, 2), gC)); YC[b] = add(YC[b], cm(Q(1, 2), gC))
    return YC

def classify(T, j, At):                                         # GG:132-152
    n = j + 2; sup = {0: M0zq, 1: M1zq}; items = []
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        W = {}
        for (m, i, r), co in mons.items():
            for zk, v in At[(i, r)].items():
                if zk: W[zk] = add(W.get(zk, ZERO), mul(cm(co, GAM[m]), v))
        for Xk in sorted(W):
            w = W[Xk]
            lows = [x for x in (a, b) if x < 2]; R = sorted([x for x in (a, b) if x >= 2] + list(Xk)); Ml = Q(1)
            for l in lows: Ml = Ml * sup[l]
            if len(R) == 1:
                assert len(lows) == 2
                lo = sorted(lows, key=lambda l: sup[l]); items.append(('P', lo[1], R[0], cm(sup[lo[0]], w)))
            elif len(R) == 2: items.append(('P', R[0], R[1], cm(Ml, w)))
            elif len(R) == 3 and R.count(2) >= 2:
                r_ = list(R); r_.remove(2); r_.remove(2); items.append(('L4', r_[0], cm(Ml, w)))
            elif len(R) == 3 and R.count(3) >= 2 and 2 in R: items.append(('S33', cm(Ml, w)))
            else: raise ValueError(('unhandled', (a, b), Xk, R))
    return items

def level(T, j, At, items, yadd, merge):
    """GG.young_adds + run_levels foot adds (unmerged) or u_export.level_YC (merged, EXP:210-243)"""
    n = j + 2; Ab = {k: d.get((), ZERO) for k, d in At.items()}
    YCb = YC_base(T[j], j, Ab); M1 = M1zq
    add_ = {k: ZERO for k in range(n + 1)}; top = {}
    def put(x, y, wt):
        if x > y: x, y = y, x
        assert y <= n and not (x == n and y == n)
        if y == n:
            if merge: top.setdefault(x, []).append(wt)
            else: add_[x] = add(add_[x], cm(1 / (4 * DFRAC * AMIN), mul(wt, wt)))
        elif x == y: add_[x] = add(add_[x], wt)
        else: add_[x] = add(add_[x], cm(Q(1, 2), wt)); add_[y] = add(add_[y], cm(Q(1, 2), wt))
    for it in items:
        if it[0] == 'P': put(it[1], it[2], it[3])
        elif it[0] == 'L4': put(3, it[1], cm(3 * M1, it[2])); put(2, it[1], mul(cm(M1, KAP), it[2]))
        else:
            w = it[1]; put(3, 3, mul(cm(Q(3, 2) * M1, KAP), w)); put(3, 4, cm(Q(3, 2) * M1, w))
            put(2, 3, mul(cm(M1 / 2, mul(KAP, KAP)), w)); put(2, 4, mul(cm(M1 / 2, KAP), w))
    for x, ws in top.items():
        s_ = ssum(ws); add_[x] = add(add_[x], cm(1 / (4 * len(ws) * DFRAC * (1 - EPS) * AMIN), mul(s_, s_)))
    fadd = {k: ZERO for k in add_}
    w33 = ssum([it[1] for it in items if it[0] == 'S33']); has33 = any(it[0] == 'S33' for it in items)
    if has33: fadd[3] = add(fadd[3], mul(mul(cm(M1zq * DEL, w33), ETAP), KAP))
    for it in items:
        if it[0] != 'L4': continue
        if it[1] == 3: fadd[3] = add(fadd[3], mul(cm(M1zq * DEL, it[2]), ETAP))
        elif it[1] == 2: fadd[2] = add(fadd[2], mul(cm(M1zq, it[2]), ETAP))
        else: raise ValueError(it)
    YC = {k: add(add(add(YCb[k], add_.get(k, ZERO)), fadd.get(k, ZERO)), (yadd or {}).get(k, ZERO)) for k in YCb}
    return YC, w33, has33

def outer_yadd(items):                                          # GG:203-214 (yadd part)
    yadd = {2: ZERO, 3: ZERO}
    w33 = ssum([it[1] for it in items if it[0] == 'S33'])
    if any(it[0] == 'S33' for it in items): yadd[3] = add(yadd[3], mul(mul(cm(M1q * DELO, w33), CHIP), KAP))
    for it in items:
        if it[0] != 'L4': continue
        yadd[it[1]] = add(yadd[it[1]], mul(cm(M1q * DELO, it[2]), CHIP))
    return yadd

def ghat(YC, j):                                                # GG:166-168
    Bc = Q(3, 2) * AMIN; G = {k: YC[k] for k in range(j + 1)}
    G[j] = add(G[j], mul(YC[j + 1], add(cm(1 / (4 * Bc), YC[j + 1]), cm(Q(1, 2), KAP2))))
    return G

def footw(items, has33, w33):                                   # GG:216-230
    fw = ZERO
    if has33:
        c1 = mul(cm(M1zq, w33), ETAP); fw = add(fw, add(cm(1 / DEL, mul(c1, KAP)), cm(1 / (4 * Q(1, 10) * AMIN), mul(c1, c1))))
    for it in items:
        if it[0] != 'L4': continue
        if it[1] == 3: fw = add(fw, mul(cm(M1zq / DEL, it[2]), ETAP))
        elif it[1] == 2: fw = add(fw, mul(cm(M1zq, it[2]), ETAP))
    return fw

T = GG.load_tables()
At = eval_At(GG.build_At(Uq))
OUTS = {}
for j in (0, 1, 2):
    items = GG_items = classify(T, j, At)
    yadd = outer_yadd(items) if j in (1, 2) else None             # EXP:206 yaddf for j in (1, 2)
    YC, w33, has33 = level(T, j, At, items, yadd, merge=(j == 2))
    G = ghat(YC, j)
    for k in range(j + 1): OUTS['Ghat_%d%d' % (j, k)] = G[k]
    OUTS['Ynext_%d' % j] = YC[j + 1]
    if j >= 1: OUTS['footw_%d' % j] = footw(items, has33, w33)
    if j == 2: OUTS['W33'] = w33

# ------------------------------------------------------------------ literal inputs and exact evaluation
import re
src = open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/NumUHair.lean', encoding='utf-8').read()
def litq(f): return Q(re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (f, f), src).group(1))
def dlit(n): return re.search(r'def %s : ℝ := ([0-9.e+-]+)' % n, src).group(1)
# etap = (15/8)/ln 2 <= ETAP_HI, chip = (15/8)/ln 1.5 <= CHIP_HI (rational upper bounds, checked in arb here; Lean: log_two_gt_d9, ell1 lower bound)
def ceil_dec(q, n):
    s_ = 10 ** n; return fmpq(-((-q.p * s_) // q.q), s_)
ETAP_HI = ceil_dec(Q(15, 8) / Q('0.6931471803'), 12); CHIP_HI = ceil_dec(Q(15, 8) / Q('0.4054651'), 12)
assert arb(ETAP_HI) > arb(15) / 8 / arb(2).log() and arb(CHIP_HI) > arb(15) / 8 / (arb(3) / 2).log()
# Lean side uses the lower bounds ln 2 >= 0.6931471803 (Mathlib Real.log_two_gt_d9) and ln 1.5 >= 0.4054651 (field ell1_lo)
assert Q(15, 8) / Q('0.6931471803') <= ETAP_HI and Q(15, 8) / Q('0.4054651') <= CHIP_HI, (float(Q(15, 8) / Q('0.4054651')))
XL = [litq(n) for n in NAMES[:23]] + [ETAP_HI, CHIP_HI]
VAL = []
for nd in NODES:
    if nd[0] == 'c': VAL.append(fmpq(nd[1], nd[2]))
    elif nd[0] == 'v': VAL.append(XL[nd[1]])
    elif nd[0] == 'add': VAL.append(VAL[nd[1]] + VAL[nd[2]])
    else: VAL.append(VAL[nd[1]] * VAL[nd[2]])
EX = json.load(open('/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json'))['fields']
LITN = {o: dlit('lit_' + o) for o in OUTS}
report = {}
for o, e in OUTS.items():
    v = VAL[e.i]; lit_ = Q(LITN[o]); enc = arb(EX[o]['arb_ball'])
    report[o] = dict(exact_at_lits=float(v), lit=LITN[o], export_arb=EX[o]['arb_ball'][:40], rel_vs_export=float((arb(v) - enc.mid()) / arb(v)) if v else 0,
                     room=float(lit_ / v) if v else None, ok=bool(v <= lit_))
    print('%-9s exact %.15g  lit %s  room %.9f  rel-vs-export %.3e  %s' % (o, float(v), LITN[o], report[o]['room'], report[o]['rel_vs_export'], 'OK' if v <= lit_ else 'FAIL'))
# ------------------------------------------------------------------ reachable nodes and Lean emission
need = set(); stack = [e.i for e in OUTS.values()]
while stack:
    i = stack.pop()
    if i in need: continue
    need.add(i); nd = NODES[i]
    if nd[0] in ('add', 'mul'): stack += [nd[1], nd[2]]
order = sorted(need)
print('nodes total', len(NODES), 'reachable', len(order))
def ref(i):
    nd = NODES[i]
    if nd[0] == 'c': return '(.c %d %d)' % (nd[1], nd[2])
    if nd[0] == 'v': return '(.v %d)' % nd[1]
    return 'g%d' % i
def rq(q):
    q = fmpq(q); return '(%d / %d : ℝ)' % (q.p, q.q) if q.q != 1 else '(%d : ℝ)' % q.p
L = []; w = L.append
sha_t = hashlib.sha256(open(GG.TABLES, 'rb').read()).hexdigest()
w('import CWFlow.Hairclip.LemmaU.QHDefs\nimport Mathlib.Analysis.Complex.ExponentialBounds\n')
w('/-!\n# Lemma U, unit QH: `Ĝ`, `Y_next`, `footw`, `W₃₃` re-derived in Lean (closed arithmetic, no fields)\n')
w('GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/QH/tools/gen_ghat_pe.py` (symbolic replay of `u_export.py:197–262`:')
w('`g_ghat.run_levels` + `outer_foot` Y-adds + merged level 2 (`ε = 1/10`) + `inner_footw`; tables `tables_exact.pkl` sha256')
w('`%s`). Do not edit by hand.\n' % sha_t)
w('Each output is `PE.eval x e` for an expression `e : PE` built from `+`, `×` and nonnegative rational constants only, over the')
w('25 inputs `x 0..24` = `Fa_0..8_base, Fb_0..8_base, Γ₁..₃(Θφ), κ̃, κ̃₂, η′_max = (15/8)/ln 2, sup|χ′| = (15/8)/ℓ₁` (`PE.inputNames`).')
w('Hence (`PE.eval_mono`) every output is monotone in the inputs on the nonnegative orthant: with the true inputs `≤` the field')
w('literals (`QLink`, `NumUHair`), the true-route value is `≤` the value at `xLit`, which is `≤` the `NumUHair` derived literal')
w('(`*_le_lit`, exact rational arithmetic). `xLit` uses the rational upper bounds `η′_max ≤ %s`, `sup|χ′| ≤ %s`' % (ETAP_HI, CHIP_HI))
w('(from `ln 2 ≥ 0.6931471803`, `ℓ₁ ≥ 0.4054651`; `etap_le`, `chip_le`).')
w('-/\n')
w('noncomputable section\n\nnamespace CWFlow.Hairclip.Step3.LemmaU.NumUHair\n')
w('/-- Expressions with `+`, `×` and nonnegative rational constants `n/d` (`n d : ℕ`). -/')
w('inductive PE where\n  | v (i : ℕ)\n  | c (n d : ℕ)\n  | add (a b : PE)\n  | mul (a b : PE)\n')
w('namespace PE\n')
w('/-- Evaluation at an input vector. -/')
w('def eval (x : ℕ → ℝ) : PE → ℝ\n  | v i => x i\n  | c n d => (n : ℝ) / d\n  | add a b => eval x a + eval x b\n  | mul a b => eval x a * eval x b\n')
w('theorem eval_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : ∀ e : PE, 0 ≤ eval x e')
w('  | v i => hx i\n  | c n d => by simp only [eval]; positivity\n  | add a b => add_nonneg (eval_nonneg hx a) (eval_nonneg hx b)')
w('  | mul a b => mul_nonneg (eval_nonneg hx a) (eval_nonneg hx b)\n')
w('/-- **Monotonicity** on the nonnegative orthant. -/')
w('theorem eval_mono {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : ∀ e : PE, eval x e ≤ eval y e')
w('  | v i => hxy i\n  | c _ _ => le_rfl\n  | add a b => add_le_add (eval_mono hx hxy a) (eval_mono hx hxy b)')
w('  | mul a b => mul_le_mul (eval_mono hx hxy a) (eval_mono hx hxy b) (eval_nonneg hx b)')
w('      ((eval_nonneg hx a).trans (eval_mono hx hxy a))\n')
w('/-- Input names, in index order. -/')
w('def inputNames : List String := [%s]\n' % ', '.join('"%s"' % n for n in NAMES))
w('end PE\n')
w('open PE\n')
w('/-! ### The expression DAG -/\n')
for i in order:
    nd = NODES[i]
    if nd[0] in ('add', 'mul'):
        w('def g%d : PE := .%s %s %s' % (i, nd[0], ref(nd[1]), ref(nd[2])))
w('')
for o, e in OUTS.items(): w('/-- `%s` (`EXP` field `%s`). -/\ndef E_%s : PE := %s' % (o, o, o, ref(e.i)))
w('')
w('/-- The literal input vector: the `NumUHair` literals of the 23 field inputs and the rational upper bounds of `η′_max`, `sup|χ′|`. -/')
w('def xLit : ℕ → ℝ')
for i, n in enumerate(NAMES):
    lit_s = re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (n, n), src).group(1) if i < 23 else str(XL[i])
    w('  | %d => %s' % (i, lit_s if i < 23 else '%s' % (ETAP_HI if n == 'etap' else CHIP_HI)))
w('  | _ => 0\n')
w('theorem etap_le : (15 / 8) / Real.log 2 ≤ xLit 23 := by')
w('  have h := Real.log_two_gt_d9\n  rw [div_le_iff₀ (by linarith)]\n  simp only [xLit]\n  nlinarith\n')
w('theorem chip_le (h : (0.4054651 : ℝ) ≤ ell1) : (15 / 8) / ell1 ≤ xLit 24 := by')
w('  rw [div_le_iff₀ (by linarith)]\n  simp only [xLit]\n  nlinarith\n')
w('/-! ### Exact values at `xLit` (bottom-up) -/\n')
def lean_lit_of_input(i): return None
for i in order:
    nd = NODES[i]
    if nd[0] not in ('add', 'mul'): continue
    deps = [d for d in (nd[1], nd[2]) if NODES[d][0] in ('add', 'mul')]
    simps = ', '.join(['g%d' % i, 'PE.eval'] + ['g%d_ev' % d for d in deps])
    hasv = any(NODES[d][0] == 'v' for d in (nd[1], nd[2]))
    w('theorem g%d_ev : PE.eval xLit g%d = %s := by\n  simp only [%s%s]; norm_num' % (i, i, rq(VAL[i]), simps, ', xLit' if hasv else ''))
w('')
w('/-! ### The derived literals -/\n')
for o, e in OUTS.items():
    i = e.i
    w('theorem %s_le_lit : PE.eval xLit E_%s ≤ lit_%s := by' % (o, o, o))
    if NODES[i][0] in ('add', 'mul'):
        w('  rw [E_%s, g%d_ev]; norm_num [lit_%s]' % (o, i, o))
    else:
        w('  simp only [E_%s, PE.eval, xLit]; norm_num [lit_%s]' % (o, o))
w('')
for o in ('Ghat_22', 'Ynext_2', 'footw_2', 'W33'):
    w("/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.%s_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/" % o)
    w('#guard_msgs in #print axioms %s_le_lit\n' % o)
w("/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.PE.eval_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/")
w('#guard_msgs in #print axioms PE.eval_mono\n')
w('end CWFlow.Hairclip.Step3.LemmaU.NumUHair')
open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(L) + '\n')
json.dump(dict(outputs=report, nodes_total=len(NODES), nodes_reachable=len(order), etap_hi=str(ETAP_HI), chip_hi=str(CHIP_HI), tables_sha256=sha_t),
          open(sys.argv[1] + '.json', 'w'), indent=1)
