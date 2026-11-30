"""fork D3: generate SAD1/PW2OutPt.lean: pointwise bound of the post-IBP outer integrand Fo (out/d3_ftc.json) into the outer
classes, pure real, with the O-box jet bounds as decimal upper literals (exact Lean forms at a = FaO, b = FbO, a4,b4 = Fa4O,Fb4O,
M1 = 1, Um = 81/500; rounded up to 17 significant digits). Exact pre-check: every class coefficient sum <= NumD1L2Comps literal.
Writes also out/d3_pt.json (constants: exact, literal; slacks)."""
import json, re, math
from fractions import Fraction as Fr
import sympy as sp
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
d = json.load(open(OUT + 'd3_ftc.json'))
# ---------------- exact jet constants (same forms as d3_gen.py)
def lean_list(name):
    t = open(H + 'PW0Num.lean').read().split('def %s : ℕ → ℝ' % name)[1]
    return [Fr(x) for x in re.findall(r'\|\s*\d\s*=>\s*([0-9.e+\-]+)', t)[:4]]
A_ = lean_list('FaO'); B_ = lean_list('FbO')
a4 = Fr('7.200200021267e1'); b4 = Fr('2.7069260835648e2')
p = Fr(5123, 5000); M1 = Fr(1); Um = Fr(81, 500); Z0 = Fr(331, 500); Z1 = Fr(583, 500)
aa = lambda k: A_[k]; bb = lambda k: B_[k]; c1 = p*p - p
J = {}
J['a00'] = {(): aa(1)*c1*Um + bb(1)*p**2*Um**2}
J['a01'] = {(): aa(1)*c1*p*Um + bb(1)*(2*p)*p**2*Um**2 + aa(2)*M1*c1*Um + bb(2)*M1*p**2*Um**2}
J['a02'] = {(): aa(1)*c1*p**2*Um + bb(1)*(2*p)**2*p**2*Um**2 + 2*(aa(2)*M1*c1*p*Um + bb(2)*M1*(2*p)*p**2*Um**2)
               + (aa(3)*M1**2 + aa(2)*p**2*Um)*c1*Um + (bb(3)*M1**2 + bb(2)*p**2*Um)*p**2*Um**2,
           (2,): aa(2)*c1*Um + bb(2)*p**2*Um**2}
J['a03'] = {(): c1*Um*(a4*M1**3 + 3*aa(3)*M1*(p**2*Um) + aa(2)*(p**3*Um)) + 3*(c1*(p*Um)*(aa(3)*M1**2 + aa(2)*(p**2*Um)))
               + 3*(c1*(p**2*Um)*(aa(2)*M1)) + c1*(p**3*Um)*aa(1) + p**2*Um**2*(b4*M1**3 + 3*bb(3)*M1*(p**2*Um) + bb(2)*(p**3*Um))
               + 3*(2*p*(p**2*Um**2)*(bb(3)*M1**2 + bb(2)*(p**2*Um))) + 3*((2*p)**2*(p**2*Um**2)*(bb(2)*M1)) + (2*p)**3*(p**2*Um**2)*bb(1),
           (2,): c1*Um*(3*aa(3)*M1) + 3*(c1*(p*Um)*aa(2)) + p**2*Um**2*(3*bb(3)*M1) + 3*(2*p*(p**2*Um**2)*bb(2)),
           (3,): c1*Um*aa(2) + p**2*Um**2*bb(2)}
J['a10'] = {(): aa(0) + bb(0)*(M1 + p*Um)}
J['a11'] = {(): aa(1)*M1 + bb(0)*(2*p**2*Um) + bb(1)*M1*(M1 + p*Um), (2,): bb(0)}
J['r12'] = {(): aa(1)*p**2*Um + aa(2)*M1**2 + 2*bb(0)*p**3*Um + 5*p**2*Um*M1*bb(1) + p**3*Um**2*bb(1) + bb(2)*M1**2*(M1 + p*Um),
            (2,): aa(1) + bb(1)*(3*M1 + p*Um)}
J['a13'] = {(): M1**4*bb(3) + M1**3*Um*bb(3)*p + M1**3*aa(3) + 9*M1**2*Um*bb(2)*p**2 + 3*M1*Um**2*bb(2)*p**3 + 3*M1*Um*aa(2)*p**2
               + 7*M1*Um*bb(1)*p**3 + 7*Um**2*bb(1)*p**4 + Um*aa(1)*p**3 + 2*Um*bb(0)*p**4,
            (2,): 6*M1**2*bb(2) + 3*M1*Um*bb(2)*p + 3*M1*aa(2) + 9*Um*bb(1)*p**2, (3,): 4*M1*bb(1) + Um*bb(1)*p + aa(1),
            (4,): bb(0), (2, 2): 3*bb(1)}
J['a20'] = {(): aa(0)}
J['a21'] = {(): aa(1)*M1}
J['a22'] = {(): aa(2)*M1**2 + aa(1)*p**2*Um, (2,): aa(1)}
J['r23'] = {(): M1**3*aa(3) + 3*M1*Um*aa(2)*p**2 + Um*aa(1)*p**3, (2,): 3*M1*aa(2)}
J['cB'] = {(): bb(0)}; J['cA'] = {(): aa(1)}; J['cBv'] = {(): bb(1)*M1}; J['cAv'] = {(): aa(2)*M1}
def up17(x):
    """decimal string >= x, 17 significant digits"""
    if x == 0: return '0'
    e = math.floor(math.log10(float(x))) - 16
    q = Fr(10)**e if e >= 0 else Fr(1, 10**(-e))
    n = -((-x) // q)  # ceil
    v = n*q; assert v >= x
    s = '%de%d' % (n, e)
    assert Fr(s) == v and Fr(s) >= x
    return s
LIT = {k: {X: up17(v) for X, v in dct.items()} for k, dct in J.items()}
JL = {k: {X: Fr(v) for X, v in dct.items()} for k, dct in LIT.items()}
# ---------------- monomials of Fo after a12 -> r12 + cB z3, a23 -> r23 + cA z3
names = {}
F = sp.sympify(d['F'])
S = {n: sp.Symbol(n) for n in ['r12', 'r23']}
a12, a23, cB, cA, z3 = sp.Symbol('a1_2'), sp.Symbol('a2_3'), sp.Symbol('cB'), sp.Symbol('cA'), sp.Symbol('z3')
Fs = sp.expand(F.subs({a12: S['r12'] + cB*z3, a23: S['r23'] + cA*z3}))
mons = []
for t in sp.Add.make_args(Fs):
    c, rest = t.as_coeff_Mul(); fs = rest.as_powers_dict()
    assert fs.pop(sp.Symbol('K')) == 1
    ps = [s for s in fs if s.name[0] == 'p']; assert len(ps) == 1 and fs[ps[0]] == 1; pk = ps[0].name; fs.pop(ps[0])
    zs = []
    for s_ in list(fs):
        if s_.name[0] == 'z': zs += [int(s_.name[1])]*int(fs.pop(s_))
    rest_ = {s_.name: int(e) for s_, e in fs.items()}
    if rest_ == {'cB1': 1, 'V1': 1}: A = 'cBv'
    elif rest_ == {'cA2': 1, 'V1': 1}: A = 'cAv'
    else:
        assert len(rest_) == 1 and list(rest_.values()) == [1], rest_
        A = list(rest_)[0].replace('_', '')
        A = {'a12': None, 'a23': None}.get(A, A)
        assert A is not None
    assert A in J, A
    zs = sorted(zs); assert len(zs) in (2, 3)
    mons.append(dict(c=Fr(int(c.p), int(c.q)), p=pk, A=A, zs=zs))
SUPZ = {0: Z0, 1: Z1}
def classify(m, X):
    I = sorted(m['zs'] + list(X)); folds = []
    while len(I) > 2 and I[0] < 2: folds.append(I[0]); I = I[1:]
    I = tuple(I)
    kap = m['A'] in ('cB', 'cA', 'cBv', 'cAv') and I == (2, 2, 2)
    if kap: I = ('Kb',) if m['A'] in ('cB', 'cBv') else ('Ka',)
    return I, folds
NAME = {(0, 2): 'cls02_sup_w', (1, 2): 'cls12_sup_w', (2, 2): 'cls22_sup_w', (2, 2, 2): 'cls222_K', (2, 3): 'cls23_K',
        (2, 4): 'cls24_sup_w2_over_Theta', ('Ka',): 'cls223a1_Kprime', ('Kb',): 'cls223b0_Kprime'}
csrc = open(H + 'NumD1L2Comps.lean').read(); lit = {}; lord = {}
for mm in re.finditer(r'def c_F4_outer_2_(\w+) : Comps := \[(.*)\]', csrc):
    lst = re.findall(r'\((\d+), (\d+), ([0-9.e+\-]+)\)', mm.group(2))
    lit[mm.group(1)] = {'p%s%s' % (x, y): Fr(c) for x, y, c in lst}; lord[mm.group(1)] = [('p%s%s' % (x, y), c) for x, y, c in lst]
gam = {}
for m in mons:
    for X, L in JL[m['A']].items():
        I, folds = classify(m, X)
        fac = Fr(1)
        for f in folds: fac *= SUPZ[f]
        g = abs(m['c'])*L*fac
        if I in (('Ka',), ('Kb',)): g *= 3
        gam.setdefault(I, {}); gam[I][m['p']] = gam[I].get(m['p'], Fr(0)) + g
ok = True; slack = {}
for I, dd in gam.items():
    for pk, g in dd.items():
        L = lit[NAME[I]].get(pk)
        if L is None or g > L: ok = False; print('FAIL', I, pk, float(g), L)
        else: slack['%s/%s' % (NAME[I], pk)] = float((L - g)/L)
print('pointwise pre-check:', 'ALL OK' if ok else 'FAIL', 'min rel slack', min(slack.values()), len(mons), 'monomials')
assert ok
# ---------------- Lean generation
def rl(c):
    c = Fr(c)
    return '(%d : ℝ)' % c.numerator if c.denominator == 1 else '((%d : ℝ) / %d)' % (c.numerator, c.denominator)
ZV = {0: 'z0', 1: 'z1', 2: 'z2', 3: 'z3', 4: 'z4'}
AV = {0: '|z0|', 1: '|z1|', 2: '|z2|', 3: '|z3|', 4: '|z4|'}
ZL = {0: '(331 / 500 : ℝ)', 1: '(583 / 500 : ℝ)'}
MCL = {(0, 2): '(|z0| * |z2|)', (1, 2): '(|z1| * |z2|)', (2, 2): '(|z2| * |z2|)', (2, 4): '(|z2| * |z4|)', (2, 3): '(|z2| * |z3|)',
       (2, 2, 2): '(|z2| * |z2| * |z2|)', ('Ka',): '(|z2| * |z2| * |z2|)', ('Kb',): '(|z2| * |z2| * |z2|)'}
def cnm(A, X): return 'c%s_%s' % (A, ''.join(str(x) for x in X) or '0')
def cn(A, X): return '(%s : ℝ)' % LIT[A][X]
AVAR = {'a00': 'a00', 'a01': 'a01', 'a02': 'a02', 'a03': 'a03', 'a10': 'a10', 'a11': 'a11', 'r12': 'r12', 'a13': 'a13', 'a20': 'a20',
        'a21': 'a21', 'a22': 'a22', 'r23': 'r23', 'cB': 'cB', 'cA': 'cA', 'cBv': '(cB1 * v1)', 'cAv': '(cA2 * v1)'}
def abd(A):
    parts = []
    for X in J[A]:
        if X == (): parts.append(cn(A, X))
        else: parts.append('%s * %s' % (cn(A, X), ' * '.join(AV[x] for x in X)))
    return ' + '.join(parts)
# LHS: Fo body with variables
def atom(nm):
    if nm == 'K': return 'k'
    if nm[0] == 'p': return nm
    if nm == 'a1_2': return '(r12 + cB * z3)'
    if nm == 'a2_3': return '(r23 + cA * z3)'
    if nm[0] == 'a': return nm.replace('_', '')
    if nm[0] == 'z': return nm
    return {'cB': 'cB', 'cA': 'cA', 'cB1': 'cB1', 'cA2': 'cA2', 'V1': 'v1'}[nm]
def monoF(expr):
    out = []
    for t in sp.Add.make_args(sp.expand(sp.sympify(expr))):
        c, rest = t.as_coeff_Mul(); fac = []
        for f in sp.Mul.make_args(rest):
            b, ex = f.as_base_exp(); fac += [str(b)]*int(ex)
        out.append((c, sorted(fac)))
    return out
LHS = '\n      + '.join('%s * (%s)' % (rl(Fr(int(c.p), int(c.q))), ' * '.join(atom(f) for f in fac)) for c, fac in monoF(d['F']))
ORDER = [(0, 2), (1, 2), (2, 2), (2, 4), (2, 3), (2, 2, 2), ('Ka',), ('Kb',)]
def rhs_cls(I):
    lst = lord[NAME[I]]
    s = ' + '.join('%s * |%s|' % (c, pk) for pk, c in lst)
    if I in (('Ka',), ('Kb',)): return 'k * (%s) / 3 * %s' % (s, MCL[I])
    return 'k * (%s) * %s' % (s, MCL[I])
RHS = '\n      + '.join(rhs_cls(I) for I in ORDER)
csts = sorted(set((A, X) for A in J for X in J[A]))
hyps = []
for A in ['a00', 'a01', 'a02', 'a03', 'a10', 'a11', 'r12', 'a13', 'a20', 'a21', 'a22', 'r23', 'cB', 'cA']:
    hyps.append('(h%s : |%s| ≤ %s)' % (A, A, abd(A)))
hyps += ['(hcB1 : |cB1| ≤ %s)' % cn('cBv', ()), '(hcA2 : |cA2| ≤ %s)' % cn('cAv', ()), '(hv1 : |v1| ≤ 1)',
         '(hz0 : |z0| ≤ 331 / 500)', '(hz1 : |z1| ≤ 583 / 500)', '(hk : 0 ≤ k)']
Lh = ['import CWFlow.Hairclip.SAD1.PW2OutTools', '',
      '/-!', '# D1_L2 fork D3: the outer integrand `Fo` bounded pointwise by the outer classes (pure real)', '',
      'GENERATED by `writeup/lean_wp/D1_L2/tools/d3_gen_pt.py` (exact pre-check in the same script: every class coefficient',
      'sum ≤ the `NumD1L2Comps` (L2c) literal; `out/d3_pt.json`). Variables: `k = εω`, `pMQ = BO M Q (tout s)`, the jets `aIR = A_I^{(R)}`,',
      '`r12 = A₁″ − 𝔟(V)z₃`, `r23 = A₂‴ − 𝔞′(V)z₃` (top-jet splits), `cB = 𝔟(V)`, `cA = 𝔞′(V)`, `cB1 = 𝔟′(V)`, `cA2 = 𝔞″(V)`, `v1 = V₁`.',
      'The jet constants `c…` are decimal upper bounds of the O-box forms (`PW2OutCst.lean` proves `form ≤ literal`).', '-/', '',
      'open Set Real', '', 'set_option linter.dupNamespace false', '', 'noncomputable section', '',
      'namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D3', '']
Lh.append('-- jet constants (decimal upper bounds, inlined): ' + ', '.join('%s = %s' % (cnm(A, X), LIT[A][X]) for (A, X) in csts))
Lh += ['']
# per-monomial lemmas
mlem = []
for j, m in enumerate(mons):
    c = m['c']; ca = abs(c)
    W = ' * '.join(ZV[z] for z in m['zs']); Wa = ' * '.join(AV[z] for z in m['zs'])
    A = m['A']; Ab = abd(A)
    terms = []; facts = []; combo = ['hm']
    for X, L in J[A].items():
        P = list(m['zs']) + list(X)
        I, folds = classify(m, X)
        Zs = []
        cur = sorted(P)
        for f in folds:
            cur.remove(f)
            S_ = 'k * |%s| * %s' % (m['p'], ' * '.join([AV[x] for x in cur] + [ZL[z] for z in Zs]))
            fn = 'f%d' % len(facts)
            facts.append('  have %s : %s * %s ≤ %s * %s := mul_le_mul_of_nonneg_left %s (by have := abs_nonneg %s; positivity)'
                         % (fn, '(' + S_ + ')', AV[f], '(' + S_ + ')', ZL[f], 'hz%d' % f, m['p']))
            combo.append('(%s * %s) * %s' % (rl(ca), cn(A, X), fn))
            Zs.append(f)
        coef = ' * '.join([rl(ca), cn(A, X)] + [ZL[z] for z in Zs])
        terms.append((I, m['p'], coef))
    rhs = ' + '.join('(%s) * (k * |%s| * %s)' % (co, pk, MCL[I]) for I, pk, co in terms)
    hA = 'h%s' % A if A not in ('cBv', 'cAv') else 'h%sv' % A[:2]
    mlem.append(dict(j=j, c=c, A=A, W=W, p=m['p'], terms=terms, folds=sorted(set(f for X in J[A] for f in classify(m, X)[1]))))
    need = ['(hk : 0 ≤ k)']
    if A in ('cBv', 'cAv'):
        vv = 'cB1' if A == 'cBv' else 'cA2'
        need += ['(h%s : |%s| ≤ %s)' % (vv, vv, cn(A, ())), '(hv1 : |v1| ≤ 1)']
    else:
        need += ['(%s : |%s| ≤ %s)' % (hA, A, Ab)]
    for f in mlem[-1]['folds']:
        need += ['(hz%d : |z%d| ≤ %s)' % (f, f, ZL[f].strip('()').replace(' : ℝ', ''))]
    vars_ = sorted(set(['k', m['p']] + [ZV[z] for z in range(5)] + ([AVAR[A]] if A not in ('cBv', 'cAv') else (['cB1', 'v1'] if A == 'cBv' else ['cA2', 'v1']))))
    mlem[-1]['need'] = need
    mlem[-1]['vars'] = None
    hc = '(le_of_eq (abs_of_nonneg (by norm_num)))' if c >= 0 else '(le_of_eq ((abs_of_neg (by norm_num)).trans (by norm_num)))'
    ca_s = rl(c) if c >= 0 else rl(-c)
    combo2 = combo
    rhs2 = rhs
    stmt_ = ' '.join(need) + ' ' + rhs2 + ' ' + W + ' ' + AVAR[A] + ' ' + m['p']
    vars_ = [v for v in vars_ if re.search(r'(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])' % v, stmt_)]
    mlem[-1]['vars'] = vars_
    Lh += ['theorem mono_%d {%s : ℝ} %s :' % (j, ' '.join(vars_), ' '.join(need)),
           '    %s * (k * (%s * (%s * (%s)))) ≤ %s := by' % (rl(c), m['p'], AVAR[A], W, rhs2)]
    if A == 'cBv':
        Lh.append('  have hcBv : |cB1 * v1| ≤ %s := by rw [abs_mul]; nlinarith [abs_nonneg cB1, abs_nonneg v1]' % cn('cBv', ()))
    if A == 'cAv':
        Lh.append('  have hcAv : |cA2 * v1| ≤ %s := by rw [abs_mul]; nlinarith [abs_nonneg cA2, abs_nonneg v1]' % cn('cAv', ()))
    Lh += ['  have hm := mono_bd (c := %s) (ca := %s) (p := %s) (W := %s) (Wa := %s) %s hk %s (by simp only [abs_mul])'
           % (rl(c), ca_s, m['p'], W, Wa, hc, hA)]
    Lh += facts
    Lh += ['  linear_combination %s' % ' + '.join(combo2), '']
# final theorem, split: fo_eq (ring), fo_ch_c (chunks), fo_rg (ring), fo_fin (slacks), fo_pt (chain)
allv = sorted(set(['k', 'p10', 'p11', 'p12', 'p20', 'p21', 'p22', 'p30', 'p31', 'a00', 'a01', 'a02', 'a03', 'a10', 'a11', 'a13', 'a20',
                   'a21', 'a22', 'r12', 'r23', 'cB', 'cA', 'cB1', 'cA2', 'v1', 'z0', 'z1', 'z2', 'z3', 'z4']))
VB = '{%s : ℝ}' % ' '.join(allv)
NA = ' '.join('(%s := %s)' % (v, v) for v in allv)
def tl(ml): return '%s * (k * (%s * (%s * (%s))))' % (rl(ml['c']), ml['p'], AVAR[ml['A']], ml['W'])
def tr(ml): return ' + '.join('(%s) * (k * |%s| * %s)' % (co, pk, MCL[I]) for I, pk, co in ml['terms'])
CH = 12
chunks = [mlem[i:i + CH] for i in range(0, len(mlem), CH)]
Lh += ['theorem fo_eq %s :' % VB, '    %s\n      = %s := by ring' % (LHS, ' + '.join('(%s)' % ' + '.join(tl(ml) for ml in ch) for ch in chunks)), '']
for ci, ch in enumerate(chunks):
    need = []
    for ml in ch:
        for nd in ml['need']:
            if nd not in need: need.append(nd)
    Lh += ['theorem fo_ch_%d %s %s :' % (ci, VB, ' '.join(need)),
           '    %s ≤ %s := by' % (' + '.join(tl(ml) for ml in ch), ' + '.join(tr(ml) for ml in ch))]
    for ml in ch:
        args = [nd[1:].split(' :')[0] for nd in ml['need']]
        Lh.append('  have t%d := mono_%d %s %s' % (ml['j'], ml['j'], ' '.join('(%s := %s)' % (v, v) for v in ml['vars']), ' '.join(args)))
    Lh += ['  linear_combination %s' % ' + '.join('t%d' % ml['j'] for ml in ch), '']
    chunks[ci] = (ch, need)
GAM = {}
for ml in mlem:
    for I, pk, co in ml['terms']:
        GAM.setdefault((I, pk), []).append(co)
GK = sorted(GAM.items(), key=lambda kv: str(kv[0]))
GSUM = ' + '.join('(%s) * (k * |%s| * %s)' % (' + '.join('(%s)' % c_ for c_ in cos), pk, MCL[I]) for (I, pk), cos in GK)
TRS = ' + '.join('(%s)' % ' + '.join(tr(ml) for ml in ch) for ch, _ in chunks)
Lh += ['theorem fo_rg %s :' % VB, '    %s\n      = %s := by ring' % (TRS, GSUM), '']
Lh += ['theorem fo_fin %s (hk : 0 ≤ k) :' % VB, '    %s\n      ≤ %s := by' % (GSUM, RHS)]
sl = []
for n, ((I, pk), cos) in enumerate(GK):
    Ls = dict(lord[NAME[I]])[pk]
    if I in (('Ka',), ('Kb',)): Ls = '(%s / 3)' % Ls
    M = MCL[I]
    G = ' + '.join('(%s)' % c_ for c_ in cos)
    Lh.append('  have s%d : (%s) * (k * |%s| * %s) ≤ %s * (k * |%s| * %s) :=' % (n, G, pk, M, Ls, pk, M))
    Lh.append('    mul_le_mul_of_nonneg_right (by norm_num) (by have := abs_nonneg %s; positivity)' % pk)
    sl.append('s%d' % n)
Lh.append('  linear_combination %s' % ' + '.join(sl))
Lh += ['', '/-- **The outer integrand bounded pointwise by the classes.** -/',
       'theorem fo_pt %s %s :' % (VB, 'HYPS'), '    %s\n      ≤ %s := by' % (LHS, RHS),
       '  rw [fo_eq %s]' % NA]
for ci, (ch, need) in enumerate(chunks):
    Lh.append('  have h%d := fo_ch_%d %s %s' % (ci, ci, NA, ' '.join(nd[1:].split(' :')[0] for nd in need)))
acc = 'h0'
for ci in range(1, len(chunks)): acc = 'add_le_add (%s) h%d' % (acc, ci)
Lh += ['  exact (%s).trans ((fo_rg %s).le.trans (fo_fin %s hk))' % (acc, NA, NA)]
Lh += ['', '/-- info: \'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.fo_pt\' depends on axioms: [propext, Classical.choice, Quot.sound] -/',
       '#guard_msgs (whitespace := lax) in #print axioms fo_pt', '']
HY = ' '.join(hyps)
Lh = [l.replace('HYPS', HY) for l in Lh]
open(H + 'PW2OutPt.lean', 'w').write('\n'.join(Lh) + '\nend CWFlow.Hairclip.Step3.SA.D1.PW2.D3\n')
json.dump(dict(consts={'%s_%s' % (A, X): dict(exact=str(J[A][X]), lit=LIT[A][X]) for A in J for X in J[A]},
               gam={str(I): {k: str(v) for k, v in dd.items()} for I, dd in gam.items()}, slack=slack, n_mons=len(mons)),
          open(OUT + 'd3_pt.json', 'w'), indent=1)
print('wrote', len(mons), 'monomial lemmas')
