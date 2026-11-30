#!/usr/bin/env python3
"""WP-23a unit U0 (FC-1, DESIGN_D1 §2.9): the SIGNED divergence-form identity (Id-j) of Lemma A:lem:id with an EXPLICIT flux.

Jet symbols at one point: e = eps (D e = -4 e), X_m = Xi^(m) (D X_m = X_{m+1}), a{i}_{r} = A_i^(r) (D a_{i,r} = a_{i,r+1}), z_k (D z_k = z_{k+1}).
    G = a2_0 z2 + a1_0 z1 + a0_0 z0,   P = e (D^2 G - 5 D G + 6 G),   T_j = -2 X_0 z_j D^j P.
(Id-j)   T_j = sum_{a<=b<=j+2} C_ab z_a z_b + D Phi_j,   C_ab = e sum co_ab(m,i,r) X_m a{i}_r  (co signed, rational).
Phi_j is built by replaying the integrations by parts of the chain (lemmaS_prop1_sym.level: j IBPs T -> P, reduce_terms to indices <= j+2;
lemmaS_F1.div_form: one IBP of (a, j+2), a < j+2) with each flux recorded, then (Id-j) is checked by exact expansion (residual 0).
Checks: |co| = tables_exact.pkl entry by entry (the chain's certified tables, read-only); Lemma P signs (+4 on (2,2,0)@(j+1,j+1), +2 on
(3,2,0)@(j,j+1), -2 on (0,2,0)@(n,n); a3_signs.json); X_3 absent from Phi_j and from every C_ab except (j,j+1); the m-pattern; sizes per A_i.
Output: out/divform_L<levels>.json (signed tables, flux, sizes) and out/divAlg_L<levels>.lean.txt (statements for unit U4; NOT compiled).
Run: cd /home/claude/s1spec/writeup/lean_wp/WP23a_U0 && (ulimit -v 800000; PYTHONHASHSEED=0 nice -n 19 python3 -B tools/gen_divform.py [--levels 0 1])"""
import os, sys, json, pickle, hashlib, argparse, platform, resource
sys.dont_write_bytecode = True
import sympy as sp
HERE = '/home/claude/s1spec/writeup/lean_wp/WP23a_U0'
TAB = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/base_ibp/rigor/tables_exact.pkl'
SIGNS = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/a3_signs.json'
ap = argparse.ArgumentParser(); ap.add_argument('--levels', nargs='*', type=int, default=[0, 1]); CL = ap.parse_args()
LV = CL.levels; TAG = ''.join(str(j) for j in LV)

NX, NA, NZ = 10, 10, 14
e = sp.Symbol('e'); X = sp.symbols('X0:%d' % NX); Z = sp.symbols('z0:%d' % NZ)
Aa = {i: sp.symbols('a%d_0:%d' % (i, NA)) for i in range(3)}
DMAP = {e: -4 * e}
for m in range(NX - 1): DMAP[X[m]] = X[m + 1]
for k in range(NZ - 1): DMAP[Z[k]] = Z[k + 1]
for i in range(3):
    for r in range(NA - 1): DMAP[Aa[i][r]] = Aa[i][r + 1]
def D(p, k=1):
    for _ in range(k):
        p = sp.expand(p); q = 0
        for v in p.free_symbols:
            assert v in DMAP, ('jet order exceeded', v)
            q += sp.diff(p, v) * DMAP[v]
        p = sp.expand(q)
    return p

def quad(expr):
    """expand a quadratic form in z: dict (a,b) -> coefficient (a <= b)"""
    P_ = sp.Poly(sp.expand(expr), *Z); out = {}
    for mon, c in P_.terms():
        idx = [k for k, pw in enumerate(mon) for _ in range(pw)]; assert len(idx) == 2, mon
        a, b = sorted(idx); out[(a, b)] = sp.expand(out.get((a, b), 0) + c.as_expr())
    return {k: v for k, v in out.items() if v != 0}
def form(t): return sp.expand(sum(c * Z[a] * Z[b] for (a, b), c in t.items()))

def level(j):
    n = j + 2
    G = Aa[2][0] * Z[2] + Aa[1][0] * Z[1] + Aa[0][0] * Z[0]
    Pf = sp.expand(e * (D(G, 2) - 5 * D(G) + 6 * G))
    T = sp.expand(-2 * X[0] * Z[j] * D(Pf, j))
    # step 1: j IBPs  f D^j g = (-1)^j (D^j f) g + D( sum_{k<j} (-1)^k D^k f D^{j-1-k} g ),  f = X0 z_j, g = P
    f = X[0] * Z[j]
    Phi1 = sp.expand(-2 * sum(((-1)**k * D(f, k) * D(Pf, j - 1 - k) for k in range(j)), sp.Integer(0)))
    Pj = sp.expand(-2 * (-1)**j * D(f, j) * Pf)
    assert sp.expand(T - Pj - D(Phi1)) == 0
    # step 2: reduce_terms (indices <= n)
    terms = quad(Pj); Phi2 = sp.Integer(0)
    def add(k, v):
        k = tuple(sorted(k)); terms[k] = sp.expand(terms.get(k, 0) + v)
    while True:
        bad = [k for k in terms if k[1] > n and terms[k] != 0]
        if not bad: break
        a, b = max(bad, key=lambda k: (k[1], k[0])); c = terms.pop((a, b))
        assert b != a, 'diag index > n'
        if b == a + 1: add((a, a), -sp.Rational(1, 2) * D(c)); Phi2 += sp.Rational(1, 2) * c * Z[a]**2
        else: add((a + 1, b - 1), -c); add((a, b - 1), -D(c)); Phi2 += c * Z[a] * Z[b - 1]
    terms = {k: v for k, v in terms.items() if v != 0}
    Q = dict(terms); Phi2 = sp.expand(Phi2)
    assert sp.expand(Pj - form(Q) - D(Phi2)) == 0
    # step 3: div_form (pairs (a, n), a < n: one more IBP)
    out = {}; Phi3 = sp.Integer(0)
    def add3(k, v):
        k = tuple(sorted(k)); out[k] = sp.expand(out.get(k, 0) + v)
    for (a, b), c in Q.items():
        if b < n or (a, b) == (n, n): add3((a, b), c)
        elif a == n - 1: add3((a, a), -sp.Rational(1, 2) * D(c)); Phi3 += sp.Rational(1, 2) * c * Z[a]**2
        else: add3((a + 1, n - 1), -c); add3((a, n - 1), -D(c)); Phi3 += c * Z[a] * Z[n - 1]
    Cf = {k: v for k, v in out.items() if v != 0}; Phi3 = sp.expand(Phi3)
    Phi = sp.expand(Phi1 + Phi2 + Phi3)
    resid = sp.expand(T - form(Cf) - D(Phi))
    return dict(T=T, C=Cf, Phi=Phi, resid=resid, Phi_parts=(Phi1, Phi2, Phi3))

def monotab(c):
    """C_ab -> {(m,i,r): co} (each term = co * e * X_m * a{i}_r)"""
    tab = {}
    for term in sp.Add.make_args(sp.expand(c)):
        co, rest = term.as_coeff_Mul(); fs = sp.Mul.make_args(rest)
        assert e in fs and len(fs) == 3, term
        xm = [f for f in fs if f in X]; ai = [f for f in fs if f not in X and f != e]; assert len(xm) == 1 and len(ai) == 1, term
        m = X.index(xm[0]); nm = str(ai[0]); i, r = int(nm[1]), int(nm.split('_')[1])
        tab[(m, i, r)] = tab.get((m, i, r), 0) + co
    return {k: v for k, v in tab.items() if v != 0}

def split_i(expr, i):
    """the part of a polynomial linear in (A_0, A_1, A_2) that carries A_i"""
    return sp.expand(sum((t for t in sp.Add.make_args(sp.expand(expr)) if any(s in Aa[i] for s in t.free_symbols)), sp.Integer(0)))
def nterms(expr): return 0 if expr == 0 else len(sp.Add.make_args(sp.expand(expr)))
def maxord(expr, syms): return max([syms.index(s) for s in expr.free_symbols if s in syms], default=-1)

TABS = pickle.load(open(TAB, 'rb')); SG = json.load(open(SIGNS))['res']
res = {}; lean = ['-- WP-23a U0, gen_divform.py: (Id-j) split by A_i, for `ring` (unit U4).  NOT compiled.  e = eps, Xm = Xi^(m), ai_r = A_i^(r), zk = z_k.',
                  '-- Each statement: T_{j,i} = sum_{(a,b)} C^{(j)}_{ab,i} z_a z_b + D Phi_{j,i}  (D Phi expanded with D e = -4 e, D Xm = X(m+1), D ai_r = ai_(r+1), D zk = z(k+1)).', '']
for j in LV:
    n = j + 2; R = level(j)
    assert R['resid'] == 0, ('residual', j)
    tabs = {k: monotab(v) for k, v in R['C'].items()}
    # FC-1: |co| vs the chain's tables_exact.pkl
    ch = TABS[j]; mism = []
    assert set(tabs) == set(ch), ('pair sets differ', j, sorted(set(tabs) ^ set(ch)))
    for ab, t in tabs.items():
        if set(t) != set(ch[ab]): mism.append(('monomial sets', ab)); continue
        for k, co in t.items():
            if abs(co) != ch[ab][k]: mism.append((ab, k, str(co), str(ch[ab][k])))
    assert not mism, ('table mismatch', j, mism[:5])
    # Lemma P signs (a3_signs.json)
    h = tabs[(j + 1, j + 1)].get((2, 2, 0)); g = tabs[(j, j + 1)].get((3, 2, 0)); dn = tabs[(n, n)].get((0, 2, 0))
    assert (h, g, dn) == (4, 2, -2) and SG[str(j)]['lemmaP_signs_ok'] and SG[str(j)]['h_220_on_jp1jp1'] == str(h) and SG[str(j)]['g_320_on_jjp1'] == str(g)
    # X_3 (and higher) absent from Phi and from every C_ab except (j, j+1); m-pattern
    phi_xmax = maxord(R['Phi'], X); assert phi_xmax <= 2, ('X3 in Phi', j, phi_xmax)
    for ab, t in tabs.items():
        mm = max(m for (m, i, r) in t)
        if ab != (j, j + 1): assert mm <= 2, ('X3 outside (j,j+1)', j, ab)
        if ab[1] == j + 1 and ab[0] < j: assert mm <= (1 if j == 2 else 2)
    # sizes per A_i
    sizes = {}
    for i in range(3):
        Ti = split_i(R['T'], i); Ci = split_i(form(R['C']), i); Pi = split_i(R['Phi'], i)
        assert sp.expand(Ti - Ci - D(Pi)) == 0, ('per-A_i identity', j, i)
        sizes[str(i)] = dict(T=nterms(Ti), sumCzz=nterms(Ci), Phi=nterms(Pi), DPhi=nterms(D(Pi)), rhs_unexpanded=nterms(Ci) + nterms(D(Pi)))
        lhs = sp.sstr(Ti); rhs = '(%s) + (%s)' % (sp.sstr(Ci), sp.sstr(D(Pi)) if Pi != 0 else '0')
        syms = sorted({str(s) for s in (Ti.free_symbols | Ci.free_symbols | D(Pi).free_symbols)}, key=lambda s: (s[0], len(s), s))
        lean += ['theorem divAlg_%d_%d (%s : ℝ) :' % (j, i, ' '.join(syms)), '    %s' % lhs.replace('**', '^'), '      = %s := by' % rhs.replace('**', '^'), '  ring', '']
    phi_info = dict(n_terms=nterms(R['Phi']), X_max_order=phi_xmax, a_max_order=max(maxord(R['Phi'], Aa[i]) for i in range(3)), z_max_index=maxord(R['Phi'], Z),
                    parts_terms=[nterms(p) for p in R['Phi_parts']], has_e_factor=all(e in t.free_symbols for t in sp.Add.make_args(R['Phi'])))
    res[str(j)] = dict(residual='0', pairs=sorted(str(k) for k in tabs), n_monomials=sum(len(t) for t in tabs.values()),
                       signed_tables={str(ab): {str(k): str(v) for k, v in sorted(t.items())} for ab, t in sorted(tabs.items())},
                       Phi=sp.sstr(R['Phi']), Phi_info=phi_info, sizes_per_A_i=sizes, tables_exact_match=True,
                       lemmaP_signs=dict(h_220=str(h), g_320=str(g), diss_020=str(dn)), X3_only_on=str((j, j + 1)), T_terms=nterms(R['T']))
    print('level %d: residual 0; %d pairs, %d monomials (|co| = tables_exact.pkl); Phi %d terms (X<=%d, z<=%d); per A_i sizes %s' % (
        j, len(tabs), res[str(j)]['n_monomials'], phi_info['n_terms'], phi_xmax, phi_info['z_max_index'], sizes), flush=True)
args = dict(argv=['tools/gen_divform.py'] + sys.argv[1:], python=sys.version.split()[0], sympy=sp.__version__, platform=platform.platform(),
            env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE')},
            inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in (TAB, SIGNS, os.path.abspath(__file__))})
p = HERE + '/out/divform_L%s.json' % TAG
json.dump(dict(levels=res, args=args), open(p + '.tmp', 'w'), indent=1, sort_keys=True); os.replace(p + '.tmp', p)
q = HERE + '/out/divAlg_L%s.lean.txt' % TAG; open(q + '.tmp', 'w').write('\n'.join(lean)); os.replace(q + '.tmp', q)
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, file=sys.stderr)
print('wrote', p, q)
