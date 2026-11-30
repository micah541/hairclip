"""WP20Q E0_nl route check (sympy, exact).
(1) Lean `GraphOp.Fcore` (the 7 coefficients c000..c300 read from GraphOpDefs.lean) at Ji = 1/J, al = 1 - kU0 equals the
    structured form F_curv = -(1/al) D(D(kap)/J), kap = (al U2 + k J^2 + U1(m U0 + k U1))/J^3 (tc_weighted.py (1)).
(2) Boundary facts at the tip used by the two integrations by parts: with U1 = U3 = 0 and m = 0 (tip, even u, even k):
    D(kap) = 0; with phi1 = 0, X1 = 0 additionally: D(R X/al) = 0.
Exact: sqrt(al^2+U1^2) replaced by a symbol S with S^2 reduced (as tc_weighted.exact_zero_residual)."""
import re, sys, json, hashlib, time
import sympy as sp
t0 = time.time()
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/GraphOpDefs.lean'
src = open(LEAN).read()
k, m, p, q = sp.symbols('k m p q'); U0, U1, U2, U3, U4 = sp.symbols('U0 U1 U2 U3 U4')
Ji, alS = sp.symbols('Ji al'); f1, f2, f3 = sp.symbols('phi1 phi2 phi3'); R = sp.symbols('R')
X, X1, X2, X3 = sp.symbols('X X1 X2 X3')
rules = {p: -k * q, q: 1 + k * p, k: m, m: p / 4, U0: U1, U1: U2, U2: U3, U3: U4,
         R: -f1 * R, f1: f2, f2: f3, X: X1, X1: X2, X2: X3}
def D(e): return sum(sp.diff(e, v) * r for v, r in rules.items())
coef = {}
for key in ['000', '100', '010', '001', '110', '200', '300']:
    mt = re.search(r'def c' + key + r' \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)
    txt = mt.group(1).replace('^', '**').replace('\n', ' ')
    coef[key] = sp.sympify(txt, locals={'Ji': Ji, 'al': alS, 'k': k, 'm': m, 'p': p, 'q': q, 'u0': U0, 'u1': U1})
Fcore = (coef['000'] + coef['100'] * U2 + coef['010'] * U3 + coef['001'] * U4 + coef['110'] * U2 * U3
         + coef['200'] * U2 ** 2 + coef['300'] * U2 ** 3)
al = 1 - k * U0
Jv = sp.sqrt(al ** 2 + U1 ** 2)
kap = (al * U2 + k * Jv ** 2 + U1 * (m * U0 + k * U1)) / Jv ** 3
Fst = -(1 / al) * D(D(kap) / Jv)
def exact_zero_residual(expr):
    Ss = sp.symbols('S', positive=True)
    base = sp.expand((1 - k * U0) ** 2 + U1 ** 2)
    rep = {}
    for a in expr.atoms(sp.Pow):
        if a.exp.is_Rational and a.exp.q == 2 and sp.expand(a.base - base) == 0: rep[a] = Ss ** int(2 * a.exp)
    e2 = expr.xreplace(rep)
    assert not any(isinstance(a, sp.Pow) and a.exp.is_Rational and a.exp.q != 1 for a in e2.atoms(sp.Pow)), 'radical'
    nr, _d = sp.fraction(sp.together(e2))
    Pq = sp.Poly(sp.expand(nr), Ss); rr = 0
    for (ee,), cf in Pq.terms(): rr += cf * base ** (ee // 2) * Ss ** (ee % 2)
    return sp.expand(rr)
res = {}
r1 = exact_zero_residual(Fcore.subs({Ji: 1 / Jv, alS: al}) - Fst)
res['Fcore_eq_structured_residual'] = str(r1)
print(f'[{time.time()-t0:.0f}s] (1) residual {r1}', flush=True)
kx = D(kap)
r2 = sp.simplify(kx.subs({U1: 0, U3: 0, m: 0}))
Phx = D(R * X / al)
r3 = sp.simplify(Phx.subs({U1: 0, m: 0, f1: 0, X1: 0}))
res['kap_x_at_tip'] = str(r2); res['Phi_x_at_tip'] = str(r3)
print(f'[{time.time()-t0:.0f}s] (2) kap_x {r2}, Phi_x {r3}', flush=True)
res['ok'] = bool(r1 == 0 and r2 == 0 and r3 == 0)
res['lean_sha256'] = hashlib.sha256(open(LEAN, 'rb').read()).hexdigest()
res['argv'] = sys.argv
print(json.dumps(res, indent=1))
assert res['ok']
