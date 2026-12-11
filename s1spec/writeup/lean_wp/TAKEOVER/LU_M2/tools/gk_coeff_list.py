"""LU_M2: the explicit coefficient list of Lemma U (M2), in sympy-checkable form, for the G-K gate.

Lean objects (lean/CWFlow/Hairclip/LemmaU/VEqZ.lean): at fixed tau, in s = ln y,
  V = f(tau, e^s) (SA.D1.Vsl), U = U1s (= C e^{ps}, so d_s U = pU exactly), v = V - U, z_k = d_s^k v,
  A2U = a(V),  A1U = -a(V) + b(V)(V_s + pU),  A0U = dqA(U,V)(p^2-p)U + dqB(U,V) p^2 U^2,
  a = LemmaO.coefA = (1+V^2)^-2, b = LemmaO.coefB = -3V(1+V^2)^-3, dqA/dqB = SA.D1.Coef.dqA/dqB (difference quotients).
  calG_decompU:  G(V) - G(U) = A2 z2 + A1 z1 + A0 z0,  G(W) = a(W)(W_ss - W_s) + b(W) W_s^2  (SA.slopeG).
Jet rules (exact): d_s V = V1 (= y f_y), d_s V1 = p^2 U + z2 (d_s^2 V = d_s^2 U + z2), d_s z_k = z_{k+1}, d_s U = p U.

Checks (all exact sympy unless stated):
  C1  calG identity with the Lean coefficients;
  C2  dqA, dqB are the difference quotients of a, b;
  C3  d_s^r A2 = sum_k a^(k)(V) B_{r,k}(V1, V2, ...) (Faa di Bruno; V_j = d_s^j V = p^j U + z_j for j >= 2), r <= 3
      (the chain's A(2, r), g_ghat.build_At);
  C4  d_s^r A1 = -d_s^r a(V) + sum_q C(r,q) d_s^q[b(V)] (V_{r-q+1} + p^{r-q+1} U) (the chain's A(1, r)), r <= 3;
  C5  d_s^r A0 = sum_q C(r,q) ( d_s^q[dqA] (p^2-p) p^{r-q} U + d_s^q[dqB] (2p)^{r-q} p^2 U^2 ), r <= 3 (Leibniz part
      of the chain's A(0, r));
  C6  (numeric, mpmath 30 digits, 200 random points per (i,r)) d_s^q dqA(U,V) = int_0^1 d_s^q[a'(W_t)] dt and the same
      for dqB, with the jets of W_t = U + t(V - U): d_s W_t = (1-t)pU + t V1, d_s^k W_t = p^k U + t z_k (k >= 2), and
      |d_s^k W_t| <= the chain's jet majorant (V_1 -> M1 needs p U_max <= M1; V_k -> p^k U + |z_k|).
Output: out/gk_coeff_list.json (exact expressions of d_s^r A_i, r <= 3, i = 0,1,2, as srepr-free strings).
"""
import json, math, os, random, sys, resource
import sympy as sp

resource.setrlimit(resource.RLIMIT_AS, (2 ** 34, 2 ** 34))  # virtual cap 16 GB (RSS watched separately)
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out')
p = sp.Rational(5123, 5000)
U, V, V1, t = sp.symbols('U V V1 t', real=True)
Z = sp.symbols('z0:8', real=True)
RMAX = 3

def a(x): return (1 + x ** 2) ** -2
def b(x): return -3 * x * (1 + x ** 2) ** -3
def dqA(u, w): return -(u + w) * (2 + u ** 2 + w ** 2) * ((1 + u ** 2) ** -2 * (1 + w ** 2) ** -2)
def qB(u, w): return (1 - 3*u*w - 3*u*w**3 - 3*u**2*w**2 - 3*u**3*w - u*w**5 - u**2*w**4 - u**3*w**3 - u**4*w**2 - u**5*w)
def dqB(u, w): return -3 * qB(u, w) * ((1 + u ** 2) ** -3 * (1 + w ** 2) ** -3)

DER = {V: V1, V1: p ** 2 * U + Z[2], U: p * U}
for k in range(2, 7): DER[Z[k]] = Z[k + 1]
def D(e):
    return sp.together(sum(sp.diff(e, x) * dx for x, dx in DER.items()))

A2 = a(V)
A1 = -a(V) + b(V) * (V1 + p * U)
A0 = dqA(U, V) * (p ** 2 - p) * U + dqB(U, V) * p ** 2 * U ** 2
res = {}
def ok(name, cond):
    res[name] = bool(cond); print(name, res[name], flush=True)

# C1
V2s = sp.Symbol('V2')
def G(w, w1, w2): return a(w) * (w2 - w1) + b(w) * w1 ** 2
lhs = G(V, V1, V2s) - G(U, p * U, p ** 2 * U)
rhs = A2 * (V2s - p ** 2 * U) + A1 * (V1 - p * U) + A0 * (V - U)
ok('C1_calG', sp.simplify(sp.together(lhs - rhs)) == 0)
# C2
ok('C2_dqA', sp.simplify(sp.together(a(V) - a(U) - (V - U) * dqA(U, V))) == 0)
ok('C2_dqB', sp.simplify(sp.together(b(V) - b(U) - (V - U) * dqB(U, V))) == 0)

# jets
J = {0: [A0], 1: [A1], 2: [A2]}
for i in J:
    for r in range(1, RMAX + 1): J[i].append(D(J[i][-1]))
# V_j jets
Vj = {1: V1}
for j in range(2, RMAX + 2): Vj[j] = p ** j * U + Z[j]
x = sp.Symbol('x')
def ader(F, k): return sp.diff(F(x), x, k)
# C3 Faa di Bruno for a(V)
from sympy.functions.combinatorial.numbers import bell as _bell
def faa(F, r):
    if r == 0: return F(V)
    tot = 0
    for k in range(1, r + 1):
        Bk = sp.bell(r, k, [Vj[j] for j in range(1, r - k + 2)])
        tot += ader(F, k).subs(x, V) * Bk
    return tot
okC3 = all(sp.simplify(sp.together(J[2][r] - faa(a, r))) == 0 for r in range(RMAX + 1))
ok('C3_A2_faa', okC3)
# C4
def Dn(e, n):
    for _ in range(n): e = D(e)
    return e
okC4 = True
for r in range(RMAX + 1):
    chain = -faa(a, r) + sum(sp.binomial(r, q) * faa(b, q) * (Vj[r - q + 1] + p ** (r - q + 1) * U) for q in range(r + 1))
    okC4 &= sp.simplify(sp.together(J[1][r] - chain)) == 0
ok('C4_A1_leibniz', okC4)
# C5
okC5 = True
for r in range(RMAX + 1):
    chain = sum(sp.binomial(r, q) * (Dn(dqA(U, V), q) * (p ** 2 - p) * p ** (r - q) * U
                                      + Dn(dqB(U, V), q) * (2 * p) ** (r - q) * p ** 2 * U ** 2) for q in range(r + 1))
    okC5 &= sp.simplify(sp.together(J[0][r] - chain)) == 0
ok('C5_A0_leibniz', okC5)

# C6 numeric: d^q dq = int_0^1 Faa(a'(W_t)) dt, with W_t jets
import mpmath as mp
mp.mp.dps = 30
def Wj(k):
    if k == 1: return (1 - t) * p * U + t * V1
    return p ** k * U + t * Z[k]
def faaW(Fp, q):  # d^q [Fp(W_t)] with W_t jets
    W = U + t * (V - U)
    if q == 0: return Fp.subs(x, W)
    tot = 0
    for k in range(1, q + 1):
        Bk = sp.bell(q, k, [Wj(j) for j in range(1, q - k + 2)])
        tot += sp.diff(Fp, x, k).subs(x, W) * Bk
    return tot
random.seed(20261210)
okC6 = True; maxerr = 0
syms = [U, V, V1] + [Z[k] for k in range(2, RMAX + 2)]
for Fname, F, dq in (('a', a, dqA), ('b', b, dqB)):
    Fp = sp.diff(F(x), x)
    for q in range(RMAX + 1):
        lhs = sp.lambdify(syms, Dn(dq(U, V), q), 'mpmath')
        rhs = sp.lambdify([t] + syms, faaW(Fp, q), 'mpmath')
        for _ in range(200):
            pt = [mp.mpf(random.uniform(-0.09, 0.09)), mp.mpf(random.uniform(-0.15, 0.15)), mp.mpf(random.uniform(-0.52, 0.52))] + \
                 [mp.mpf(random.uniform(-1, 1)) for _ in range(2, RMAX + 2)]
            L = lhs(*pt); R = mp.quad(lambda tt: rhs(tt, *pt), [0, 1])
            err = abs(L - R) / (1 + abs(L)); maxerr = max(maxerr, float(err))
            okC6 &= err < mp.mpf(10) ** -20
ok('C6_dq_integral_rep_numeric', okC6)
print('C6 max rel err', maxerr)
# jet-majorant facts for C6 domination
Umax, M1 = sp.Rational(9, 100), sp.Rational(52, 100)
ok('C6_pUmax_le_M1', p * Umax <= M1)

out = dict(
    source='lean/CWFlow/Hairclip/LemmaU/VEqZ.lean (A2U, A1U, A0U, calG_decompU); VEq.lean (U1s, vRHS, Rhat)',
    variables=dict(U='U1 (frozen profile, d_s U = pU, |U| <= 0.09 support, <= 1/80 inner ramp)', V='f', V1='y f_y = d_s V',
                   z='z_k = d_s^k v, v = f - U1; d_s^k V = p^k U + z_k (k >= 2)', p='5123/5000'),
    jet_rules={str(k): str(v) for k, v in DER.items()},
    boxes=dict(base=dict(M0='0.15', M1='0.52', U='9/100', z0='0.16', z1='0.534', lean='UBox.uBox'),
               inner_ramp=dict(M0='0.11', M1='0.52', U='1/80', z0_sup_used_in_fold='0.11 (true |z0| <= 0.0154)', z1='0.534',
                               lean='UBox.uBox_core (y in [28,60])'),
               outer_ramp=dict(M0='0.15 (box: 0.10032)', M1='0.52 (box 0.42016)', U='9/100', z1='0.508289 (Z1R) <= 0.52',
                               lean='UBox.uBox_zone3, uBox_zone3_Z1R')),
    checks=res, C6_max_rel_err=maxerr,
    jets={'A%d' % i: {str(r): str(sp.factor(J[i][r])) if r <= 1 else str(J[i][r]) for r in range(RMAX + 1)} for i in J},
    chain_majorant_form=dict(
        A2='sum_k F^a_k B_{r,k}(V_1..), F^a_k = sup_{|f|<=M0}|a^(k)|, V_1 -> M1, V_j -> p^j U + |z_j|',
        A1='A(2,r) + sum_q C(r,q) [d^q b](V_{r-q+1} + p^{r-q+1} U)',
        A0='sum_q C(r,q)([d^q a\'](p^2-p)p^{r-q}U + [d^q b\'](2p)^{r-q}p^2U^2); [d^q a\'] = Faa di Bruno of a\' (shift 1), '
           'valid for dqA = int_0^1 a\'(W_t) dt (Lean: SA.D1.Coef.dqA_eq_integral) with |W_t| <= max(|U|,|V|) <= M0, '
           '|d W_t| <= max(p|U|, |V1|) <= M1, |d^k W_t| <= p^k|U| + |z_k|'),
)
os.makedirs(OUT, exist_ok=True)
json.dump(out, open(os.path.join(OUT, 'gk_coeff_list.json'), 'w'), indent=1)
print('ALL', all(res.values()))
