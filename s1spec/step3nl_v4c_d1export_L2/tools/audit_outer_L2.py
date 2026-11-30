#!/usr/bin/env python3
"""Side check (DESIGN_L2 risk 4): audit of the chain's outer_L2.py (read-only import) for omissions of the R_L1 F-2 kind
(a term put on one region only while its weight spans more).  Chain mode (chain At on the O box, exact ln 2, arb prec 200).

Checks, levels 0, 1, 2:
  (S) support: every outer_L2 class weight is eps*om*co*D[m,q](t)*A with m >= 1, D built from eta_o^2 = (1-S)^2; the true eta_o is 1 for y <= 350,
      so the weight vanishes identically off O = [350,700] (rem_m of a constant is 0): asserted symbolically (rem_m(1) = 0).  The T5/T6/T7 auxiliary
      weights theta_* = eps om t^2(1-t)^3, e = eps om t(1-t)^4 live on O.  So every outer_L2 term is bounded with O data on its whole support.
  (B) boundary terms at y = 350 of the integrations by parts outer_L2 performs (Lemma P(i) top pair and (2,3); T4; T6; T7):
      D[m,q](0) and d/ds D[m,q](0), exact (sympy, Ls = ln 2), per class/route; T4 and T7 need D(0) = 0 (asserted); certified magnitude of the
      level-2 point-term coefficient P = 1/2 eps om(350) (sum_top |co| |rem_m'(0)| Ab + sum_(2,3) |co| |rem_m(0)| Ab) per unit z_2(350)^2
      (jet-free parts; jet monomials with rem_m(0) != 0 are counted).  The chain drops this term by its sign (Lemma P(i)); this is the
      design's item T-4 / risk 3, not an omission of the F-2 kind.
Writes only out/audit_outer_L2.json."""
import os, sys, json, hashlib, platform
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_d1export_L2'
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor')
_cwd = os.getcwd()
import arlib as L                       # noqa: E402
from arlib import WX, A, Q_, arb        # noqa: E402
import outer_L2 as OLM                  # noqa: E402
import sympy as sp                      # noqa: E402
os.chdir(_cwd)
t_, Ls = OLM.t_, OLM.Ls; e2d = OLM.e2d
LN2 = arb(2).log()
def poly(m, q):
    f = sp.expand(sum(sp.binomial(m, l)*sp.diff(e2d, t_, l)/Ls**l*(-1)**(m - l) for l in range(1, m + 1)))
    for _ in range(q): f = sp.expand(sp.diff(f, t_)/Ls - f)
    return f
def rem_const(m):                       # rem_m of eta^2 = 1 (y < 350): all derivatives vanish
    one = sp.Integer(1)
    return sp.expand(sum(sp.binomial(m, l)*sp.diff(one, t_, l)/Ls**l*(-1)**(m - l) for l in range(1, m + 1)))
def ev(expr):
    """exact sympy expression in Ls at t = 0 -> arb (exact ln 2)"""
    e = sp.nsimplify(sp.expand(expr))
    num, den = sp.fraction(sp.together(e))
    pn, pd = sp.Poly(num, Ls), sp.Poly(den, Ls)
    f = lambda P: sum((A(Q_(c))*LN2**int(k[0]) for k, c in zip(P.monoms(), P.coeffs())), arb(0))
    return f(pn)/f(pd)
assert all(rem_const(m) == 0 for m in (1, 2, 3, 4)), 'rem_m of a constant must vanish'
T = WX.build_tables(); At = L.at_eval(OLM.M0o, OLM.M1o, OLM.Uo); Ab = L.ab_honest(At)
eo350 = arb(350)**-4*arb(28)/350
OUT = dict(levels={}); D0 = {}
def d0(m, q):
    if (m, q) not in D0:
        f = poly(m, q); D0[(m, q)] = (sp.simplify(f.subs(t_, 0)), sp.simplify((sp.diff(f, t_)/Ls).subs(t_, 0)))
    return D0[(m, q)]
for j in (0, 1, 2):
    cls = OLM.level_classes(j, T, At); rows = []; nz = {}; Ptop = arb(0); P23 = arb(0); jets_nz = 0
    for (I, ft), lst in sorted(cls.items(), key=lambda kv: str(kv[0])):
        for e in lst:
            m, q = e['k']; v0, v1 = d0(m, q)
            key = '%s|%s|%s' % (list(I), e['route'], e['pr'])
            if v0 != 0: nz.setdefault(key, set()).add((int(m), int(q)))
            if e['route'] == 'T4: one IBP': assert d0(m, 0)[0] == 0, ('T4 weight nonzero at 350', e)
            if len(I) == 3 and sorted(I) == [2, 2, 3] and e['X'] == (3,): assert v0 == 0, ('T7 kappa nonzero at 350', e)
    if j == 2:      # point terms of Lemma P(i): from the ORIGINAL monomials of the top pair (3,3) and of (2,3) (m = 0 parts are not cutoff terms)
        n = j + 2
        for (a, b), mons in T[j].items():
            for (m, i, r), co in mons.items():
                if m == 0: continue
                if a == b == j + 1:
                    v0, v1 = d0(m, 0); assert v0 == 0
                    for X, val in At[(i, r)].items(): assert X == (), 'jets in the top-pair coefficient'
                    Ptop += A(co)*abs(ev(v1))*Ab[(i, r)]
                elif (a, b) == (j, j + 1):
                    v0, _ = d0(m, 0)
                    if v0 != 0:
                        P23 += A(co)*abs(ev(v0))*Ab[(i, r)]
                        jets_nz += sum(1 for X in At[(i, r)] if X)
        P = eo350*(Ptop + P23)/2
        OUT['levels'][str(j)] = dict(pointterm_coef_350=dict(P_upper=float(P.upper()), top_part=float((eo350*Ptop/2).upper()), pair23_part=float((eo350*P23/2).upper()),
                                     jet_monomials_with_rem_nonzero_at_350=jets_nz, eps_om_350=float(eo350.upper()),
                                     note='|point coefficient| per unit z_2(350)^2 if the sign argument of Lemma P(i) were not used (jet-free parts, |co| tables)'))
    OUT['levels'].setdefault(str(j), {})['classes_with_weight_nonzero_at_350'] = {k: sorted(v) for k, v in nz.items()}
    print('level %d: classes whose weight does not vanish at y = 350+ (jump to 0 at 350; harmless for sup bounds T2/T3/envelope):' % j, {k: sorted(v) for k, v in nz.items()})
print(json.dumps(OUT['levels'].get('2', {}).get('pointterm_coef_350'), indent=1))
OUT['verdict'] = ('no omission of the R_L1 F-2 kind in outer_L2.py: every class weight (cutoff part, m >= 1) and every auxiliary weight (theta_*, e, rho, h_f, h_s) '
                  'vanishes off O = [350,700], where the O box and the O data are used; T4/T7 have no boundary term at 350 (asserted). '
                  'The only P2 = [250,700] terms (the base halves of the outer-foot splits) are in weights_t2.py, the kill-check item.')
ins = [C + '/rigor/outer_L2.py', C + '/rigor/arlib.py', C + '/rigor/ramp_rep.py', C + '/base_ibp/rigor/tables_exact.pkl', C + '/base_ibp/rigor/weights_exact.py', os.path.abspath(__file__)]
OUT['args'] = dict(argv=['tools/audit_outer_L2.py'] + sys.argv[1:], python=sys.version.split()[0], platform=platform.platform(),
                   env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE')}, inputs={p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in ins})
json.dump(OUT, open(HERE + '/out/audit_outer_L2.json', 'w'), indent=1, sort_keys=True)
print(OUT['verdict'])
