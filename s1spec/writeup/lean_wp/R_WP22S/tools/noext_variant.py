#!/usr/bin/env python3
"""R_WP22S: (F) feasibility of a Lean table WITHOUT the extension step: alpha fixed point at level au = max(a0, c) (not the
cell level aup), Taylor order NEXP, tail started at the verifier's tau_t with N = anchor lo literal.  Exact Fractions.
(G) reserve of the unconditional integrals (v36cfg 5-digit rounding, kappa_J pad) against the Lean-barrier deviation.
(D) qbl_sup recomputed with the verifier's code.     usage: nice -n 19 python3 -I -B noext_variant.py"""
import json, sys, os, math
from fractions import Fraction as F
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 80
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
ROOT = '/home/claude/s1spec/step3nl_v4c'
RT = {'A15': ROOT + '/runs/P/rate_table_fin13v4c_a0.00015.json', 'A125': ROOT + '/runs/P/rate_table_fin13v4c_a0.000125.json'}
def ex(x): return F(float(x))
def rnd(x, dig, up):
    x = F(x); d = Decimal(x.numerator) / Decimal(x.denominator); q = Decimal(1).scaleb(d.adjusted() - dig + 1)
    f = F(d.quantize(q, rounding=ROUND_CEILING if up else ROUND_FLOOR)); assert (f >= x) if up else (f <= x); return f
def sqrt_up(x, dig=20):
    s = rnd(F(Decimal(x.numerator / Decimal(x.denominator)).sqrt()), dig, True)
    while s * s < x: s = rnd(s * (1 + F(1, 10 ** (dig - 1))), dig, True)
    return s
def sqrt_dn(x, dig=20):
    s = rnd(F(Decimal(x.numerator / Decimal(x.denominator)).sqrt()), dig, False)
    while s * s > x: s = rnd(s * (1 - F(1, 10 ** (dig - 1))), dig, False)
    return s
cj = json.load(open(ROOT + '/v4cert/out/constants_v4.json'))['constants']; r2 = json.load(open(ROOT + '/v4bcert/out/r2_strip_ibp.json'))
cv = lambda k: rnd(ex(cj[k]['value']), 17, True)
lam = F('0.2561532')
ac = dict(beta0=cv('BETA0') + cv('BETA0_dlead'), beta1=cv('BETA1'), betaF=cv('BETAF'), fn0=cv('FN0'), fn1=cv('FN1'), fn2=cv('C3'),
          qbl=cv('QB') * F('1.0263709877316579e5'), strip=rnd(ex(r2['STRIP_BETA_R2']), 17, True))
def beta(a, sq, L): return (ac['beta0'] + ac['beta1'] * a) * sq + ac['betaF'] * (ac['fn0'] * a + ac['fn1'] * a ** 2 + ac['fn2'] * a ** 3) + ac['qbl'] * L + ac['strip']
TWO_C = F('5.304e-26'); MU, EPSI = F('0.08'), F('3e-5')
F0 = (1 - F(1, 10 ** 12)) * MU * (F('1.64e-20') + EPSI * F('8.0e-20'))
def run(tag, NEXP):
    eT = lambda x: sum(F(x) ** i / math.factorial(i) for i in range(NEXP))
    eE = lambda x: abs(F(x)) ** NEXP * F(NEXP + 1, math.factorial(NEXP) * NEXP)
    eUp = lambda x: eT(x) + eE(x); eLo = lambda x: eT(x) - eE(x)
    d = json.load(open(RT[tag])); tl = d['tail']; rows = d['oracle_rows']
    L, a = F('5e-8') ** 2, F(str(d['alpha1'])); ok = True; worst = {}
    def chk(n, c, r=None):
        nonlocal ok
        ok &= bool(c)
        if not c: print('    FAIL', tag, n)
        if r is not None: worst[n.split(':')[-1]] = min(worst.get(n.split(':')[-1], 1e99), float(r))
    for k, st in enumerate(d['steps']):
        aup = rnd(ex(st['alpha_up']), 17, False); lo = rnd(ex(st['Ly_lo']), 17, True); hi = rnd(ex(st['Ly_hi']), 17, False); U = rnd(ex(st['rate_U']), 17, True)
        D = rnd(ex(st['D']), 17, False)
        rr = float(st['rate_U'] + 1e-9 * max(1.0, abs(st['rate_U'])))        # the verifier's double rr (closure.py:132)
        rp = ex(rr)
        sqhi = sqrt_up(hi)
        au = a                                                                 # level of the alpha fixed point: the barrier value itself
        bb = rnd(beta(au, sqhi, hi) * (1 + F(1, 10 ** 12)), 24, True); c = rnd(bb / lam, 24, True)
        x = 2 * rp * D; y = -lam * D
        Lend = rnd(L * eUp(x), 24, True); aend = rnd(c + max((a - c) * eUp(y), (a - c) * eLo(y)), 24, True)
        chk(f'{k}:lo', lo <= L * min(1, eLo(x)), L * min(1, eLo(x)) / lo); chk(f'{k}:C2', max(L, L * eUp(x)) + TWO_C < hi, hi / (max(L, L * eUp(x)) + TWO_C))
        chk(f'{k}:U<rp', U < rp); chk(f'{k}:C3', max(U, 0) * TWO_C < (rp - U) * lo, (rp - U) * lo / (max(U, F(0)) * TWO_C) if U > 0 else None)
        chk(f'{k}:fixpt max(a0,c)<=au<=aup', max(a, c) <= au <= aup, aup / au); chk(f'{k}:beta<bb', beta(au, sqhi, hi) < bb); chk(f'{k}:bb<=lam c', bb <= lam * c)
        # ordering against the verifier's own barrier values
        chk(f'{k}:a_end<=verifier alpha_next', aend <= ex(st['alpha_next']), ex(st['alpha_next']) / aend)
        chk(f'{k}:sqrtL_end<=verifier', Lend <= ex(st['sqrtL_next']) ** 2, ex(st['sqrtL_next']) ** 2 / Lend)
        L, a = Lend, aend
    ia = [r for r in rows if (not r['floors']) and r['U'] == tl['rate_s_U'] and r['alpha_hi'] == tl['a_star']][0]
    astar = rnd(ex(ia['alpha_hi']), 17, False); alo = rnd(ex(ia['Ly_lo']), 17, True); ahi = rnd(ex(ia['Ly_hi']), 17, False); Us = rnd(ex(ia['U']), 17, True)
    N = max(L, alo); rho = rnd(-Us * (1 - F(1, 10 ** 9)), 20, False); LF = rnd(2 * F0 / rho, 20, True); sqN = sqrt_up(N); sqLF = sqrt_dn(LF)
    kappa = rnd(astar / sqN, 24, False); e = TWO_C / LF
    chk('tail:L_end<=N', L <= N, N / L); chk('tail:lo<=N', alo <= N); chk('tail:C4', N * (LF + TWO_C) < ahi * LF, ahi * LF / (N * (LF + TWO_C)))
    chk('tail:kappa', kappa ** 2 * N <= astar ** 2); chk('tail:aN', a * a <= kappa ** 2 * N, (kappa ** 2 * N) / (a * a))
    lhs = (lam - rho / 2) * kappa
    rhs = (ac['beta0'] + ac['beta1'] * kappa * sqN) * (1 + e) + ac['betaF'] * (ac['fn0'] * kappa + ac['fn1'] * kappa ** 2 * sqN + ac['fn2'] * kappa ** 3 * N) + ac['qbl'] * (1 + e) * sqN + ac['strip'] / sqLF
    chk('tail:C5', rhs < lhs, lhs / rhs); chk('tail:floor', 2 * F0 <= rho * LF and 0 < LF <= N)
    print(f'  {tag} NEXP={NEXP}: all ok = {ok};  a_end/a* - 1 = {float(a/astar - 1):+.3e} (aN^2 room x(1+{float(kappa**2*N/(a*a)-1):.3e}));  N/L* - 1 = {float(N/ex(tl["L_star"]) - 1):+.3e};  kappa/kappa_v - 1 = {float(kappa/ex(tl["kappa"]) - 1):+.3e}')
    print('     min ratios:', {k_: ('%.6g' % v) for k_, v in sorted(worst.items())})
    return ok
print('(F) no-extension variant (alpha fixed point at the barrier value, verifier rr, N = anchor lo):')
for NEXP in (8, 10, 12):
    for tag in RT: run(tag, NEXP)

# ---------------- (D) qbl_sup with the verifier's code, (G) integral reserves
sys.path.insert(0, ROOT + '/verifier')
os.environ.update(PYTHONHASHSEED='0', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6', DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20')
import constants as K, unc
q = unc.qbl_sup(); print('(D) unc.qbl_sup() =', repr(q), ' Lean literal 1.0263709877316579e5 >= it:', F('1.0263709877316579e5') >= ex(q))
print('    K.BETA0', repr(K.BETA0), 'K.LAMT', K.LAMT, 'K.STRIP_BETA', repr(K.STRIP_BETA), 'K.QB', repr(K.QB), ' v4_level(1.6e-4) =', K.v4_level(1.6e-4), ' FIX', K.FIX, 'STRIP_ON', getattr(K, 'STRIP_ON', None))
print('(G) unconditional integrals, alpha1 = 1.5e-4 [est for the Lean-barrier increase; cert for the reserves]:')
d = json.load(open(RT['A15'])); u = d['unc']; tl = d['tail']; Xc = u['X_const']
def r5(x):
    dd = Decimal(repr(x)); qd = Decimal(1).scaleb(dd.adjusted() - 4); return float(dd.quantize(qd, rounding=ROUND_CEILING))
for k in ('V0sq', 'V1sq', 'V2sq', 'V4sq'):
    c = u[k]['const']; print(f'    {k}: const {c:.10e} -> 5-digit {r5(c):.4e}: rounding reserve {r5(c)/c - 1:.3e}')
phi_a, _ = unc.Phi(tl['a_star'], u['delta_tail'], u['theta']); phi_5, _ = unc.Phi(5e-5, u['delta'], u['theta'])
print(f'    Phi(a*) = {phi_a:.4e} (tail_Phi_over_rho*rho = {u["parts_Xc"]["tail_Phi_over_rho"]*tl["rho"]:.4e}), Phi(5e-5; delta={u["delta"]}) = {phi_5:.4e}')
N_over = 2.270986e-05
inc_cell = phi_5 * 0.05 + N_over * tl['L_star'] / 2          # extension slab bounded with the cell level 5e-5 (r1^+ part not included: lower estimate)
inc_sharp = N_over * tl['L_star'] / 2                         # slab bounded with the barrier value (~ a*): only the N/2 term changes
print(f'    X_const = {Xc:.6e};  Lean-barrier increase: slab at cell level >= {inc_cell:.3e} (rel {inc_cell/Xc:.3e});  slab at barrier level ~ {inc_sharp:.3e} (rel {inc_sharp/Xc:.3e})')
print(f'    kappa_J pad 1e-9 (absolute, relative to X_const);  F0 * 0.05 / X_const = {tl["floor_terms"]["F0"]*0.05/Xc:.3e}  (extra F0*sum D_k term of H-J-W kappa_J)')
