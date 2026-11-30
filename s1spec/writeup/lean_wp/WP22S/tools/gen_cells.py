#!/usr/bin/env python3
"""WP-22-S: the Lean cell table of the verifier fin13v4c (both production points) and its rational chain checks.

Reads (read only): step3nl_v4c/runs/P/rate_table_fin13v4c_a{0.00015,0.000125}.json, v4cert/out/constants_v4.json,
v4bcert/out/r2_strip_ibp.json, verifier/constants.py (LAMT literal), verifier/unc.py (qbl_sup, recomputed).
Writes: ../out/cells_table.json (all values, exact decimal text, provenance) and, with --lean, the generated Lean file
CWFlow/Hairclip/Cells/Table.lean.

The Lean barrier differs from the verifier's barrier only by safe-side roundings (see WP22S_REPORT.md, DESIGN D-3):
  * cell data (alpha_up, Ly_lo, Ly_hi, U) are the certificate values, rounded to 17 significant digits on the safe
    side (alpha_up, Ly_hi down; Ly_lo, U up), so the Lean cell is a sub-box of the certified box;
  * exp is bounded by the degree-(NEXP-1) Taylor polynomial +- Mathlib's Real.exp_bound remainder (|x| <= 1);
  * barrier values at step ends are rounded up to DIG significant digits;
  * R-1 (review R_WP22S, text v-R1): NO extension step.  The alpha fixed point is taken at the barrier value au = a0
    (max(a0, c) <= au <= aup, bb >= beta(au, Ly_hi)(1 + 1e-12)), as closure.py:119-124; r' is the verifier's double
    rr = Rb + 1e-9 max(1, |Rb|) (closure.py:132); D is the verifier's double (exact); the tail starts at the verifier's
    tau_t with N = the anchor's lo literal; every step-end value is <= the verifier's alpha_next / sqrtL_next^2.
Exact Fraction arithmetic throughout.  usage: nice -n 19 python3 -I -B gen_cells.py [--lean]"""
import json, sys, os, hashlib, math
from fractions import Fraction as F
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR

getcontext().prec = 80
ROOT = '/home/claude/s1spec/step3nl_v4c'
RT = {'a15': ROOT + '/runs/P/rate_table_fin13v4c_a0.00015.json', 'a125': ROOT + '/runs/P/rate_table_fin13v4c_a0.000125.json'}
CJ = ROOT + '/v4cert/out/constants_v4.json'
R2 = ROOT + '/v4bcert/out/r2_strip_ibp.json'
OUT = '/home/claude/s1spec/writeup/lean_wp/WP22S/out/cells_table.json'
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Cells/Table.lean'
NEXP = 12         # Taylor terms 0..NEXP-1, remainder |x|^NEXP (NEXP+1)/(NEXP! NEXP)
DIG = 24          # significant digits of rounded barrier values
DIGC = 17         # significant digits of certificate literals
TWO_C = F('5.304e-26')    # 2C' upper bound (bootstrap_v44 \TwoCprimeV; flux2_cert.json) -- tag in Lean

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def ex(x): return F(float(x)) if not isinstance(x, F) else x          # exact value of a double

def rnd(x, dig, up):
    x = F(x)
    if x == 0: return F(0)
    d = Decimal(x.numerator) / Decimal(x.denominator)
    e = d.adjusted() - dig + 1
    q = Decimal(1).scaleb(e)
    r = d.quantize(q, rounding=ROUND_CEILING if up else ROUND_FLOOR)
    f = F(r)
    assert (f >= x) if up else (f <= x)
    return f

def dtext(f):
    """exact decimal text of a Fraction whose denominator is 2^a 5^b (raises otherwise)."""
    f = F(f); n, d = f.numerator, f.denominator
    k = 0
    while d % 2 == 0: d //= 2; k += 1
    j = 0
    while d % 5 == 0: d //= 5; j += 1
    assert d == 1, 'not a decimal'
    e = max(k, j)
    m = n * (10 ** e) // f.denominator
    assert F(m, 10 ** e) == f
    s = str(abs(m)).rjust(e + 1, '0')
    t = (s[:-e] + '.' + s[-e:]).rstrip('0').rstrip('.') if e else s
    if t.startswith('.'): t = '0' + t
    return ('-' if m < 0 else '') + t

def lean_num(f):
    """Lean literal text: scientific decimal m e k (exact)."""
    f = F(f)
    if f == 0: return '0'
    s = dtext(abs(f))
    if '.' in s: ip, fp = s.split('.')
    else: ip, fp = s, ''
    digits = (ip + fp).lstrip('0'); exp10 = len(ip) - 1 if ip != '0' else -(len(fp) - len(fp.lstrip('0')) + 1)
    digits = digits.rstrip('0') or '0'
    mant = digits[0] + ('.' + digits[1:] if len(digits) > 1 else '')
    out = mant + ('e%d' % exp10 if exp10 != 0 else '')
    assert F(Decimal(out)) == abs(f), (out, f)
    return ('-' if f < 0 else '') + out

def fact(n): return math.factorial(n)
def expT(x): return sum(F(x) ** i / fact(i) for i in range(NEXP))
def expE(x): return abs(F(x)) ** NEXP * F(NEXP + 1, fact(NEXP) * NEXP)
def expUp(x): assert abs(x) <= 1; return expT(x) + expE(x)
def expLo(x): assert abs(x) <= 1; return expT(x) - expE(x)

def sqrt_up(x, dig=DIG):
    """rational s >= sqrt(x), s^2 >= x checked."""
    s = rnd(F(Decimal(x.numerator / Decimal(x.denominator)).sqrt()), dig, True)
    while s * s < x: s = rnd(s * (1 + F(1, 10 ** (dig - 1))), dig, True)
    return s
def sqrt_dn(x, dig=DIG):
    s = rnd(F(Decimal(x.numerator / Decimal(x.denominator)).sqrt()), dig, False)
    while s * s > x: s = rnd(s * (1 - F(1, 10 ** (dig - 1))), dig, False)
    return s

# ---------------------------------------------------------------- constants of the alpha equation (certified values)
cj = json.load(open(CJ))['constants']; r2 = json.load(open(R2))
src = open(ROOT + '/verifier/constants.py').read()
assert 'LAMT = -0.2561532;' in src
def cval(k): return ex(cj[k]['value'])
ALPHA_EQ = dict(
    lamt=F('-0.2561532'),                       # constants.py:14 literal (LAMT; |lamt| used as lower bound of the decay)
    beta0lead=rnd(cval('BETA0'), DIGC, True), beta0dlead=rnd(cval('BETA0_dlead'), DIGC, True),
    beta1=rnd(cval('BETA1'), DIGC, True), betaF=rnd(cval('BETAF'), DIGC, True),
    fn0=rnd(cval('FN0'), DIGC, True), fn1=rnd(cval('FN1'), DIGC, True), fn2=rnd(cval('C3'), DIGC, True),
    qb=rnd(cval('QB'), DIGC, True), strip=rnd(ex(r2['STRIP_BETA_R2']), DIGC, True))
# review R_WP22 D-3: align with the EIS.eiC literals (a bound proved with eiC must transfer): take max(own, eiC)
import re as _re
_EIC = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/Const.lean'
_eic = {m.group(1): F(m.group(2)) for m in _re.finditer(r'^  (\w+) := ([0-9.eE+-]+)', open(_EIC).read(), _re.M)}
for _k, _n in (('beta0lead', 'BETA0'), ('beta0dlead', 'BETA0_dlead'), ('beta1', 'BETA1'), ('betaF', 'BETAF'),
               ('fn0', 'FN0'), ('fn1', 'FN1'), ('fn2', 'C3'), ('qb', 'QB')):
    ALPHA_EQ[_k] = max(ALPHA_EQ[_k], _eic[_n])
EIC_SHA = hashlib.sha256(open(_EIC, 'rb').read()).hexdigest()
sys.path.insert(0, ROOT + '/verifier')
os.environ.update(PYTHONHASHSEED='0', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
                  DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20')
import constants as K, unc
qbl_sup = ex(unc.qbl_sup())
ALPHA_EQ['qbl_sup'] = rnd(qbl_sup, DIGC, True); ALPHA_EQ['qbl_sup_raw'] = qbl_sup
ALPHA_EQ['qbl'] = ALPHA_EQ['qb'] * ALPHA_EQ['qbl_sup']           # exact product, as in Lean (qb * qblSup)
ALPHA_EQ['beta0'] = ALPHA_EQ['beta0lead'] + ALPHA_EQ['beta0dlead']   # exact sum, as in Lean
# cross-checks against the verifier's own values (the verifier uses doubles; ours are >= them)
for k, v in (('beta1', K.BETA1), ('betaF', K.BETAF), ('fn0', K.FN[0]), ('fn1', K.FN[1]), ('fn2', K.FN[2]),
             ('qb', K.QB), ('strip', K.STRIP_BETA)):
    assert ALPHA_EQ[k] >= ex(v) and ALPHA_EQ[k] <= ex(v) * (1 + F(1, 10 ** 15)), k
MU, EPS, EPSI, ETA = F('0.08'), F('1e-5'), F('3e-5'), F('0.01')
assert ex(K.MU) == ex(0.08) and ex(K.EPSI) == ex(3e-5) and ex(K.ETA_ANCHOR) == ex(0.01)
FLUX0, FLUX2 = F('1.64e-20'), F('8.0e-20')
F0 = (1 - F(1, 10 ** 12)) * MU * (FLUX0 + EPSI * FLUX2)     # design D-6 (as Lean AEq.F0)

def beta(c, a, sqL, L):
    """beta with sqrt(L) replaced by the rational upper bound sqL (beta is nondecreasing in sqrt L and in L)."""
    fn = c['fn0'] * a + c['fn1'] * a * a + c['fn2'] * a ** 3
    return (c['beta0'] + c['beta1'] * a) * sqL + c['betaF'] * fn + c['qbl'] * L + c['strip']

# ---------------------------------------------------------------- one production point
def table(tag):
    path = RT[tag]; d = json.load(open(path))
    rows = d['oracle_rows']; steps = d['steps']; tl = d['tail']
    def find_row(a, lo, hi, fl):
        m = [i for i, r in enumerate(rows) if r['alpha_hi'] == a and r['Ly_lo'] == lo and r['Ly_hi'] == hi and r['floors'] == fl]
        assert m, (a, lo, hi, fl); return m[0]
    cells = []
    for k, st in enumerate(steps):
        i = find_row(st['alpha_up'], st['Ly_lo'], st['Ly_hi'], True)
        assert rows[i]['U'] == st['rate_U'], 'slack path used'          # rate_U = U (no slack, closure.py:126-128)
        cells.append(dict(k=k, row=i, nleaf=rows[i]['nleaf'], qstar=rows[i]['qstar'],
                          raw=dict(alpha_up=st['alpha_up'], Ly_lo=st['Ly_lo'], Ly_hi=st['Ly_hi'], U=st['rate_U'], D=st['D']),
                          aup=rnd(ex(st['alpha_up']), DIGC, False), lo=rnd(ex(st['Ly_lo']), DIGC, True),
                          hi=rnd(ex(st['Ly_hi']), DIGC, False), U=rnd(ex(st['rate_U']), DIGC, True),
                          D=ex(st['D']), rp=ex(float(st['rate_U'] + 1e-9 * max(1.0, abs(st['rate_U'])))),
                          vnext=dict(alpha=ex(st['alpha_next']), sqrtL=ex(st['sqrtL_next']))))
    # tail anchor row: floors=False, alpha <= a*, Ly in [fdn(L*), fup(L*(1+eta))], U = rate_s_U
    ia = [i for i, r in enumerate(rows) if (not r['floors']) and r['U'] == tl['rate_s_U'] and r['alpha_hi'] == tl['a_star']]
    assert len(ia) == 1; ra = rows[ia[0]]
    anchor = dict(row=ia[0], nleaf=ra['nleaf'], qstar=ra['qstar'], raw=dict(alpha_hi=ra['alpha_hi'], Ly_lo=ra['Ly_lo'], Ly_hi=ra['Ly_hi'], U=ra['U']),
                  astar=rnd(ex(ra['alpha_hi']), DIGC, False), lo=rnd(ex(ra['Ly_lo']), DIGC, True),
                  hi=rnd(ex(ra['Ly_hi']), DIGC, False), Us=rnd(ex(ra['U']), DIGC, True))
    c = ALPHA_EQ; lamt = c['lamt']
    alpha1 = F(str(d['alpha1'])); Ly1 = F('5e-8') ** 2
    checks = []
    def chk(name, ok, lhs, rhs):
        checks.append(dict(name=name, ok=bool(ok), lhs=float(lhs), rhs=float(rhs), ratio=(float(rhs / lhs) if lhs else None)))
        assert ok, (tag, name, float(lhs), float(rhs))
    L, a = Ly1, alpha1
    chain = []
    for st in cells:
        U = st['U']; rp = st['rp']
        x = 2 * rp * st['D']; y = lamt * st['D']
        sqhi = sqrt_up(st['hi'])
        au = a
        bb = rnd(beta(c, au, sqhi, st['hi']) * (1 + F(1, 10 ** 12)), DIG, True)
        cc = rnd(bb / (-lamt), DIG, True)
        Lend = rnd(L * expUp(x), DIG, True)
        aend = rnd(cc + max((a - cc) * expUp(y), (a - cc) * expLo(y)), DIG, True)
        k = st['k']
        chk(f'{k}:L_lo', st['lo'] <= L * min(F(1), expLo(x)), st['lo'], L * min(F(1), expLo(x)))
        chk(f'{k}:L_hi(C2)', max(L, L * expUp(x)) + TWO_C < st['hi'], max(L, L * expUp(x)) + TWO_C, st['hi'])
        chk(f'{k}:pad(C3)', max(U, F(0)) * TWO_C < (rp - U) * st['lo'], max(U, F(0)) * TWO_C, (rp - U) * st['lo'])
        chk(f'{k}:rp>U', rp > U, U, rp)
        chk(f'{k}:a_fix', max(a, cc) <= au, max(a, cc), au)
        chk(f'{k}:a_cell', au <= st['aup'], au, st['aup'])
        chk(f'{k}:beta<bb', beta(c, au, sqhi, st['hi']) < bb, beta(c, au, sqhi, st['hi']), bb)
        chk(f'{k}:bb<=lam c', bb <= -lamt * cc, bb, -lamt * cc)
        chk(f'{k}:L0>0', L > 0, F(0), L)
        chk(f'{k}:a_end<=verifier', aend <= st['vnext']['alpha'], aend, st['vnext']['alpha'])
        chk(f'{k}:L_end<=verifier', Lend <= st['vnext']['sqrtL'] ** 2, Lend, st['vnext']['sqrtL'] ** 2)
        chk(f'{k}:sqhi', sqhi * sqhi >= st['hi'], st['hi'], sqhi * sqhi)
        chk(f'{k}:|x|<=1', abs(x) <= 1 and abs(y) <= 1, max(abs(x), abs(y)), F(1))
        chk(f'{k}:D>0', st['D'] > 0, F(0), st['D'])
        chain.append(dict(k=k, L0=L, a0=a, au=au, D=st['D'], rp=rp, bb=bb, c=cc, sqhi=sqhi, L1=Lend, a1=aend,
                          aup=st['aup'], lo=st['lo'], hi=st['hi'], U=U))
        L, a = Lend, aend
    # tail
    A = anchor; N = max(L, A['lo'])
    chk('tail:L_end<=N', L <= N, L, N)
    rho = rnd(-A['Us'] * (1 - F(1, 10 ** 9)), DIG, False)
    LF = rnd(2 * F0 / rho, DIG, True)
    sqN = sqrt_up(N); sqLF = sqrt_dn(LF)
    kappa = rnd(A['astar'] / sqN, DIG, False)
    e = TWO_C / LF
    chk('tail:rho>0', 0 < rho and rho <= -A['Us'], F(0), rho)
    chk('tail:floor', rho * LF >= 2 * F0, 2 * F0, rho * LF)
    chk('tail:LF<=N', LF <= N, LF, N)
    chk('tail:anchor_lo', A['lo'] <= N, A['lo'], N)
    chk('tail:anchor_hi(C4)', N * (LF + TWO_C) < A['hi'] * LF, N * (LF + TWO_C), A['hi'] * LF)
    chk('tail:kappa', kappa * kappa * N <= A['astar'] ** 2 and kappa > 0, kappa * kappa * N, A['astar'] ** 2)
    chk('tail:astar>=0', A['astar'] >= 0, F(0), A['astar'])
    chk('tail:a_start', a * a <= kappa * kappa * N, a * a, kappa * kappa * N)
    chk('tail:sqN', sqN * sqN >= N, N, sqN * sqN)
    chk('tail:sqLF', sqLF * sqLF <= LF and sqLF > 0, sqLF * sqLF, LF)
    lhs = (-lamt - rho / 2) * kappa
    rhs = ((c['beta0'] + c['beta1'] * kappa * sqN) * (1 + e) + c['betaF'] * (c['fn0'] * kappa + c['fn1'] * kappa ** 2 * sqN + c['fn2'] * kappa ** 3 * N)
           + c['qbl'] * (1 + e) * sqN + c['strip'] / sqLF)
    chk('tail:alpha_whole(C5)', rhs < lhs, rhs, lhs)
    chk('tail:lamt<rho/2..', rho < -2 * lamt, rho, -2 * lamt)
    tail = dict(N=N, rho=rho, LF=LF, sqN=sqN, sqLF=sqLF, kappa=kappa, alpha_lhs=float(lhs), alpha_rhs=float(rhs), margin=float(lhs / rhs))
    # comparison with the verifier's own barrier
    comp = dict(L_end_march_lean=float(chain[-1]['L1']), L_star_verifier=tl['L_star'], a_end_march_lean=float(chain[-1]['a1']), a_star=tl['a_star'],
                a_end_over_astar_minus1=float(a / A['astar'] - 1), N_over_Lstar_minus1=float(N / ex(tl['L_star']) - 1),
                kappa_over_verifier_minus1=float(kappa / ex(tl['kappa']) - 1), tau_tail_lean=float(sum(s_['D'] for s_ in chain)), N=float(N), kappa_lean=float(kappa), kappa_verifier=tl['kappa'], rho_lean=float(rho), rho_verifier=tl['rho'],
                LF_lean=float(LF), LF_verifier=tl['sqrt_LF'] ** 2, peak_sqrt_lean=float(max(math.sqrt(float(s['hi'])) for s in chain)))
    return dict(tag=tag, file=path, sha256=sha(path), alpha1=alpha1, Ly1=Ly1, cells=cells, anchor=anchor, chain=chain, tail=tail,
                checks=checks, comparison=comp, n_oracle_rows=len(rows), tau_tail_verifier=d['tau_tail_start'])

def jf(o):
    if isinstance(o, F): return dict(exact=str(o), float=float(o)) if o.denominator != 1 or True else str(o)
    if isinstance(o, dict): return {k: jf(v) for k, v in o.items()}
    if isinstance(o, list): return [jf(v) for v in o]
    return o

if __name__ == '__main__':
    T = {t: table(t) for t in RT}
    res = dict(args=dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'NEW', 'V4B', 'V4C', 'FIX', 'MOD', 'ETA', 'FLUX0', 'FLUX2')},
                         inputs={p: sha(p) for p in list(RT.values()) + [CJ, R2, ROOT + '/verifier/constants.py', ROOT + '/verifier/unc.py', ROOT + '/verifier/rhs_iv.py']},
                         NEXP=NEXP, DIG=DIG, DIGC=DIGC, TWO_C=str(TWO_C)),
               alpha_eq=ALPHA_EQ, F0=F0, mu=MU, eps=EPS, epsI=EPSI, eta=ETA, tables=T)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(jf(res), open(OUT, 'w'), indent=1)
    for t, v in T.items():
        print(t, 'checks', len(v['checks']), 'all ok;  worst ratio', min((c['ratio'] for c in v['checks'] if c['ratio']), default=None))
        print('  ', {k: (round(x, 6) if isinstance(x, float) else x) for k, x in v['comparison'].items()})
        print('   tail margin x%.2f' % v['tail']['margin'], 'cells', len(v['cells']), 'leaves', sum(c['nleaf'] for c in v['cells']), '+ anchor', v['anchor']['nleaf'])
    if '--lean' in sys.argv:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import gen_lean
        gen_lean.write(res, LEAN, lean_num, dtext)
