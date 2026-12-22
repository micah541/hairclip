#!/usr/bin/env python3
"""R_WP22: recheck of Cells/Table.lean (snapshot WP22S/snap_final, post R-1/R-3/R-5/a*>=0), parsed from the Lean source.
 tableCheck re-implemented from snap_final/Defs.lean in exact Fractions; literals vs certified JSON; Lean barrier vs verifier's.
 usage: nice -n 19 python3 -I -B recheck2.py"""
import re, json, math
from fractions import Fraction as F
LEAN = '/home/claude/s1spec/step3nl_v4c_c4repad/shadow/Cells/Table.lean'
ROOT = '/home/claude/s1spec/step3nl_v4c'
RT = {'A15': ROOT + '/runs/P/rate_table_fin13v4c_a0.00015.json', 'A125': ROOT + '/runs/P/rate_table_fin13v4c_a0.000125.json'}
src = open(LEAN, encoding='utf-8').read()
lit = lambda s: F(s.strip())
cur = None; vals = {}
for line in src.split('\n'):
    m = re.match(r'namespace (\w+)', line)
    if m and m.group(1) in ('AEq', 'A15', 'A125'): cur = m.group(1); vals[cur] = {}
    m = re.match(r'def (\w+) : ℚ := (.*)$', line)
    if m and cur:
        try: vals[cur][m.group(1)] = lit(m.group(2))
        except Exception: vals[cur][m.group(1)] = m.group(2).strip()
A = vals['AEq']
muQ, epsQ, epsIQ = F(2, 25), F(1, 100000), F(3, 100000)
assert A['F0'] == '(1 - 1 / 10 ^ 12) * (muQ * (flux0 + epsIQ * flux2))', A['F0']
F0 = (1 - F(1, 10 ** 12)) * (muQ * (A['flux0'] + epsIQ * A['flux2']))
acblk = src.split('def ac : AlphaEq')[1].split('\n\n')[0]
print('AEq.ac block:', ' | '.join(l.strip() for l in acblk.strip().split('\n')))
ac = dict(lamtAbs=A['lamtAbs'], beta0=A['beta0lead'] + A['beta0dlead'], beta1=A['beta1'], betaF=A['betaF'], fn0=A['fn0'], fn1=A['fn1'], fn2=A['fn2'],
          qbl=A['qb'] * A['qblSup'], strip=A['strip'])
twoC = A['twoC']
def parse_table(tag):
    blk = src.split('namespace ' + tag)[1].split('end ' + tag)[0]
    v = vals[tag]
    cells = {m.group(1): tuple(v[x] for x in m.group(2).split(', ')) for m in re.finditer(r'def (cell\d+) : Cell := ⟨(.*?)⟩', blk)}
    st = blk.split('def steps : List Step := [')[1].split(']')[0]
    steps = []
    for m in re.finditer(r'\{ cell := (\w+), D := (\S+), rp := (\S+), au := (\S+), bb := (\S+), c := (\S+), sqhi := (\S+), L0 := (\S+), a0 := (\S+) \}', st):
        g = m.groups(); c = cells[g[0]]
        steps.append(dict(cellname=g[0], aup=c[0], lo=c[1], hi=c[2], U=c[3], D=lit(g[1]), rp=lit(g[2]), au=lit(g[3]), bb=lit(g[4]), c=lit(g[5]), sqhi=lit(g[6]), L0=lit(g[7]), a0=lit(g[8])))
    assert len(steps) == st.count('cell :='), 'step parse'
    tl = blk.split('def tail : Tail where')[1].split('/--')[0]
    t = {}
    for m in re.finditer(r'(\w+) := (\S+)', tl):
        k, x = m.groups(); t[k] = v[x] if x in v else lit(x)
    assert set(t) == {'astar','lo','hi','Us','N','aN','rho','LF','sqN','sqLF','kappa'}, t.keys()
    tb = blk.split('def table : Table where')[1]
    n = int(re.search(r'nexp := (\d+)', tb).group(1))
    for must in ('alpha1 := alpha1', 'Ly1 := ly1sqrt ^ 2', 'steps := steps', 'tail := tail', 'ac := AEq.ac', 'twoC := AEq.twoC', 'F0 := AEq.F0'): assert must in tb, must
    return dict(alpha1=v['alpha1'], Ly1=v['ly1sqrt'] ** 2, steps=steps, tail=t, nexp=n, v=v)
# ExpQ.lean: expTQ n x = sum_{i<n} x^i/i!, expE = |x|^n (n+1)/(n! n)   (checked against snap_final/ExpQ.lean below)
def expT(n, x): return sum(F(x) ** i / math.factorial(i) for i in range(n))
def expE(n, x): return abs(F(x)) ** n * F(n + 1, math.factorial(n) * n)
def eUp(n, x): return expT(n, x) + expE(n, x)
def eLo(n, x): return expT(n, x) - expE(n, x)
def betaQ(a, sq, L): return (ac['beta0'] + ac['beta1'] * a) * sq + ac['betaF'] * (ac['fn0'] * a + ac['fn1'] * a ** 2 + ac['fn2'] * a ** 3) + ac['qbl'] * L + ac['strip']
def table_check(T, out):
    n = T['nexp']; ok = True
    def chk(name, cond, lhs=None, rhs=None):
        nonlocal ok
        ok &= bool(cond)
        r = (float(F(rhs) / F(lhs)) if (lhs not in (None, 0) and rhs is not None) else None)
        out.append((name, bool(cond), r))
    chk('nonnegB', ac['lamtAbs'] > 0 and all(ac[k] >= 0 for k in ac))
    S = T['steps']; t = T['tail']
    nxt = lambda i: (S[i + 1]['L0'], S[i + 1]['a0']) if i + 1 < len(S) else (t['N'], t['aN'])
    chk('start', n > 0 and T['Ly1'] <= S[0]['L0'] and T['alpha1'] <= S[0]['a0'] and T['alpha1'] >= 0 and T['Ly1'] >= 0)
    for i, s in enumerate(S):
        x = 2 * s['rp'] * s['D']; y = -ac['lamtAbs'] * s['D']; Ln, an = nxt(i)
        chk(f'{i}:D>0', s['D'] > 0); chk(f'{i}:|x|<=1', abs(x) <= 1); chk(f'{i}:|y|<=1', abs(y) <= 1); chk(f'{i}:lo>0', s['lo'] > 0)
        chk(f'{i}:lo<=L0*min(1,eLo)', s['lo'] <= s['L0'] * min(1, eLo(n, x)), s['lo'], s['L0'] * min(1, eLo(n, x)))
        chk(f'{i}:(C2) max(L0,L0 eUp)+2C<hi', max(s['L0'], s['L0'] * eUp(n, x)) + twoC < s['hi'], max(s['L0'], s['L0'] * eUp(n, x)) + twoC, s['hi'])
        chk(f'{i}:U<rp', s['U'] < s['rp'])
        chk(f'{i}:(C3) pad', max(s['U'], 0) * twoC < (s['rp'] - s['U']) * s['lo'], max(s['U'], 0) * twoC, (s['rp'] - s['U']) * s['lo'])
        chk(f'{i}:L0>0', s['L0'] > 0); chk(f'{i}:a0>=0', s['a0'] >= 0)
        chk(f'{i}:max(a0,c)<=au', max(s['a0'], s['c']) <= s['au'], max(s['a0'], s['c']), s['au'])
        chk(f'{i}:au<=aup', s['au'] <= s['aup'], s['au'], s['aup'])
        chk(f'{i}:sqhi>=0', s['sqhi'] >= 0); chk(f'{i}:hi<=sqhi^2', s['hi'] <= s['sqhi'] ** 2, s['hi'], s['sqhi'] ** 2)
        chk(f'{i}:beta(au)<bb', betaQ(s['au'], s['sqhi'], s['hi']) < s['bb'], betaQ(s['au'], s['sqhi'], s['hi']), s['bb'])
        chk(f'{i}:bb<=lam c', s['bb'] <= ac['lamtAbs'] * s['c'], s['bb'], ac['lamtAbs'] * s['c'])
        chk(f'{i}:junction L', s['L0'] * eUp(n, x) <= Ln, s['L0'] * eUp(n, x), Ln)
        ae = s['c'] + max((s['a0'] - s['c']) * eUp(n, y), (s['a0'] - s['c']) * eLo(n, y))
        chk(f'{i}:junction a', ae <= an, ae, an)
    e = twoC / t['LF']
    chk('tail:0<rho', 0 < t['rho']); chk('tail:rho<=-Us', t['rho'] <= -t['Us'], t['rho'], -t['Us'])
    chk('tail:rho<2lam', t['rho'] < 2 * ac['lamtAbs'])
    chk('tail:floor 2F0<=rho LF', 2 * F0 <= t['rho'] * t['LF'], 2 * F0, t['rho'] * t['LF'])
    chk('tail:0<LF', 0 < t['LF']); chk('tail:LF<=N', t['LF'] <= t['N'])
    chk('tail:lo<=N', t['lo'] <= t['N'], t['lo'], t['N'])
    chk('tail:(C4) N(LF+2C)<hi LF', t['N'] * (t['LF'] + twoC) < t['hi'] * t['LF'], t['N'] * (t['LF'] + twoC), t['hi'] * t['LF'])
    chk('tail:kappa>0', t['kappa'] > 0); chk('tail:astar>=0', t['astar'] >= 0)
    chk('tail:kappa^2 N<=astar^2', t['kappa'] ** 2 * t['N'] <= t['astar'] ** 2, t['kappa'] ** 2 * t['N'], t['astar'] ** 2)
    chk('tail:aN>=0', t['aN'] >= 0); chk('tail:aN^2<=kappa^2 N', t['aN'] ** 2 <= t['kappa'] ** 2 * t['N'], t['aN'] ** 2, t['kappa'] ** 2 * t['N'])
    chk('tail:sqN', t['sqN'] >= 0 and t['N'] <= t['sqN'] ** 2); chk('tail:sqLF', t['sqLF'] > 0 and t['sqLF'] ** 2 <= t['LF'])
    lhs = ((ac['beta0'] + ac['beta1'] * t['kappa'] * t['sqN']) * (1 + e) + ac['betaF'] * (ac['fn0'] * t['kappa'] + ac['fn1'] * t['kappa'] ** 2 * t['sqN'] + ac['fn2'] * t['kappa'] ** 3 * t['N'])
           + ac['qbl'] * (1 + e) * t['sqN'] + ac['strip'] / t['sqLF'])
    chk('tail:(C5)', lhs < (ac['lamtAbs'] - t['rho'] / 2) * t['kappa'], lhs, (ac['lamtAbs'] - t['rho'] / 2) * t['kappa'])
    chk('tail:F0>=0', F0 >= 0); chk('tail:2C>=0', twoC >= 0)
    return ok
ex = lambda x: F(float(x))
res = {}
for tag in ('A15', 'A125'):
    T = parse_table(tag); out = []
    ok = table_check(T, out)
    print(f'== {tag}: nexp={T["nexp"]}  tableCheck (re-implemented, new Defs) = {ok};  {len(out)} atomic checks, {sum(1 for o in out if not o[1])} fail')
    for key in ('max(a0,c)<=au', 'au<=aup', 'beta(au)<bb', '(C2)', '(C3)', '(C4)', '(C5)', 'tail:lo<=N', 'tail:aN^2', 'tail:kappa^2', 'junction L', 'junction a', 'lo<=L0', 'floor'):
        rr = [(n_, r) for n_, c, r in out if key in n_ and r is not None]
        print(f'     {key:16s} min ratio x{min(r for _, r in rr):.12g}  at {min(rr, key=lambda z: z[1])[0]}')
    d = json.load(open(RT[tag])); rows = d['oracle_rows']; bad = 0
    S = T['steps']; t = T['tail']; tl = d['tail']
    assert len(S) == len(d['steps']), 'no extension step: #Lean steps == #verifier steps'
    worstL = worsta = -9
    for k, st in enumerate(d['steps']):
        s = S[k]
        assert s['cellname'] == f'cell{k}'
        m = [r for r in rows if r['floors'] and r['alpha_hi'] == st['alpha_up'] and r['Ly_lo'] == st['Ly_lo'] and r['Ly_hi'] == st['Ly_hi']]
        if not (len(m) >= 1 and all(r['U'] == st['rate_U'] for r in m)): bad += 1; print('   row mismatch', k)
        for nme, litv, raw, up in (('aup', s['aup'], st['alpha_up'], False), ('lo', s['lo'], st['Ly_lo'], True), ('hi', s['hi'], st['Ly_hi'], False), ('U', s['U'], st['rate_U'], True)):
            okd = (litv >= ex(raw)) if up else (litv <= ex(raw)); rel = abs(float(litv / ex(raw) - 1))
            if not okd or rel > 2e-16: bad += 1; print('   LITERAL', tag, k, nme, okd, rel)
        if s['D'] != ex(st['D']): bad += 1; print('   D not the exact verifier double', k)
        Rb = st['rate_U']; rr = Rb + 1e-9 * max(1.0, abs(Rb))
        if s['rp'] != ex(rr): bad += 1; print('   rp not the verifier double rr', k, float(s['rp']), rr)
        if s['au'] != s['a0']: print('   note: au != a0 at', k)
        # step-end values (Lean: next step start, or N/aN) against the verifier's alpha_next, sqrtL_next^2
        Ln, an = (S[k + 1]['L0'], S[k + 1]['a0']) if k + 1 < len(S) else (None, t['aN'])
        if k + 1 < len(S):
            rL = float(Ln / ex(st['sqrtL_next']) ** 2 - 1); worstL = max(worstL, rL)
            if not Ln <= ex(st['sqrtL_next']) ** 2: bad += 1; print('   STEP END L above verifier', k, rL)
        ra = float(an / ex(st['alpha_next']) - 1); worsta = max(worsta, ra)
        if not an <= ex(st['alpha_next']): bad += 1; print('   STEP END a above verifier', k, ra)
    # Lean march-end L before max with anchor lo: L0_last * eUp
    s = S[-1]; Lend = s['L0'] * eUp(T['nexp'], 2 * s['rp'] * s['D'])
    print(f'   step ends: max over steps of (Lean L_end/verifier sqrtL_next^2 - 1) = {worstL:+.3e}; (Lean a_end/verifier alpha_next - 1) = {worsta:+.3e}')
    print(f'   last step: L0 eUp / verifier sqrtL_next^2 - 1 = {float(Lend/ex(d["steps"][-1]["sqrtL_next"])**2 - 1):+.3e}; L0 eUp / L* - 1 = {float(Lend/ex(tl["L_star"]) - 1):+.3e}; L0 eUp <= N: {Lend <= t["N"]}')
    S0 = S[0]
    print(f'   start: L0 = Ly1 exactly: {S0["L0"] == T["Ly1"]}; a0 = alpha1: {S0["a0"] == T["alpha1"]} (verifier starts at x(1+1e-12))')
    m = [r for r in rows if (not r['floors']) and r['alpha_hi'] == tl['a_star'] and r['U'] == tl['rate_s_U']]
    assert len(m) == 1; ra = m[0]
    for nme, litv, raw, up in (('astar', t['astar'], ra['alpha_hi'], False), ('lo', t['lo'], ra['Ly_lo'], True), ('hi', t['hi'], ra['Ly_hi'], False), ('Us', t['Us'], ra['U'], True)):
        okd = (litv >= ex(raw)) if up else (litv <= ex(raw)); rel = abs(float(litv / ex(raw) - 1))
        if not okd or rel > 2e-16: bad += 1; print('   LITERAL anchor', nme, okd, rel)
    assert T['alpha1'] == F(str(d['alpha1'])) and T['Ly1'] == F('5e-8') ** 2 and d['args']['env']['LY1SQ'] == '5e-8'
    assert d['args']['env']['FLUX0'] == '1.64e-20' and d['args']['env']['FLUX2'] == '8.0e-20' and A['flux0'] == F('1.64e-20') and A['flux2'] == F('8.0e-20')
    print(f'   literals vs JSON + D, rp exact doubles: {bad} bad (cells {len(S)}, anchor = floors=False row)')
    print(f'   a_end(=aN)/a* - 1 = {float(t["aN"]/t["astar"] - 1):+.4e} (vs JSON a_star: {float(t["aN"]/ex(tl["a_star"]) - 1):+.4e});  N/L* - 1 = {float(t["N"]/ex(tl["L_star"]) - 1):+.4e};  N == anchor lo: {t["N"] == t["lo"]}')
    print(f'   kappa Lean/verifier - 1 = {float(t["kappa"]/ex(tl["kappa"]) - 1):+.3e}; rho Lean/verifier - 1 = {float(t["rho"]/ex(tl["rho"]) - 1):+.3e}; LF Lean/verifier sqrt_LF^2 - 1 = {float(t["LF"]/ex(tl["sqrt_LF"])**2 - 1):+.3e}')
    sumD = sum(s['D'] for s in S); print(f'   tau_t - tau_1 = sum D = {float(sumD)!r}; verifier tau_tail_start = {d["tau_tail_start"]!r}; last step tau = {d["steps"][-1]["tau"]!r}')
    res[tag] = dict(ok=ok, bad=bad)
# constants
cj = json.load(open(ROOT + '/v4cert/out/constants_v4.json'))['constants']; r2 = json.load(open(ROOT + '/v4bcert/out/r2_strip_ibp.json'))
badc = 0
for nme, key in (('beta0lead', 'BETA0'), ('beta0dlead', 'BETA0_dlead'), ('beta1', 'BETA1'), ('betaF', 'BETAF'), ('fn0', 'FN0'), ('fn1', 'FN1'), ('fn2', 'C3'), ('qb', 'QB')):
    raw = ex(cj[key]['value'])
    if not (A[nme] >= raw and float(A[nme] / raw - 1) < 2e-16): badc += 1; print('  CONST', nme)
if not (A['strip'] >= ex(r2['STRIP_BETA_R2'])): badc += 1; print('  CONST strip')
e2 = json.load(open(ROOT + '/v4bcert/out/e2_consts.json'))
lr = e2['a_LAMT']['lamt_residual_double']
print('  lamtRes == exact double of e2_consts a_LAMT.lamt_residual_double:', A['lamtRes'] == ex(lr), repr(lr), '; lamtRes <= -lamtAbs:', A['lamtRes'] <= -A['lamtAbs'], '; gap', float(-A['lamtAbs'] - A['lamtRes']))
print('  a_LAMT record:', {k: e2['a_LAMT'][k] for k in list(e2['a_LAMT'])[:8]})
fc = json.load(open('/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json'))
print('  twoC >= flux2_cert two_Cp.up:', twoC >= ex(fc['res']['two_Cp']['up']), ' F0_lean <= rate-table F0:', F0 <= ex(json.load(open(RT['A15']))['tail']['floor_terms']['F0']))
print('  handoff: 1.1739e-4 <= alpha1 (1.25e-4, 1.5e-4):', F('1.1739e-4') <= vals['A125']['alpha1'], F('1.1739e-4') <= vals['A15']['alpha1'], ' (2.29e-8)^2 <= Ly1:', F('2.29e-8') ** 2 <= F('5e-8') ** 2)
print('  alpha-eq constants vs JSON: bad =', badc)
print('SUMMARY', res, 'const_bad', badc)
