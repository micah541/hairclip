#!/usr/bin/env python3
"""R_WP22S: independent recheck of Cells/Table.lean (parsed from the Lean source, not from gen_cells.py output).
 A. parse Table.lean;  B. tableCheck re-implemented from Cells/Defs.lean in exact Fractions;
 C. literals against the certified JSON (direction);  D. alpha-equation constants, F0, 2C';
 E. Lean barrier against the verifier's barrier.   usage: nice -n 19 python3 -I -B recheck.py"""
import re, json, sys, math
from fractions import Fraction as F
LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Cells/Table.lean'
ROOT = '/home/claude/s1spec/step3nl_v4c'
RT = {'A15': ROOT + '/runs/P/rate_table_fin13v4c_a0.00015.json', 'A125': ROOT + '/runs/P/rate_table_fin13v4c_a0.000125.json'}
src = open(LEAN, encoding='utf-8').read()
def lit(s):
    s = s.strip()
    return F(s)   # Fraction parses '2.5e-15' exactly
ns = {}; cur = None; vals = {}
for line in src.split('\n'):
    m = re.match(r'namespace (\w+)', line)
    if m and m.group(1) in ('AEq', 'A15', 'A125'): cur = m.group(1); vals[cur] = {}
    m = re.match(r'def (\w+) : ℚ := (.*)$', line)
    if m and cur:
        nm, rhs = m.group(1), m.group(2).strip()
        try: vals[cur][nm] = lit(rhs)
        except Exception: vals[cur][nm] = rhs
A = vals['AEq']
muQ, epsQ, epsIQ = F(2, 25), F(1, 100000), F(3, 100000)
assert A['F0'] == '(1 - 1 / 10 ^ 12) * (muQ * (flux0 + epsIQ * flux2))', A['F0']
F0 = (1 - F(1, 10 ** 12)) * (muQ * (A['flux0'] + epsIQ * A['flux2']))
ac = dict(lamtAbs=A['lamtAbs'], beta0=A['beta0lead'] + A['beta0dlead'], beta1=A['beta1'], betaF=A['betaF'], fn0=A['fn0'], fn1=A['fn1'], fn2=A['fn2'],
          qbl=A['qb'] * A['qblSup'], strip=A['strip'])
twoC = A['twoC']
def parse_table(tag):
    blk = src.split('namespace ' + tag)[1].split('end ' + tag)[0]
    v = vals[tag]
    cells = {m.group(1): tuple(v[x] for x in m.group(2).split(', ')) for m in re.finditer(r'def (cell\d+) : Cell := ⟨(.*?)⟩', blk)}
    st = blk.split('def steps : List Step := [')[1].split(']')[0]
    steps = []
    for m in re.finditer(r'\{ cell := (\w+), D := (\S+), rp := (\S+), bb := (\S+), c := (\S+), sqhi := (\S+), L0 := (\S+), a0 := (\S+) \}', st):
        g = m.groups(); c = cells[g[0]]
        steps.append(dict(cellname=g[0], aup=c[0], lo=c[1], hi=c[2], U=c[3], D=lit(g[1]), rp=lit(g[2]), bb=lit(g[3]), c=lit(g[4]), sqhi=lit(g[5]), L0=lit(g[6]), a0=lit(g[7])))
    tl = blk.split('def tail : Tail where')[1].split('/--')[0]
    t = {}
    for m in re.finditer(r'(\w+) := (\S+)', tl):
        k, x = m.groups(); t[k] = v[x] if x in v else lit(x)
    tb = blk.split('def table : Table where')[1]
    assert 'Ly1 := ly1sqrt ^ 2' in tb and 'nexp := 8' in tb and 'alpha1 := alpha1' in tb
    return dict(alpha1=v['alpha1'], Ly1=v['ly1sqrt'] ** 2, steps=steps, tail=t, nexp=8, v=v)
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
        chk(f'{i}:D>0,|x|,|y|<=1,lo>0', s['D'] > 0 and abs(x) <= 1 and abs(y) <= 1 and s['lo'] > 0)
        chk(f'{i}:lo<=L0*min(1,eLo)', s['lo'] <= s['L0'] * min(1, eLo(n, x)), s['lo'], s['L0'] * min(1, eLo(n, x)))
        chk(f'{i}:(C2) max(L0,L0 eUp)+2C<hi', max(s['L0'], s['L0'] * eUp(n, x)) + twoC < s['hi'], max(s['L0'], s['L0'] * eUp(n, x)) + twoC, s['hi'])
        chk(f'{i}:U<rp', s['U'] < s['rp'])
        chk(f'{i}:(C3) pad', max(s['U'], 0) * twoC < (s['rp'] - s['U']) * s['lo'], max(s['U'], 0) * twoC, (s['rp'] - s['U']) * s['lo'])
        chk(f'{i}:a0>=0', s['a0'] >= 0)
        chk(f'{i}:max(a0,c)<aup', max(s['a0'], s['c']) < s['aup'], max(s['a0'], s['c']), s['aup'])
        chk(f'{i}:sqhi', s['sqhi'] >= 0 and s['hi'] <= s['sqhi'] ** 2)
        chk(f'{i}:beta<bb', betaQ(s['aup'], s['sqhi'], s['hi']) < s['bb'], betaQ(s['aup'], s['sqhi'], s['hi']), s['bb'])
        chk(f'{i}:bb<=lam c', s['bb'] <= ac['lamtAbs'] * s['c'], s['bb'], ac['lamtAbs'] * s['c'])
        chk(f'{i}:junction L', s['L0'] * eUp(n, x) <= Ln, s['L0'] * eUp(n, x), Ln)
        ae = s['c'] + max((s['a0'] - s['c']) * eUp(n, y), (s['a0'] - s['c']) * eLo(n, y))
        chk(f'{i}:junction a', ae <= an, ae, an)
        chk(f'{i}:[extra, not in Lean] L0>0', s['L0'] > 0)
    e = twoC / t['LF']
    chk('tail:0<rho<=-Us', 0 < t['rho'] <= -t['Us'], t['rho'], -t['Us'])
    chk('tail:rho<2lam', t['rho'] < 2 * ac['lamtAbs'])
    chk('tail:floor 2F0<=rho LF', 2 * F0 <= t['rho'] * t['LF'], 2 * F0, t['rho'] * t['LF'])
    chk('tail:0<LF<=N', 0 < t['LF'] <= t['N'])
    chk('tail:lo<=N', t['lo'] <= t['N'], t['lo'], t['N'])
    chk('tail:(C4) N(LF+2C)<hi LF', t['N'] * (t['LF'] + twoC) < t['hi'] * t['LF'], t['N'] * (t['LF'] + twoC), t['hi'] * t['LF'])
    chk('tail:kappa', t['kappa'] > 0 and t['kappa'] ** 2 * t['N'] <= t['astar'] ** 2, t['kappa'] ** 2 * t['N'], t['astar'] ** 2)
    chk('tail:aN', t['aN'] >= 0 and t['aN'] ** 2 <= t['kappa'] ** 2 * t['N'], t['aN'] ** 2, t['kappa'] ** 2 * t['N'])
    chk('tail:sqN,sqLF', t['sqN'] >= 0 and t['N'] <= t['sqN'] ** 2 and t['sqLF'] > 0 and t['sqLF'] ** 2 <= t['LF'])
    lhs = ((ac['beta0'] + ac['beta1'] * t['kappa'] * t['sqN']) * (1 + e) + ac['betaF'] * (ac['fn0'] * t['kappa'] + ac['fn1'] * t['kappa'] ** 2 * t['sqN'] + ac['fn2'] * t['kappa'] ** 3 * t['N'])
           + ac['qbl'] * (1 + e) * t['sqN'] + ac['strip'] / t['sqLF'])
    chk('tail:(C5)', lhs < (ac['lamtAbs'] - t['rho'] / 2) * t['kappa'], lhs, (ac['lamtAbs'] - t['rho'] / 2) * t['kappa'])
    chk('tail:F0,2C>=0', F0 >= 0 and twoC >= 0)
    return ok
def ex(x): return F(float(x))
res = {}
for tag in ('A15', 'A125'):
    T = parse_table(tag); out = []
    ok = table_check(T, out)
    print(f'== {tag}: tableCheck (re-implemented) = {ok};  {len(out)} checks, {sum(1 for o in out if not o[1])} fail')
    tight = sorted([o for o in out if o[2] is not None], key=lambda o: o[2])[:8]
    for nme, c, r in tight: print(f'     tight: {nme:38s} ratio x{r:.9f}')
    for key in ('max(a0,c)<aup', '(C2)', '(C3)', '(C4)', '(C5)', 'tail:lo<=N', 'tail:aN'):
        rr = [(n_, r) for n_, c, r in out if key in n_ and r is not None]
        print(f'     {key:16s} min ratio x{min(r for _, r in rr):.9g}  at {min(rr, key=lambda z: z[1])[0]}')
    # ---- C: literals against the JSON
    d = json.load(open(RT[tag])); rows = d['oracle_rows']; bad = 0
    S = T['steps']; nm = len(d['steps'])
    assert len(S) == nm + 1 and S[-1]['cellname'] == S[-2]['cellname'], 'extension step layout'
    for k, st in enumerate(d['steps']):
        s = S[k]
        m = [r for r in rows if r['floors'] and r['alpha_hi'] == st['alpha_up'] and r['Ly_lo'] == st['Ly_lo'] and r['Ly_hi'] == st['Ly_hi']]
        if not (len(m) >= 1 and all(r['U'] == st['rate_U'] for r in m)): bad += 1; print('   row mismatch', k)
        for nme, litv, raw, up in (('aup', s['aup'], st['alpha_up'], False), ('lo', s['lo'], st['Ly_lo'], True), ('hi', s['hi'], st['Ly_hi'], False), ('U', s['U'], st['rate_U'], True)):
            okd = (litv >= ex(raw)) if up else (litv <= ex(raw)); rel = abs(float(litv / ex(raw) - 1))
            if not okd or rel > 2e-16: bad += 1; print('   LITERAL', tag, k, nme, okd, rel)
        if not (s['D'] <= ex(st['D']) and float(1 - s['D'] / ex(st['D'])) < 2e-16): bad += 1; print('   D', k)
    tl = d['tail']; t = T['tail']
    m = [r for r in rows if (not r['floors']) and r['alpha_hi'] == tl['a_star'] and r['U'] == tl['rate_s_U']]
    assert len(m) == 1; ra = m[0]
    for nme, litv, raw, up in (('astar', t['astar'], ra['alpha_hi'], False), ('lo', t['lo'], ra['Ly_lo'], True), ('hi', t['hi'], ra['Ly_hi'], False), ('Us', t['Us'], ra['U'], True)):
        okd = (litv >= ex(raw)) if up else (litv <= ex(raw)); rel = abs(float(litv / ex(raw) - 1))
        if not okd or rel > 2e-16: bad += 1; print('   LITERAL anchor', nme, okd, rel)
    assert T['alpha1'] == F(str(d['alpha1'])) and T['Ly1'] == F('5e-8') ** 2 and d['args']['env']['LY1SQ'] == '5e-8'
    assert d['args']['env']['FLUX0'] == '1.64e-20' and d['args']['env']['FLUX2'] == '8.0e-20' and A['flux0'] == F('1.64e-20') and A['flux2'] == F('8.0e-20')
    assert d['args']['env']['ETA'] == '0.01'
    print(f'   literals vs JSON: {bad} bad (cells {nm}, anchor row floors=False, slack path unused: rate_U == U for all)')
    # verifier's Ly1 (1+1e-12) start, anchor box lower end vs L*
    print(f'   anchor lo/L* -1 = {float(t["lo"]/ex(tl["L_star"]) - 1):.3e};  N/L* - 1 = {float(t["N"]/ex(tl["L_star"]) - 1):.6e};  N/lo - 1 = {float(t["N"]/t["lo"] - 1):.6e}')
    print(f'   a(march end, Lean, before ext) = {float(S[-1]["a0"]):.10e}  vs a* = {float(t["astar"]):.10e}  rel {float(S[-1]["a0"]/t["astar"] - 1):+.3e};  aN/a* - 1 = {float(t["aN"]/t["astar"] - 1):+.4e}')
    print(f'   L(march end, Lean, before ext) / L* - 1 = {float(S[-1]["L0"]/ex(tl["L_star"]) - 1):+.3e}')
    print(f'   kappa Lean / verifier - 1 = {float(t["kappa"]/ex(tl["kappa"]) - 1):+.4e};  rho Lean/verifier - 1 = {float(t["rho"]/ex(tl["rho"]) - 1):+.3e};  LF Lean / verifier - 1 = {float(t["LF"]/ex(tl["sqrt_LF"])**2 - 1):+.3e}')
    # ---- E: tail barrier ratio Lean / verifier at the same time (tau >= tau_t + ext): l_lean = N e^{-rho (tau - tau_t - 1/20)}, l_v = L* e^{-rho (tau - tau_t)}
    rho = float(t['rho']); ext = float(S[-1]['D'])
    rl = float(t['N'] / ex(tl['L_star'])) * math.exp(rho * ext)
    ra_ = float(t['kappa'] / ex(tl['kappa'])) * math.sqrt(rl)
    print(f'   [float] tail barrier Lean/verifier: Lambda x(1+{rl-1:.4e}), alpha x(1+{ra_-1:.4e})  (above the floor; tail starts {ext} later)')
    res[tag] = dict(ok=ok, bad=bad)
# ---- D: constants
cj = json.load(open(ROOT + '/v4cert/out/constants_v4.json'))['constants']; r2 = json.load(open(ROOT + '/v4bcert/out/r2_strip_ibp.json'))
badc = 0
for nme, key in (('beta0lead', 'BETA0'), ('beta0dlead', 'BETA0_dlead'), ('beta1', 'BETA1'), ('betaF', 'BETAF'), ('fn0', 'FN0'), ('fn1', 'FN1'), ('fn2', 'C3'), ('qb', 'QB')):
    raw = ex(cj[key]['value'])
    if not (A[nme] >= raw and float(A[nme] / raw - 1) < 2e-16): badc += 1; print('  CONST', nme)
if not (A['strip'] >= ex(r2['STRIP_BETA_R2'])): badc += 1; print('  CONST strip')
fc = json.load(open('/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json'))
def get(d, path):
    for p in path.split('.'): d = d[p]
    return d
tc = get(fc, 'res.two_Cp.up'); print('  flux2_cert res.two_Cp.up =', tc, ' Lean twoC =', float(twoC), ' ok', twoC >= ex(tc))
print('  flux2_cert keys res:', [k for k in fc['res'].keys()][:40])
for k in ('s', 'Sp', 'Cp', 'F0'):
    if k in fc['res']: print('   res.' + k, fc['res'][k])
print('  F0 Lean =', float(F0), ' exact mu(FLUX0+epsI FLUX2) =', float(muQ * (A['flux0'] + epsIQ * A['flux2'])), ' rate table F0 =', json.load(open(RT['A15']))['tail']['floor_terms']['F0'])
print('  alpha-eq constants vs JSON: bad =', badc, '; lamtAbs =', A['lamtAbs'], '; residual lamt double -0.2561532224577463 <= -lamtAbs:', F(-0.2561532224577463) <= -A['lamtAbs'])
print('  qblSup literal', float(A['qblSup']))
print('SUMMARY', res, 'const_bad', badc)
