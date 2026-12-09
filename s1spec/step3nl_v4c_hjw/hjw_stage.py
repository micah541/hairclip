"""step3nl_v4c_hjw: certified export stage for the Lean premise SAHypT.hjw (H-J-W window integrals).
Spec: s1spec/writeup/lean_wp/TAKEOVER/G_HJW/G_HJW_REPORT.md section 4.  Decision (main session): option U (one theta/delta cell covering the whole
march, alpha <= 1.6e-4, Lambda <= max Ly_hi); the per-cell export is stored as fallback.

Steps
 1. assert input hashes (rate table + its args.inputs vs manifest v39; every pinned path checked); record all other inputs (sha256).
 2. rerun closure.unconditional() of fin13v4c (run_v4c.sh environment) with recorders; assert it reproduces the stored `unc` block exactly.
 3. option U: one new bb.bound_cell at (max alpha_up, max Ly_hi) (fresh Oracle, theta=0.05, delta=0.2, L dropped) and unc.Phi(1.6e-4).
 4. tail_cert mode s: parse runs/P/tail_cert_log.txt (lo(H) >= 2, NEG = (2,2)); rerun tail_cert.run('s') in memory, base mode and theta/delta mode.
 5. Phi(alpha) = sum_k l_k(alpha)^2/(4 delta n_k) recomputed in EXACT rationals (fractions.Fraction) from rhs_iv.L_list (the verifier's single list),
    with the verifier's constants read as the exact decimals arb was given; alpha = max(decimal, double, Lean literal); assert float Phi >= exact.
 6. export: per cell (aup, hi, D, r1, Phi, leaves), delta/theta/kappa, tail, option U; outward decimal literals (dir up for r1/Phi/r1*,
    dir down for aup/hi), checked exactly against the raw values.
 7. Lean-shaped hjw arithmetic in exact rationals against SA/Consts.lean J0,J1,J2,J4, s0,s1,s2,s4, kappaJ (and c1W; Cells/Table.lean twoC, A15
    steps D/L0, tail N/rho/LF; EIS/Const.lean MU1/MU2; Cells/Defs.lean muQ/epsIQ), using the exported literals; rooms reported.
Run: python3 -B tools/watchdog.py python3 -B hjw_stage.py OUTDIR      (watchdog: nice 19, RSS <= 800 MB, poll 0.5 s)
Writes only into OUTDIR: hjw_export.json (deterministic), hjw_stage.log (deterministic), timing.json (timing only)."""
import os, sys, json, hashlib, time, re, math
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(sys.argv[1]); os.makedirs(OUT, exist_ok=True)
V = '/home/claude/s1spec/step3nl_v4c/verifier'
RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
TCLOG = '/home/claude/s1spec/step3nl_v4c/runs/P/tail_cert_log.txt'
MAN = '/home/claude/s1spec/step4/p2/out_v39/FINAL_manifest_v39.json'
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
LF_CONSTS, LF_TABLE, LF_EIS, LF_DEFS = (f'{LEAN}/SA/Consts.lean', f'{LEAN}/Cells/Table.lean', f'{LEAN}/EIS/Const.lean', f'{LEAN}/Cells/Defs.lean')
GATE = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/G_HJW/out'
sys.path.insert(0, os.path.join(HERE, 'tools')); from pins import pins
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
T0 = time.time(); timing = {}
logl = []
def log(s): print(s, flush=True); logl.append(s)

# ------------------------------------------------------------------ 1. inputs
P = pins()
assert sha(RT) in P[RT], 'rate table hash vs manifest v39'
rt = json.load(open(RT))
pin_status = {RT: 'pinned (manifest v39)'}
for p_, h_ in rt['args']['inputs'].items():
    assert sha(p_) == h_, ('rate-table args hash', p_)
    if p_ in P: assert h_ in P[p_], ('manifest', p_); pin_status[p_] = 'pinned (manifest v39)'
    else: pin_status[p_] = 'pinned indirectly (rate_table args.inputs)'
env = dict(PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
           DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20', TAG='hjw', LY1SQ='5e-8')
for k_, v_ in rt['args']['env'].items():
    if v_ is not None and k_ != 'TAG': assert env.get(k_) == v_, (k_, v_, env.get(k_))
assert os.environ.get('PYTHONHASHSEED') == '0', 'run with PYTHONHASHSEED=0 (the watchdog command line sets it via env)'
os.environ.update(env)
sys.path.insert(0, V)
import closure, unc, bb, rhs_iv as R, constants as K, tail_cert
log(f'inputs: rate table {sha(RT)[:16]} = manifest v39; {len(rt["args"]["inputs"])} args.inputs hashes asserted')

# ------------------------------------------------------------------ 2. replay of unconditional()
calls = []
_rate = closure.Oracle.rate
def rate(self, a_up, Llo, Lhi, floors=True):
    r = _rate(self, a_up, Llo, Lhi, floors=floors); row = dict(self.rows[-1]); row.pop('secs', None)
    row['delta'] = K.DELTA_NEG; row['theta'] = K.THETA; calls.append(('rate', row)); return r
closure.Oracle.rate = rate
_Phi = unc.Phi
def Phi_rec(a_hi, delta, theta):
    r = _Phi(a_hi, delta, theta); calls.append(('Phi', dict(a_hi=a_hi, delta=delta, theta=theta, Phi=r[0], kappa=list(r[1])))); return r
unc.Phi = Phi_rec
def vlog(s): logl.append('  [verifier] ' + s.strip()); print(s, flush=True)
t = time.time()
u = closure.unconditional(rt, float(env['THETA']), float(env['DELTA']), closure.Oracle(tol=5e-4, rtol=0.005, log=vlog), vlog)
timing['replay_s'] = round(time.time() - t, 1)
same = json.dumps(u, sort_keys=True) == json.dumps(rt['unc'], sort_keys=True)
assert same, 'replay does not reproduce the stored unc block'
log('replay: closure.unconditional() reproduces the stored `unc` block exactly (json equality)')
rates = [c[1] for c in calls if c[0] == 'rate']; phis = [c[1] for c in calls if c[0] == 'Phi']
NK = len(rt['steps']); assert NK == 10 and len(rates) == NK + 1 and len(phis) == NK + 1, (len(rates), len(phis))
for k, st in enumerate(rt['steps']):
    r, p = rates[k], phis[k]
    assert r['alpha_hi'] == st['alpha_up'] and r['Ly_lo'] == st['Ly_hi'] == r['Ly_hi'] and p['a_hi'] == st['alpha_up'] and r['floors'] is True
    assert r['delta'] == 0.2 and r['theta'] == 0.05 and p['delta'] == 0.2 and p['theta'] == 0.05
tr, tp = rates[NK], phis[NK]; tl = rt['tail']
assert tr['U'] <= 0 and tr['alpha_hi'] == tl['a_star'] and tr['Ly_lo'] == tl['L_star'] and u['delta_tail'] == tr['delta'] == 0.2

# ------------------------------------------------------------------ 3. option U
aU = max(s['alpha_up'] for s in rt['steps']); LU = max(s['Ly_hi'] for s in rt['steps'])
R.set_theta(0.05); R.set_mode(0.2, True)
try:
    t = time.time()
    orcU = closure.Oracle(tol=5e-4, rtol=0.005, log=vlog)
    r1U = _rate(orcU, aU, LU, LU); rowU = dict(orcU.rows[-1]); timing['optionU_bb_s'] = rowU.pop('secs', None)
    phU, kapU = _Phi(aU, 0.2, 0.05)
finally:
    R.set_theta(0.0); R.set_mode(0.0, False)
gU = json.load(open(f'{GATE}/unc_uniform.json'))
log(f'option U: bb.bound_cell(alpha<= {aU!r}, Ly_hi={LU!r}) r1={r1U!r} (lb {rowU["lb"]!r}, {rowU["nleaf"]} leaves); Phi={phU!r} kappa={kapU}; '
    f'equal to gate prototype: r1 {r1U == gU["r1"]}, Phi {phU == gU["Phi"]}')

# ------------------------------------------------------------------ 4. tail_cert mode s
tc_txt = open(TCLOG).read()
m = re.search(r'mode s\s*: H=\(([-\d.]+), ([-\d.]+)\)\s+L=\(([-\d.]+), ([-\d.]+)\)\s+NEG=\(([-\d.]+), ([-\d.]+)\)', tc_txt)
assert m and 'required condition for mode s: OK' in tc_txt and 'TAIL_CERT PASS' in tc_txt
Hs = (float(m.group(1)), float(m.group(2))); Ls_ = (float(m.group(3)), float(m.group(4))); Ns = (float(m.group(5)), float(m.group(6)))
assert Hs[0] >= 2 and Ns == (2, 2) and Ls_[1] <= 2
tc_rerun = {}
for nm, (th_, dl_) in (('base', (0.0, 0.0)), ('theta0.05_delta0.2_dropL', (0.05, 0.2))):
    R.set_theta(th_); R.set_mode(dl_, dl_ > 0)
    try: H_, L_, N_ = tail_cert.run('s')
    finally: R.set_theta(0.0); R.set_mode(0.0, False)
    assert H_[0] >= 2 and tuple(N_) == (2, 2), (nm, H_, N_)
    tc_rerun[nm] = dict(H=list(H_), L=list(L_), NEG=list(N_), lo_H_ge_2=True)
log(f'tail_cert mode s: pinned-run log H={Hs} L={Ls_} NEG={Ns} (lo(H)>=2 OK); in-memory rerun {tc_rerun}')

# ------------------------------------------------------------------ 5. exact Phi
FD = lambda v: Fr(repr(v)) if isinstance(v, float) else Fr(str(v))     # the exact decimal that arb(str/repr(v)) encloses
def kd_exact():
    kd = {n: FD(v) for n, v in K.V4C.items()}
    kd['two'] = Fr(2); kd['f572'] = Fr('5.72'); kd['t22'] = Fr('2.2'); kd['t12'] = Fr('1.2')
    if getattr(K, 'V4B', False):
        for n_ in ('N3E2', 'NH2R', 'NF12', 'GABN', 'RA2', 'RB2'): kd[n_] = FD(K.E0B[n_])
        kd['one'] = Fr(1)
    return kd
KD = kd_exact()
assert K.NEW, 'unc.lk must use lk_v4'
def nk_exact(theta):
    th = FD(theta); mu = FD(K.MU); eps = FD(K.EPS); eI = FD(K.EPSI)
    return dict(A=Fr(1, 32) - FD(K.PI3), B=Fr(1, 9), D4=eps / 2, V0=mu * FD(K.MU1) * (1 - th), V2=(1 - th) * (mu / 2 + mu * eI * FD(K.MU2)), V4=(1 - th) * mu * eI / 2)
def lk_exact(al, kap):
    k3, k1, k2 = [FD(x) for x in kap]
    mu = FD(K.MU); eI = FD(K.EPSI); eps = FD(K.EPS); c1 = FD(K.c1); C1W = FD(K.C1W)
    l = {n: Fr(0) for n in ('A', 'B', 'D4', 'V0', 'V2', 'V4')}
    for cf, mono in R.L_list(al, KD, mu, mu * eI, eps):
        if mono in l: l[mono] += cf
        elif mono == 'W3': l['B'] += cf * (k3 + c1 / k3) / 2; l['D4'] += cf / (2 * k3)
        elif mono == 'V1': l['V0'] += cf * (k1 + C1W / k1) / 2; l['V2'] += cf / (2 * k1)
        elif mono == 'V3': l['V2'] += cf * (k2 + C1W / k2) / 2; l['V4'] += cf / (2 * k2)
        else: raise KeyError(mono)
    return l
def phi_exact(al, delta, theta, kap):
    n = nk_exact(theta); l = lk_exact(al, kap); d = FD(delta)
    for k_ in l: assert l[k_] >= 0, ('l_k must be >= 0', k_)
    return sum((l[k_] * l[k_] / (4 * d * n[k_]) for k_ in n), Fr(0)), l, n

# ------------------------------------------------------------------ Lean literals
def lean_defs(path):
    txt = open(path, encoding='utf-8').read(); d = {}
    for mm in re.finditer(r'^def (\w+) : [ℝℚ] := ([-0-9.e/ ]+?)\s*$', txt, re.M):
        d.setdefault(mm.group(1), mm.group(2).strip())
    return txt, d
def Q(s):
    s = s.strip()
    if '/' in s: a, b = s.split('/'); return Fr(a.strip()) / Fr(b.strip())
    return Fr(s)
_, LC = lean_defs(LF_CONSTS)
lit = {n: Q(LC[n]) for n in ('J0', 'J1', 'J2', 'J4', 's0', 's1', 's2', 's4', 'kappaJ', 'c1W')}
lean_absent = [n for n in ('J3', 's3') if n not in LC]
ttxt, LT = lean_defs(LF_TABLE)
twoC = Q(LT['twoC'])
a15 = ttxt.split('def steps : List Step := [', 2)[1].split(']', 1)[0]                     # first table = A15 (alpha1 = 1.5e-4)
assert Q(LT['alpha1']) == Fr('1.5e-4')
Dl = [Q(x) for x in re.findall(r'D := ([0-9.e-]+)', a15)]; L0l = [Q(x) for x in re.findall(r'L0 := ([0-9.e-]+)', a15)]
tailblk = ttxt.split('def tail : Tail where', 1)[1].split('\n\n', 1)[0]
tget = lambda f: Q(re.search(rf'^\s*{f} := ([0-9.e-]+)\s*$', tailblk, re.M).group(1))
NT, rhoT, LFT = tget('N'), tget('rho'), tget('LF')
astarT = Q(LT['an_astar'])
assert len(Dl) == NK and len(L0l) == NK
for k, st in enumerate(rt['steps']): assert Dl[k] == Fr(st['D']), ('Lean D_k = verifier double', k)
eis = open(LF_EIS, encoding='utf-8').read()
MU1 = Q(re.search(r'MU1 := ([0-9.e-]+)', eis).group(1)); MU2 = Q(re.search(r'MU2 := ([0-9.e-]+)', eis).group(1))
dtxt, LD = lean_defs(LF_DEFS); muQ, epsIQ = Q(LD['muQ']), Q(LD['epsIQ'])
assert muQ == FD(K.MU) and epsIQ == FD(K.EPSI) and MU1 == FD(K.MU1) and MU2 == FD(K.MU2) and lit['c1W'] == FD(K.C1W)

# ------------------------------------------------------------------ outward decimals
def _dec(x, sig, up):
    if x == 0: return '0', Fr(0)
    e = math.floor(math.log10(abs(float(x))))
    while Fr(10) ** e > abs(x): e -= 1
    while Fr(10) ** (e + 1) <= abs(x): e += 1
    kexp = sig - 1 - e; sc = Fr(10) ** kexp; y = x * sc
    n = -((-y.numerator) // y.denominator) if up else y.numerator // y.denominator       # ceil / floor
    v = Fr(n) / sc; sgn = '-' if n < 0 else ''; d = str(abs(n)).rstrip('0') or '0'
    ex = len(str(abs(n))) - 1 - kexp
    s = f'{sgn}{d[0]}' + (('.' + d[1:]) if len(d) > 1 else '') + f'e{ex}'
    assert Fr(s) == v and ((v >= x) if up else (v <= x))
    return s, v
def lit_up(x, sig=10): return _dec(x, sig, True)
def lit_dn(x, sig=17): return _dec(x, sig, False)
def tag(key, raw, s, d, kind='c'):
    return f'@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key={key} raw={raw!r} lit={s} dir={d} kind={kind}'
def frs(x): return f'{x.numerator}/{x.denominator}'
def fl(x): return float(x)

# ------------------------------------------------------------------ 6. exports
TH, DL = 0.05, 0.2
cells = []; phi_float_vs_exact = []
for k, st in enumerate(rt['steps']):
    r, p = rates[k], phis[k]
    a_ev = max(Fr(str(st['alpha_up'])), Fr(st['alpha_up']))               # decimal (what unc.Phi evaluated) and exact double (the B&B cell)
    ph_ex, lks, _ = phi_exact(a_ev, DL, TH, p['kappa'])
    ph_dec, _, _ = phi_exact(Fr(str(st['alpha_up'])), DL, TH, p['kappa'])
    assert Fr(p['Phi']) >= ph_dec, ('verifier float Phi >= exact Phi at the decimal alpha it evaluated', k)
    phi_float_vs_exact.append(dict(k=k, float_over_exact_at_decimal=fl(Fr(p['Phi']) / ph_dec) - 1, float_over_exact_at_double=fl(Fr(p['Phi']) / ph_ex) - 1))
    r1s, r1v = lit_up(Fr(r['U'])); phs, phv = lit_up(ph_ex); aus, auv = lit_dn(Fr(st['alpha_up'])); his, hiv = lit_dn(Fr(st['Ly_hi']))
    cells.append(dict(k=k, D=st['D'], tau_end=st['tau'], alpha_up=st['alpha_up'], Ly_hi=st['Ly_hi'], Ly_lo_march=st['Ly_lo'],
                      r1=r['U'], r1_lb=r['lb'], nleaf=r['nleaf'], qstar=r['qstar'], Phi=p['Phi'], Phi_exact=frs(ph_ex), Phi_exact_alpha=frs(a_ev),
                      kappa=p['kappa'], l_k={n_: frs(v_) for n_, v_ in lks.items()},
                      lit=dict(alpha_up=aus, Ly_hi=his, r1=r1s, Phi=phs, D=repr(st['D'])),
                      tags=[tag(f'cells.{k}.r1', r['U'], r1s, 'up'), tag(f'cells.{k}.Phi', p['Phi'], phs, 'up'),
                            tag(f'cells.{k}.alpha_up', st['alpha_up'], aus, 'down', 'b'), tag(f'cells.{k}.Ly_hi', st['Ly_hi'], his, 'down', 'b')]))
    cells[-1]['_v'] = dict(r1=r1v, Phi=phv, au=auv, hi=hiv)
# tail anchor
a_ev = max(Fr(str(tl['a_star'])), Fr(tl['a_star']), astarT)
phst_ex, lst, _ = phi_exact(a_ev, tr['delta'], TH, tp['kappa'])
_pd, _, _ = phi_exact(Fr(str(tl['a_star'])), tr['delta'], TH, tp['kappa']); assert Fr(tp['Phi']) >= _pd
phi_float_vs_exact.append(dict(k='tail', float_over_exact_at_decimal=fl(Fr(tp['Phi']) / _pd) - 1, float_over_exact_at_max_alpha=fl(Fr(tp['Phi']) / phst_ex) - 1))
r1ts, r1tv = lit_up(Fr(tr['U'])); assert r1tv <= 0
phts, phtv = lit_up(phst_ex); asts, astv = lit_dn(Fr(tl['a_star'])); Llos, Llov = lit_dn(Fr(tr['Ly_lo'])); Lhis, Lhiv = lit_dn(Fr(tr['Ly_hi']))
tail = dict(a_star=tl['a_star'], L_star=tl['L_star'], anchor_Ly_lo=tr['Ly_lo'], anchor_Ly_hi=tr['Ly_hi'], r1_star=tr['U'], r1_star_lb=tr['lb'], nleaf=tr['nleaf'],
            qstar=tr['qstar'], delta_t=tr['delta'], theta=tr['theta'], Phi_star=tp['Phi'], Phi_star_exact=frs(phst_ex), Phi_star_exact_alpha=frs(a_ev), kappa=tp['kappa'],
            l_k={n_: frs(v_) for n_, v_ in lst.items()}, rho=tl['rho'], sqrt_LF=tl['sqrt_LF'], F0=tl['floor_terms']['F0'],
            note_anchor_from_lyap0='HJWCert states the anchor from lyap 0: the B&B shell is at Ly in [L*, (1+eta)L*]; validity for every Ly <= anchor_Ly_hi follows from '
                                   'tail_cert mode s (H/s^2 nondecreasing, NEG/s^2 constant), as for the march cells.',
            lit=dict(r1_star=r1ts, Phi_star=phts, a_star=asts, anchor_Ly_hi=Lhis),
            tags=[tag('tail.r1_star', tr['U'], r1ts, 'up'), tag('tail.Phi_star', tp['Phi'], phts, 'up'), tag('tail.a_star', tl['a_star'], asts, 'down', 'b'),
                  tag('tail.anchor_Ly_hi', tr['Ly_hi'], Lhis, 'down', 'b')])
# option U
a_evU = max(Fr(str(aU)), Fr(aU)); phU_ex, lU, _ = phi_exact(a_evU, DL, TH, kapU)
_pd, _, _ = phi_exact(Fr(str(aU)), DL, TH, kapU); assert Fr(phU) >= _pd
phi_float_vs_exact.append(dict(k='optionU', float_over_exact_at_decimal=fl(Fr(phU) / _pd) - 1, float_over_exact_at_double=fl(Fr(phU) / phU_ex) - 1))
r1Us, r1Uv = lit_up(Fr(r1U)); phUs, phUv = lit_up(phU_ex); aUs, aUv = lit_dn(Fr(aU)); LUs, LUv = lit_dn(Fr(LU))
optU = dict(alpha_up=aU, Ly_hi=LU, r1=r1U, r1_lb=rowU['lb'], nleaf=rowU['nleaf'], qstar=rowU['qstar'], delta=DL, theta=TH, Phi=phU, Phi_exact=frs(phU_ex),
            Phi_exact_alpha=frs(a_evU), kappa=list(kapU), l_k={n_: frs(v_) for n_, v_ in lU.items()},
            equals_gate_prototype=dict(r1=r1U == gU['r1'], Phi=phU == gU['Phi'], nleaf=rowU['nleaf'] == gU['nleaf']),
            lit=dict(alpha_up=aUs, Ly_hi=LUs, r1=r1Us, Phi=phUs),
            tags=[tag('optionU.r1', r1U, r1Us, 'up'), tag('optionU.Phi', phU, phUs, 'up'), tag('optionU.alpha_up', aU, aUs, 'down', 'b'), tag('optionU.Ly_hi', LU, LUs, 'down', 'b')])
log(f'exports: 10 cells (r1 {cells[0]["lit"]["r1"]} .. {cells[-1]["lit"]["r1"]}), tail r1*={r1ts}, Phi*={phts}; option U r1={r1Us} Phi={phUs}')

# ------------------------------------------------------------------ 7. Lean-shaped arithmetic (exact rationals, literals as Lean states them)
th = Fr(1, 20); Cp = twoC / 2
n = {0: muQ * MU1, 2: muQ / 2 + muQ * epsIQ * MU2, 4: muQ * epsIQ / 2}
lam = Fr(math.sqrt(float(n[0] / n[2]))).limit_denominator(10 ** 6)       # any lam > 0 is valid (AM-GM); rational for Lean
F0 = Fr(tl['floor_terms']['F0'])                                          # verifier double (exact)
Xs = phtv * LFT / NT + F0
def need(m, Xc_, Xs_):
    if m != 1: return Xc_ / (th * n[m]), Xs_ / (th * n[m])
    I0c, I0s, I2c, I2s = Xc_ / (th * n[0]), Xs_ / (th * n[0]), Xc_ / (th * n[2]), Xs_ / (th * n[2])
    return lit['c1W'] * I0c + (lam * I0c + I2c / lam) / 2, lit['c1W'] * I0s + (lam * I0s + I2s / lam) / 2
Jm = {0: lit['J0'], 1: lit['J1'], 2: lit['J2'], 4: lit['J4']}; Sm = {0: lit['s0'], 1: lit['s1'], 2: lit['s2'], 4: lit['s4']}
L0n = L0l + [NT]
# Lambda <= Lbar + 2C' on step k, Lbar <= max(L0_k, L0_{k+1}) : must be <= hi_k (per-cell) / <= LU (option U)
hi_cover = [max(L0n[k], L0n[k + 1]) + twoC <= cells[k]['_v']['hi'] for k in range(NK)]
U_cover = max(L0n) + twoC <= LUv
assert all(hi_cover) and U_cover
Pk = [(max(c['_v']['r1'], Fr(0)) * c['_v']['hi'] + c['_v']['Phi']) * Dl[c['k']] for c in cells]
tau_march = sum(Dl, Fr(0))
hi_max = max(c['_v']['hi'] for c in cells)
tailpart = phtv / rhoT + Cp
routes = {
    'U_L1 (option U, Lambda(t0) <= max(LU, N) + 2C\')': (max(LUv, NT) + twoC) / 2 + tau_march * (max(r1Uv, Fr(0)) * LUv + phUv) + tailpart,
    'U_L2 (option U, Lambda(t0) <= N + 2C\')': (NT + twoC) / 2 + tau_march * (max(r1Uv, Fr(0)) * LUv + phUv) + tailpart,
    'cells_L1 (per-cell fallback, Lambda(t0) <= max(hi_max, N) + 2C\')': (max(hi_max, NT) + twoC) / 2 + sum(Pk, Fr(0)) + tailpart,
}
arith = dict(theta=frs(th), n={str(k_): frs(v_) for k_, v_ in n.items()}, lam_V1=frs(lam), F0=frs(F0), Xs=frs(Xs), Xs_float_up=fl(Xs),
             stored_unc_X_slope=u['X_slope'], stored_unc_X_const=u['X_const'], tau_march=frs(tau_march), hi_cover_per_cell=hi_cover, hi_cover_optionU=U_cover,
             lean_literals={k_: str(v_) for k_, v_ in LC.items() if k_ in lit}, lean_absent=lean_absent,
             lean_table=dict(twoC=LT['twoC'], N=str(NT), rho=str(rhoT), LF=str(LFT), an_astar=LT['an_astar']), routes={})
for nm, Xc_ in routes.items():
    r_ = dict(Xc=frs(Xc_), Xc_float=fl(Xc_))
    for m_ in (0, 1, 2, 4):
        cn, sl = need(m_, Xc_, Xs)
        lc = Jm[m_] * (1 + lit['kappaJ'])
        assert sl < Sm[m_], ('slope', nm, m_)
        r_[f'm{m_}'] = dict(need_const=fl(cn), lit_const=fl(lc), room_const=fl(lc / cn), need_slope=fl(sl), lit_slope=fl(Sm[m_]), room_slope=fl(Sm[m_] / sl),
                            const_holds=bool(cn < lc), slope_holds=bool(sl < Sm[m_]), const_holds_without_kappaJ=bool(cn < Jm[m_]))
    arith['routes'][nm] = r_
    log(f'{nm}: X\'={fl(Xc_):.6e}  ' + '  '.join(f'm{m_} const x{r_[f"m{m_}"]["room_const"]:.5f} slope x{r_[f"m{m_}"]["room_slope"]:.7f}' for m_ in (0, 1, 2, 4)))
assert all(arith['routes'][k_][f'm{m_}']['const_holds'] for k_ in list(routes)[:1] + list(routes)[2:] for m_ in (0, 1, 2, 4)), 'option U_L1 / cells_L1 must hold'
log(f'slope X_s = Phi* LF/N + F0 = {fl(Xs)!r} (stored unc X_slope {u["X_slope"]!r})')

# ------------------------------------------------------------------ records
for c in cells: c.pop('_v')
inputs = {}
for p_ in [MAN, RT, TCLOG, os.path.join(V, 'tail_cert.py'), LF_CONSTS, LF_TABLE, LF_EIS, LF_DEFS, f'{GATE}/unc_uniform.json', f'{GATE}/unc_cells.json',
           os.path.abspath(__file__), os.path.join(HERE, 'tools', 'pins.py')] + list(rt['args']['inputs']):
    inputs[p_] = sha(p_)
mods = sorted({os.path.abspath(mm.__file__) for mm in list(sys.modules.values()) if getattr(mm, '__file__', None) and os.path.abspath(mm.__file__).startswith('/home/claude/')})
for p_ in mods: inputs.setdefault(p_, sha(p_))
for p_ in inputs:
    if p_ not in pin_status: pin_status[p_] = ('pinned (manifest v39)' if p_ in P and inputs[p_] in P[p_] else 'NOT pinned')
    if p_ in P: assert inputs[p_] in P[p_], ('pinned path changed', p_)
import subprocess
lean_git = subprocess.run(['git', '-C', '/mnt/c/Users/micahw/hairclip', 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
lean_dirty = subprocess.run(['git', '-C', '/mnt/c/Users/micahw/hairclip', 'status', '--porcelain', '--', LF_CONSTS, LF_TABLE, LF_EIS, LF_DEFS], capture_output=True, text=True).stdout.strip()
res = dict(stage='step3nl_v4c_hjw', status='certified export (not pinned yet)', decision='option U primary; per-cell export = fallback',
           reproduces_stored_unc=same, unc=u, theta=TH, delta=DL,
           cells=cells, tail=tail, optionU=optU, tail_cert_mode_s=dict(pinned_log=dict(H=list(Hs), L=list(Ls_), NEG=list(Ns), sha256=sha(TCLOG), pinned=False), rerun=tc_rerun),
           hjw_arith=arith,
           phi_float_vs_exact=dict(note='unc.Phi evaluates at the DECIMAL str(alpha_up); the B&B cell uses the double (larger by <=1 ulp). Exported Phi literals are '
                                        'outward roundings of the EXACT value at max(decimal, double, Lean literal); the verifier float covers the decimal point only.',
                                   rows=phi_float_vs_exact),
           args=dict(argv=sys.argv, env={k_: os.environ.get(k_) for k_ in sorted(env)}, python=sys.version.split()[0], inputs=inputs, pin_status=pin_status,
                     lean_repo_head=lean_git, lean_files_uncommitted_changes=lean_dirty or None))
txt = json.dumps(res, indent=1, sort_keys=True)
open(os.path.join(OUT, 'hjw_export.json'), 'w').write(txt + '\n')
open(os.path.join(OUT, 'hjw_stage.log'), 'w').write('\n'.join(logl) + '\n')
timing['total_s'] = round(time.time() - T0, 1)
json.dump(timing, open(os.path.join(OUT, 'timing.json'), 'w'), indent=1)
print('done', timing)
