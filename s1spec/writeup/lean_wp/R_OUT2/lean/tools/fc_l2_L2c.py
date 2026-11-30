#!/usr/bin/env python3
"""fc_l2_L2c.py (R_OUT2): adapted copy of WP23b_R2/tools/fc_l2_L2b.py for d1_export_L2c (ROUTE_OUT2: outer 4^p, combined T5):
FC-C adds the T5comb shape; FC-I changed outer comps dominate the L2b comps entrywise (4^p only adds); FC-J exact-rational recomputation of the
outer level-2 kappa from the Lean literals (NumD1L2 fields, tree nodes, d1_export sup_rho) with the exact parameters <= SA/Consts.lean kap2k,
and reserve <= 1/4 (pre-check for fork D3; Fraction arithmetic, no floats).

fc_l2_L2b.py (WP23b_R2): adapted copy of WP23b_S/tools/fc_l2.py for d1_export_L2b (review R_L2S R-2): F3 Yz2 with the
side-b term K_g g^2 (w_b, w_b'), FC-F halves H3/H4 with w_b, w_b' (Lean PW2Spec wB/wB1 formulas vs l2tree_L2b halves()), FC-G F3 comps
literals present in the Lean Yz2/wBz/wB1z text, FC-H Lean wBz/wB1z literals >= exact WsS, WsO - WsS.

WP23b_S fidelity checks (sanity, not certificates) of the level-2 statement layer.

FC-A  NumD1L2Comps.lean lists parsed back == export comps (verbatim), sha256(canon{function, comps}) == comps_sha256 (all 67).
FC-B  each NumD1L2 field statement carries the export literal and cert tag (s1spec/ prefix) of its field.
FC-C  sanity of the predicate SHAPES: the Lean field function (Lean basis text parsed back to sympy, weights as in NumD1Basis) evaluated in
      floats at 2001 points t in [0,1] is <= lit and its max is >= 0.9 raw (cells overestimate a little); F3 Yz2 likewise.
FC-D  src2 / Asm2Stmt / PW2Spec literals == export / tree nodes (Ghat, YC extras, Phi-class sups, C_eta, W33, footw, Gh22, deltas).
FC-E  Kphi consistency with the tree: Phi.d * Kphi == sum of the Phi-handled class costs + S33 part (d1_tree_L2_v4 parts), rel < 1e-9.
FC-F  the six halves: Lean halfY2/halfY3/halfU formulas (as written in PW2Spec.lean, parsed constants) vs l2tree.halves() formulas at
      sample (chi, q): H1, H2, H3, H4 equal; H5, H6 with c*mu/2 vs the chain's (YC_O[k] + 1)/2 (rel difference printed; chain weights
      from weights_t2.Reg('O').level).
Run: cd .../WP23b_S && (ulimit -v 800000; PYTHONHASHSEED=0 nice -n 19 python3 -B tools/fc_l2.py)
"""
import os, sys, json, re, hashlib, math
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
import sympy as sp
EXP = '/home/claude/s1spec/step3nl_v4c_d1export_L2c/out/d1_export_L2c.json'
TREE = '/home/claude/s1spec/step3nl_v4c_d1export_L2c/out/d1_tree_L2c_v6.json'
OLDX = '/home/claude/s1spec/step3nl_v4c_d1export_L2b/out/d1_export_L2b.json'
EXP01 = '/home/claude/s1spec/step3nl_v4c_d1export/out/d1_export.json'
CONSTS = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA/Consts.lean'
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
E = json.load(open(EXP)); F = E['fields']; TR = json.load(open(TREE))['tree']
res = []; fails = []
def chk(name, ok, info=''):
    res.append((name, bool(ok), info))
    if not ok: fails.append(name)
def canon(o): return json.dumps(o, sort_keys=True, separators=(',', ':'))
def cname(k): return 'c_' + re.sub(r'[^A-Za-z0-9]+', '_', k).strip('_')
# FC-A
comps_src = open(H + 'NumD1L2Comps.lean').read()
for k, v in F.items():
    chk('FC-A sha ' + k, hashlib.sha256(canon(dict(function=v['function'], comps=v['comps'])).encode()).hexdigest() == v['comps_sha256'])
    if v['comps'] and not k.startswith('F3'):
        m = re.search(r'def %s : Comps := \[(.*)\]\n' % re.escape(cname(k)), comps_src)
        lst = [[int(a), int(b), c] for a, b, c in re.findall(r'\((\d+), (\d+), ([0-9.e+\-]+)\)', m.group(1))]
        chk('FC-A list ' + k, lst == [[c[0], c[1], c[2]] for c in v['comps']])
# FC-B
num_src = open(H + 'NumD1L2.lean').read()
for k, v in F.items():
    tag = v['cert_tag'].replace('@cert file=step3nl_v4c_d1export_L2c/', '@cert file=s1spec/step3nl_v4c_d1export_L2c/', 1)
    fld = v['lean_field'].split('.')[1]
    m = re.search(r'  /-- `%s`:.*?\n  (@cert[^\n]*) -/\n  %s : ([^\n]*)\n' % (re.escape(k), re.escape(fld)), num_src, re.S)
    chk('FC-B ' + k, m is not None and m.group(1) == tag and m.group(2).rstrip().endswith(v['lit']), '' if m else 'not found')
# FC-C: parse the Lean basis back
bas_src = open(H + 'NumD1L2Basis.lean').read()
t, Ls = sp.symbols('t Ls')
def lean2sp(txt):
    txt = txt.replace('Real.log 2', 'Ls').replace('^', '**')
    return sp.sympify(txt, locals={'t': t, 'Ls': Ls})
BAS = {}
for nm, m, q, body in re.findall(r'def (BR|BR3|BO|BOE|BO3)_(\d)_(\d) \(t : ℝ\) : ℝ :=\n((?:    .*\n)+)', bas_src):
    BAS[(nm, int(m), int(q))] = sp.lambdify(t, lean2sp(body.strip().replace('\n', ' ')).subs(Ls, sp.log(2)), 'math')
AUXF = {}
for nm, body in re.findall(r'def (auxE1|auxTh2) \(t : ℝ\) : ℝ :=\n((?:    .*\n)+)', bas_src):
    AUXF[nm] = sp.lambdify(t, lean2sp(body.strip().replace('\n', ' ')).subs(Ls, sp.log(2)), 'math')
chk('FC-C basis parsed', len(BAS) == 8 + 2 + 8 + 3 + 2 and len(AUXF) == 2, str(len(BAS)))
L2 = math.log(2); YS = 2.2490776515
S = lambda x: x**3*(10 - 15*x + 6*x*x); S1 = lambda x: 30*x*x*(1 - x)**2; S2 = lambda x: 60*x*(1 - x)*(1 - 2*x)
yR = lambda x: 14*2**x; yO = lambda x: 350*2**x; eo = lambda y: y**-4*28/y; W = lambda x: (1 + x*x)**-2
conv = lambda y, M: y**(2*M - 1)/W(y + YS)
rhoR = sp.lambdify(t, sp.diff(sp.expand(S(t)**2), t, 2)/sp.log(2)**2 - 10*sp.diff(sp.expand(S(t)**2), t)/sp.log(2), 'math')
dS2 = lambda x: 2*S(x)*S1(x)
def prof(fam, l, x): return sum(float(c[2])*abs(BAS[(fam, c[0], c[1])](x)) for c in l)
TS = [i/2000 for i in range(2001)]
def fam_of(k):
    fam = 'R' if k.startswith('F2') else 'O'
    if 'young' in k or 'topY' in k or 'Theta' in k: return fam + '3'
    if k.endswith('/K') or 'Kprime' in k: return fam + 'E'
    return fam
NB = {'R': 'BR', 'R3': 'BR3', 'O': 'BO', 'OE': 'BOE', 'O3': 'BO3'}
chiA = lambda x: math.cos(math.pi/2*S(x))**2; chiB = lambda x: math.sin(math.pi/2*S(x))**2; qZ = lambda x: math.pi*abs(S1(x))/math.log(7/5)
c3 = {r[0]: [float(z) for z in r[1:]] for r in F['F3/zone_250_350/2/Ycoef_sup']['comps']}
KGf, WSf, DWf = c3['g']
def wBz(x): return WSf if x <= 0.8 else WSf + DWf*(5*x - 4)
def wB1z(x): return 0.0 if x <= 0.8 else 5*DWf/math.log(7/5)
def Yz2(x):
    v = KGf*((5*math.sqrt(chiB(x)) + qZ(x))*wBz(x) + math.sqrt(chiB(x))*wB1z(x))**2
    for s_, ch in (('a', chiA), ('b', chiB)):
        A_, Af, B_, Bf, C_, Cf = c3[s_]
        v += (A_ + Af/L2)*ch(x) + (B_ + Bf/L2)*math.sqrt(ch(x))*qZ(x) + (C_ + Cf/L2)*qZ(x)**2
    return v
for k, v in F.items():
    p = k.split('/'); lit = float(v['lit']); raw = float(v['raw']); fn = None
    if p[0] == 'F2' and p[1] == 'ramp':
        fam = NB[fam_of(k)]; l = v['comps']
        if p[3] == 'q':
            ex = v['extra_coefs'] if isinstance(v['extra_coefs'], dict) else eval(v['extra_coefs']); G_, Y_ = float(ex['Ghat']), float(ex['YC']); M = int(p[-1])
            fn = lambda x: (prof(fam, l, x)*eo(yR(x)) + G_*eo(yR(x))*S(x)**2 + Y_*eo(yR(x))*abs(rhoR(x))/2)*conv(yR(x), M)
        elif p[-1] in ('sup_w', 'sup_dw'): fn = lambda x: prof(fam, l, x)
        elif 'young' in p or p[3] == 'topY':
            M = int(p[-1]); fn = lambda x: (prof(fam, l, x)/(10 - 15*x + 6*x*x))**2*eo(yR(x))*conv(yR(x), M)
        else:
            M = int(p[-1]); fn = lambda x: prof(fam, l, x)*eo(yR(x))*conv(yR(x), M)
    elif k.startswith('F2/infl_tab'): M = int(p[3]); fn = lambda x: abs(dS2(x)/L2*28/yR(x))*conv(yR(x), M)
    elif k == 'F2/C_eta': fn = lambda x: abs(-5*S(x)*S1(x)/L2 + S1(x)**2/L2**2 + S(x)*S2(x)/L2**2)
    elif p[0] == 'F3': fn = Yz2
    elif k == 'F4/HS': fn = lambda x: eo(yO(x))*(2*900*x**4*(1 - x)/((1 + 3*x + 6*x*x)*L2**2) - 2*S2(x)/L2**2 + 10*S1(x)/L2)**2
    elif k == 'F4/outer/sup_e1': fn = lambda x: eo(yO(x))*abs(AUXF['auxE1'](x))
    elif k == 'F4/outer/sup_e2_over_theta': fn = lambda x: eo(yO(x))*(1 - x)**5
    elif k == 'F4/outer/sup_thetaQ': fn = lambda x: eo(yO(x))*x**4/(1 + 3*x + 6*x*x)**2
    elif k == 'F4/outer/sup_theta_pp': fn = lambda x: eo(yO(x))*abs(AUXF['auxTh2'](x))
    elif k == 'F4/outer/2/T5comb': fn = lambda x: eo(yO(x))*(x**4/(1 + 3*x + 6*x*x)**2/(4*(93/10**7)*(16/25)) + abs(AUXF['auxTh2'](x))/2)
    elif p[0] == 'F4':
        fam = NB[fam_of(k)]; l = v['comps']
        if fam == 'BO3': fn = lambda x: (prof(fam, l, x)/(1 + 3*x + 6*x*x))**2*eo(yO(x))
        elif fam == 'BOE': fn = lambda x: prof(fam, l, x)
        else: fn = lambda x: prof(fam, l, x)*eo(yO(x))
    if fn is None: continue
    mx = max(fn(x) for x in TS)
    chk('FC-C ' + k, mx <= lit*(1 + 1e-12) and mx >= 0.9*raw, 'max %.12g raw %.12g lit %.12g ratio %.6f' % (mx, raw, lit, mx/raw))
# FC-D
a2 = open(H + 'Asm2Stmt.lean').read(); sp2 = open(H + 'PW2Spec.lean').read()
nd = TR['nodes']
def lit_of(k): return F[k]['lit']
for k in ('F2/ramp/2/q/0/0', 'F2/ramp/2/q/1/1', 'F2/ramp/2/q/2/1'):
    ex = F[k]['extra_coefs'] if isinstance(F[k]['extra_coefs'], dict) else eval(F[k]['extra_coefs']); chk('FC-D extras ' + k, ex['Ghat'] in a2 and (ex['YC'] == '0' or ex['YC'] in a2))
for k in ('F2/ramp/2/cls222/sup_w', 'F2/ramp/2/top222/sup_w', 'F2/ramp/2/cls223a1/sup_dw', 'F2/ramp/2/cls223b0/sup_dw',
          'F2/ramp/2/top223a1/sup_dw', 'F2/ramp/2/top223b0/sup_dw', 'F2/C_eta'):
    chk('FC-D Kphi lit ' + k, a2.count(lit_of(k)) >= 1 and (k == 'F2/C_eta' or sp2.count(lit_of(k)) >= 1))
for nm, key in (('Gh22', 'w/2/Ghat_core/2'), ('W33', 'w/2/W33'), ('footw2', 'w/2/footw')):
    m = re.search(r'def %s : ℝ := ([0-9.e+\-]+)' % nm, a2); chk('FC-D node ' + nm, m and Fr(m.group(1)) == Fr(nd[key]['lit']), m.group(1) if m else '')
chk('FC-D deltas', TR['parts']['deltas']['top'].startswith('[0.3236') and TR['parts']['deltas']['5'].startswith('[0.0019')
    and 'def deltaTop : ℝ := 0.3236' in a2 and 'def delta24 : ℝ := 0.0019' in a2)
chk('FC-D Ceta in S33Spec', ('Asm2.W33 * %s / 3' % lit_of('F2/C_eta')) in sp2)
# FC-E
lits = {k: Fr(lit_of(k)) for k in ('F2/ramp/2/cls222/sup_w', 'F2/ramp/2/top222/sup_w', 'F2/ramp/2/cls223a1/sup_dw', 'F2/ramp/2/cls223b0/sup_dw',
                                   'F2/ramp/2/top223a1/sup_dw', 'F2/ramp/2/top223b0/sup_dw', 'F2/C_eta')}
Kphi = (lits['F2/ramp/2/cls222/sup_w'] + lits['F2/ramp/2/top222/sup_w'] + (lits['F2/ramp/2/cls223a1/sup_dw'] + lits['F2/ramp/2/cls223b0/sup_dw']
        + lits['F2/ramp/2/top223a1/sup_dw'] + lits['F2/ramp/2/top223b0/sup_dw'])/3 + Fr(nd['w/2/W33']['lit'])*lits['F2/C_eta']/3)
costs = sum(c['cost'] for c in TR['parts']['classes'] if c['handler'] in ('phi', 'ibp223')) + TR['parts']['S33']
rel = abs(float(Kphi)*TR['parts']['Phi'] - costs)/costs
chk('FC-E Kphi*Phi = phi costs + S33', rel < 1e-9, 'Kphi %.15g  Phi %.6e  rel %.2e' % (float(Kphi), TR['parts']['Phi'], rel))
# FC-F halves
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); cwd = os.getcwd()
_so = sys.stdout; sys.stdout = open(os.devnull, 'w')
try:
    import arlib as L; from arlib import WX; import weights_t2 as WT
finally:
    sys.stdout.close(); sys.stdout = _so
os.chdir(cwd)
T = WX.build_tables(); RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000'); RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
dO = RO.level(T, 2); dS = RS.level(T, 2)
MU = {k: Fr(v) for k, v in TR['model']['mu_O_plateau'].items()}
mu_src = {nm: Fr(a)/Fr(b) for nm, a, b in re.findall(r'def (muL4_2|muL4_3|muS33g|muHs2|muHs3) : ℝ := (\d+) / (\d+)', sp2)}
chk('FC-F mu literals', mu_src == {'muL4_2': MU['L4/2'], 'muL4_3': MU['L4/3'], 'muS33g': MU['S33/g'], 'muHs2': MU['S33/hs2'], 'muHs3': MU['S33/hs3']})
f = lambda x: float(x.mid())
Z1 = 1.166; M1S = 0.61; KAP = 5; aO = (1 + 0.25)**-2
W2S, W3S, WsS = f(dS['L4'][2]), f(dS['L4'][3]), f(dS['S33']); WsO = f(dO['S33'])
# FC-H: the Lean F3 literals wS, dW bound the exact (arb) WsS, WsO - WsS from above
chk('FC-H wS literal >= WsS', float(F['F3/zone_250_350/2/Ycoef_sup']['comps'][2][2]) >= float(dS['S33'].upper()), 'wS %s vs WsS %s' % (F['F3/zone_250_350/2/Ycoef_sup']['comps'][2][2], dS['S33'].str(20)))
chk('FC-H dW literal >= WsO - WsS', float(F['F3/zone_250_350/2/Ycoef_sup']['comps'][2][3]) >= float((dO['S33'] - dS['S33']).upper()), 'dW %s vs %s' % (F['F3/zone_250_350/2/Ycoef_sup']['comps'][2][3], (dO['S33'] - dS['S33']).str(20)))
# FC-G: F3 comps literals verbatim in the Lean text of Yz2 / wBz / wB1z
i0 = num_src.find('def wBz'); i1 = num_src.find('\n\n', num_src.find('def Yz2'))
yzt = num_src[i0:i1] if i0 >= 0 and i1 > i0 else ''
for row in F['F3/zone_250_350/2/Ycoef_sup']['comps']:
    for z in row[1:]:
        chk('FC-G F3 literal %s %s in Lean' % (row[0], z), z == '0' or z in yzt)
chk('FC-G Yz2 has Kg g^2 term', ('+ %s * gZ2 t ^ 2' % F['F3/zone_250_350/2/Ycoef_sup']['comps'][2][1]) in yzt)
YO2, YO3 = f(dO['YC'][2]), f(dO['YC'][3])
cHs3 = WsO/6*3*Z1; cHs2 = WsO/6*5*Z1; dlF = aO/100/WsO**2
for frag in ('def wB (s : ℝ) : ℝ := if PW1.tz s ≤ 4 / 5 then WsS else WsS + (WsO - WsS) * (5 * PW1.tz s - 4)',
             'def wB1 (s : ℝ) : ℝ := if PW1.tz s ≤ 4 / 5 then 0 else 5 * (WsO - WsS) / PW1.l75',
             '+ Z1 / 4 * muS33g * ((5 * √(PW1.chi2 s) + qB s) * wB s + √(PW1.chi2 s) * wB1 s) ^ 2',
             'def halfU (s : ℝ) : ℝ := dlF * PW1.chi2 s * wB s ^ 2'):
    chk('FC-F PW2Spec text: ' + frag[:40], frag in sp2)
LW = [(WsS, 0.0), (WsS + (WsO - WsS)*0.4, 5*(WsO - WsS)/math.log(7/5)), (WsO, 5*(WsO - WsS)/math.log(7/5))]
for (chi, q), (wb, wb1) in [(cq, ww) for cq in ((0.25, 3.0), (0.9, 0.3), (0.01, 7.0), (1.0, 0.0)) for ww in LW]:
    sc = math.sqrt(chi); mr = M1S/Z1
    # Lean (PW2Spec)
    L_Y2 = Z1/2*float(MU['L4/2'])*chi*W2S**2 + cHs2/2*float(MU['S33/hs2'])*(sc + q/5)**2*mr**2
    L_Y3 = Z1/2*float(MU['L4/3'])*chi*W3S**2 + Z1/4*float(MU['S33/g'])*((5*sc + q)*wb + sc*wb1)**2 + cHs3/2*float(MU['S33/hs3'])*chi*mr**2
    L_U = dlF*chi*wb**2
    # chain l2tree.halves()
    C_Y2 = Z1/2*float(MU['L4/2'])*chi*W2S**2 + (YO2 + 1)/2*(sc + q/KAP)**2*mr*mr
    C_Y3 = Z1/2*float(MU['L4/3'])*chi*W3S**2 + Z1/4*float(MU['S33/g'])*((KAP*sc + q)*wb + sc*wb1)**2 + (YO3 + 1)/2*chi*mr*mr
    C_U = (aO/100/WsO**2)*chi*wb**2
    for nm, a, b in (('Y2', L_Y2, C_Y2), ('Y3', L_Y3, C_Y3), ('U', L_U, C_U)):
        r = abs(a - b)/max(abs(b), 1e-300)
        chk('FC-F half%s chi=%g q=%g w=%.6g wp=%.6g' % (nm, chi, q, wb, wb1), r < 1e-12, 'Lean %.17g chain %.17g rel %.2e' % (a, b, r))
# FC-I: the five 4^p class comps dominate the L2b comps entrywise (same keys), the other F4 comps are equal
OF = json.load(open(OLDX))['fields']
for k in sorted(F):
    if not k.startswith('F4/outer/2/') or k == 'F4/outer/2/T5comb': continue
    a, b = {(c[0], c[1]): Fr(c[2]) for c in F[k]['comps']}, {(c[0], c[1]): Fr(c[2]) for c in OF[k]['comps']}
    ch_ = k.split('/')[3] in ('cls02', 'cls12', 'cls22', 'cls23', 'cls222')
    chk('FC-I comps %s %s' % (k, 'dominate L2b' if ch_ else 'equal L2b'), set(a) == set(b) and (all(a[x] >= b[x] for x in a) and any(a[x] > b[x] for x in a) if ch_ else a == b))
# FC-J: exact-rational kappa_2 from the Lean literals and the exact parameters
lf = lambda k: Fr(F[k]['lit']); nd_ = lambda k: Fr(TR['nodes'][k]['lit'])
P_ = {k: Fr(v) for k, v in (('mu02', '131/20'), ('mu12', '463/100'), ('dl24', '423/10000'), ('mu', '131/1000'), ('dlT5', '93/10000000'))}
OS_ = TR['model']['outer_shares']; chk('FC-J params = tree model', all(Fr(OS_[a]) == P_[b] for a, b in (('mu02', 'mu02'), ('mu12', 'mu12'), ('delta_24', 'dl24'), ('chain_mu', 'mu'), ('chain_delta_T5', 'dlT5'))))
Z1q = Fr(1166, 1000); aOq = Fr(16, 25); rho = Fr(json.load(open(EXP01))['fields']['F4/outer/sup_rho']['lit'])
Kp = lf('F4/outer/2/cls223a1/Kprime') + lf('F4/outer/2/cls223b0/Kprime'); e1 = lf('F4/outer/sup_e1')
chainA = lf('F4/outer/2/cls23/K') + 2*Z1q*lf('F4/outer/2/cls222/K') + 2*Z1q*Kp/3
k0 = lf('F4/outer/2/cls02/sup_w')*P_['mu02']/2; k1 = lf('F4/outer/2/cls12/sup_w')*P_['mu12']/2
k2 = (lf('F4/outer/2/cls22/sup_w') + Z1q*lf('F4/outer/2/cls222/K')*e1 + Z1q*Kp/3*e1 + nd_('w/2/plateau_O')*rho + nd_('w/2/outer_foot_N2')
      + lf('F4/outer/2/cls02/sup_w')/(2*P_['mu02']) + lf('F4/outer/2/cls12/sup_w')/(2*P_['mu12']) + lf('F4/outer/2/cls24/sup_w2_over_Theta')/(4*P_['dl24']*aOq)
      + chainA*(P_['mu']/2*lf('F4/outer/2/T5comb') + lf('F4/outer/sup_e2_over_theta')/(2*P_['mu'])))
used = P_['dl24'] + chainA*P_['mu']*P_['dlT5']/2 + nd_('w/2/outer_foot_reserve')
csrc = open(CONSTS, encoding='utf-8').read()
SAL = [Fr(re.search(r'^def kap2%d : ℝ := ([0-9.eE+-]+)\s*$' % i, csrc, re.M).group(1)) for i in range(3)]
for i, kk in enumerate((k0, k1, k2)):
    chk('FC-J kappa_2%d (Lean literals, exact) <= SAlit' % i, kk <= SAL[i], 'k %.12e SAlit %s ratio %.9f' % (float(kk), SAL[i], float(kk/SAL[i])))
    chk('FC-J kappa_2%d (Lean literals) <= tree node' % i, kk <= nd_('outer/2/kappa/%d' % i) * (1 + Fr(1, 10**11)), 'node %s' % TR['nodes']['outer/2/kappa/%d' % i]['lit'])
chk('FC-J reserve (Lean literals) <= 1/4', used <= Fr(1, 4), 'used %.12f' % float(used))
out = dict(n=len(res), fails=fails, checks=[dict(name=n, ok=o, info=i) for n, o, i in res], export=EXP,
           export_sha256=hashlib.sha256(open(EXP, 'rb').read()).hexdigest())
os.makedirs('/home/claude/s1spec/writeup/lean_wp/R_OUT2/lean/out', exist_ok=True)
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/R_OUT2/lean/out/fc_l2_L2c.json', 'w'), indent=1)
for n, o, i in res:
    if not o or n.startswith(('FC-E', 'FC-F half', 'FC-C F3', 'FC-C F4/outer/2', 'FC-G', 'FC-H', 'FC-I', 'FC-J')): print(('PASS ' if o else 'FAIL ') + n, i)
print('%d checks, %d fail' % (len(res), len(fails)))
