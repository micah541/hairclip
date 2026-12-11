# independent check: DAG of gen_ghat_pe.py == export pipeline (u_export.py:197-262 with frozen g_ghat) at random input vectors
import sys, random, re
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c_uexport/tools/base')
src = open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/QH/tools/gen_ghat_pe.py').read()
src = src.split('# ------------------------------------------------------------------ literal inputs and exact evaluation')[0]
ns = {'__name__': 'genpe'}; exec(compile(src, 'gen_ghat_pe_head', 'exec'), ns)
NODES, OUTS, NAMES = ns['NODES'], ns['OUTS'], ns['NAMES']
from flint import fmpq, arb, ctx
import g_ghat as GG
from common import Q, A
ctx.prec = 200
lean = open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/NumUHair.lean', encoding='utf-8').read()
def litq(f): return Q(re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (f, f), lean).group(1))
base = [litq(n) for n in NAMES[:23]] + [Q(15,8)/Q('0.6931471803'), Q(15,8)/Q('0.4054651')]
T = GG.load_tables()
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
EPS = Q(1, 10); DFRAC = Q(2, 25)
def pipeline(xv):
    x = dict(zip(NAMES, xv))
    GG._SUP.clear()
    for k in range(9):
        GG._SUP[('a', k, M0q, GG.NCELL)] = A(x['Fa_%d_base' % k]); GG._SUP[('b', k, M0q, GG.NCELL)] = A(x['Fb_%d_base' % k])
    GG.ETAP = lambda: A(x['etap']); GG.CHIP = lambda: A(x['chip'])
    GamL = {0: arb(1), 1: A(x['G1_Theta_phi']), 2: A(x['G2_Theta_phi']), 3: A(x['G3_Theta_phi'])}
    kapL, kap2L = A(x['kap_Theta_phi']), A(x['kap2_Theta_phi'])
    L0f = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, kapL, kap2L)
    OFf = GG.outer_foot(L0f, M0q, M1q, kapL)
    yaddf = {j: {k: v_ for k, v_ in OFf[j]['yadd'].items()} for j in (1, 2)}
    LPf = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, kapL, kap2L, yadd=yaddf)
    # verbatim copy of u_export.level_YC (EXP:210-243)
    def level_YC(j, merge, eps):
        Lv = LPf[j]; At = Lv['At']; Ab = {k: d.get((), arb(0)) for k, d in At.items()}; n = j + 2
        YCb = GG.YC_base(T[j], j, Ab, GamL); amin = (1 + A(M0q) ** 2) ** -2; M1 = A(M1zq)
        add = {k: arb(0) for k in range(n + 1)}; top = {}
        def put(x_, y, wt):
            if x_ > y: x_, y = y, x_
            assert y <= n and not (x_ == n and y == n)
            if y == n:
                if merge: top.setdefault(x_, []).append(wt)
                else: add[x_] += wt * wt / (4 * A(DFRAC) * amin)
            elif x_ == y: add[x_] += wt
            else: add[x_] += wt / 2; add[y] += wt / 2
        for it in Lv['items']:
            if it[0] == 'P': put(it[1], it[2], it[3])
            elif it[0] == 'L4': put(3, it[1], 3 * M1 * it[2]); put(2, it[1], kapL * M1 * it[2])
            else:
                w = it[1]; put(3, 3, A(Q(3, 2)) * kapL * M1 * w); put(3, 4, A(Q(3, 2)) * M1 * w); put(2, 3, kapL * kapL / 2 * M1 * w); put(2, 4, kapL / 2 * M1 * w)
        for x_, ws in top.items():
            add[x_] += sum(ws, arb(0)) ** 2 / (4 * len(ws) * A(DFRAC) * (1 - A(eps)) * amin)
        fadd = {k: arb(0) for k in add}; etap = GG.ETAP(); DEL = A(Q(1, 10))
        if Lv['has33']: fadd[3] += Lv['w33'] * M1 * etap * kapL * DEL
        for it in Lv['items']:
            if it[0] != 'L4': continue
            if it[1] == 3: fadd[3] += it[2] * M1 * etap * DEL
            elif it[1] == 2: fadd[2] += it[2] * M1 * etap
        return {k: YCb[k] + add.get(k, arb(0)) + fadd.get(k, arb(0)) + yaddf.get(j, {}).get(k, arb(0)) for k in YCb}
    YC2m = level_YC(2, True, EPS); Gm2 = GG.ghat(YC2m, 2, M0q, kap2L)
    out = {}
    for j in range(2):
        for k in range(j + 1): out['Ghat_%d%d' % (j, k)] = LPf[j]['G'][k]
    for k in range(3): out['Ghat_2%d' % k] = Gm2[k]
    out['Ynext_0'], out['Ynext_1'], out['Ynext_2'] = LPf[0]['YC'][1], LPf[1]['YC'][2], YC2m[3]
    FW = GG.inner_footw(LPf, M0q, M1zq, kapL); out['footw_1'], out['footw_2'] = FW[1], FW[2]
    out['W33'] = LPf[2]['w33']
    return out
def dag(xv):
    V = []
    for nd in NODES:
        if nd[0] == 'c': V.append(fmpq(nd[1], nd[2]))
        elif nd[0] == 'v': V.append(xv[nd[1]])
        elif nd[0] == 'add': V.append(V[nd[1]] + V[nd[2]])
        else: V.append(V[nd[1]] * V[nd[2]])
    return {o: V[e.i] for o, e in OUTS.items()}
random.seed(12345); worst = 0
for trial in range(6):
    xv = base if trial == 0 else [b * Q(random.randint(500, 2000), 1000) for b in base]
    P = pipeline(xv); D = dag(xv)
    assert set(P) == set(D), (set(P) ^ set(D))
    for o in D:
        rel = abs((arb(D[o]) - P[o]) / P[o]).upper(); worst = max(worst, float(rel))
        if not rel < 1e-40: print('MISMATCH', trial, o, float(D[o]), P[o])
    print('trial', trial, 'max rel so far %.3e' % worst)
# also: single-input sensitivity: perturb each input alone (detects a dropped dependence)
for i, n in enumerate(NAMES):
    xv = list(base); xv[i] = base[i] * Q(3, 2)
    P = pipeline(xv); D = dag(xv)
    m = max(float(abs((arb(D[o]) - P[o]) / P[o]).upper()) for o in D)
    if m > 1e-40: print('input', n, 'mismatch %.3e' % m)
print('DONE worst rel %.3e' % worst)
