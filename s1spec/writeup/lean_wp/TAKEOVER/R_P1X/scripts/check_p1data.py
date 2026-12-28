"""Independent P1Data checker against the Lean text (P1X/Main.lean, P1X/Chain.lean, P1X/Step.lean, P1X/Level0.lean, P1X/Level5.lean,
C1/Gamma0Data.lean, Cert4Split/End96Data.lean, Cert4Split/Statements.lean).
NO import of P1X/scripts/* or step4/* modules. Uses only Python stdlib + python-flint (arb, acb, arb_mat).
Checks a drive.py RUNDIR (either partial test-chain or completed full run):
  1. Lean file existence & literal parsing (eps = 1/1024, L0_q, b2_lo_q, b2_hi_q, sigma96_q, L96_lo_q, L96_hi_q, e96, gamma0Modes, modes96).
  2. init.json: sha256 chain root, beta in [b2_lo_q, b2_hi_q], own outward-rounded DFT check of |closureInt(beta)| <= e and slope >= 3/2.
  3. Slab 0 start0 & start5: own L2(0,pi) norm of th0(beta) - c_0(0) + 2e <= N_0.A0 and th0^(5)(beta) - c_0^(5)(0) + 64e <= N_0.Q0.
  4. Every slab i: sha256 of s_IIIII.pkl.z, prev_sha256 hash chain, exact dyadic time grid continuity, exact centre finiteness,
     own sups T_0..T_4, own w2 & sub-piece mean [lo_q, hi_q], jump0 & jump5 across slabs, every sub-piece Arith(1/1024, N_q) in outward arb,
     and (with --nodes K_CHECK) own DFT evaluation of residual res 0 and res 3 against N_q.r0 and N_q.r3.
  5. If final.json exists (full run to sigma96_q): exact sum(h) == sigma96_q, len_lo, len_hi, and last (5 sups + s_j <= e96_j).
usage: python3 check_p1data.py RUNDIR [--nodes 5] [--out OUTJSON]"""
import sys, os, re, json, zlib, pickle, hashlib, math
from fractions import Fraction as Fr
from flint import arb, acb, arb_mat, ctx

LEAN_ROOT = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'

def fin(x):
    a = arb(x)
    if not a.is_finite():
        raise ArithmeticError(f'non-finite arb ball: {x}')
    return a

def sha_bytes(b): return hashlib.sha256(b).hexdigest()
def sha_file(p): return sha_bytes(open(p, 'rb').read())
def fr_dy(d): return Fr(int(d[0])) * (Fr(2) ** int(d[1]) if int(d[1]) >= 0 else Fr(1, 1 << (-int(d[1]))))
def arb_dy(d): return fin(arb((int(d[0]), int(d[1]))))
def arb_fr(q): return fin(arb(q.numerator) / arb(q.denominator))
def unball(b): return fin(arb((int(b[0]), int(b[1]))) + arb(0, 1) * arb((int(b[2]), int(b[3]))))

def parse_lean():
    main_t = open(LEAN_ROOT + 'P1X/Main.lean').read()
    step_t = open(LEAN_ROOT + 'P1X/Step.lean').read()
    lvl5_t = open(LEAN_ROOT + 'P1X/Level5.lean').read()
    gam_t = open(LEAN_ROOT + 'C1/Gamma0Data.lean').read()
    end_t = open(LEAN_ROOT + 'Cert4Split/End96Data.lean').read()
    stm_t = open(LEAN_ROOT + 'Cert4Split/Statements.lean').read()

    # Verify structural tokens in P1X Lean files match our formulas
    assert 'run : Run (1 / 1024) n t c cs N' in main_t
    assert 'def dm (N : Nums) (w : ℝ) : ℝ := N.Λ ^ 2 * N.A1 * (2 * w + N.Λ ^ 2 * N.A1) / π' in main_t
    assert 'start0 : nm (fun x => th0 β x - c 0 0 0 x) + 2 * e ≤ (N 0).A0' in main_t
    assert 'start5 : nm (fun x => iteratedDeriv 5 (th0 β) x - c 0 5 0 x) + 64 * e ≤ (N 0).Q0' in main_t
    assert 'small : π * (N.T 0 * N.s 0) + N.s 0 ^ 2 / 2 ≤ ε / 2' in step_t
    assert 'growth : exp ((N.μ + ((N.T 0 + N.s 1) * N.s 1 + 2 * N.T 1 * N.s 0) ^ 2 / (2 * ε)) * (N.b - N.a)) * (N.A0 + N.r0 * (N.b - N.a)) < N.A1' in step_t
    assert '| 1 => (V 0 + T 0) * T 4 + 6 * (T 1 * T 3) + 4 * T 2 ^ 2' in lvl5_t

    def rq(txt, nm):
        m = re.search(rf'def {nm} : ℚ := (-?\d+) / (\d+)', txt)
        if m: return Fr(int(m.group(1)), int(m.group(2)))
        m2 = re.search(rf'def {nm} : ℚ := (-?\d+\.\d+)', txt)
        assert m2, nm
        return Fr(m2.group(1))

    gmodes = [(int(a), int(b), int(c)) for a, b, c in re.findall(r'\((\d+),\s*(-?\d+),\s*(-?\d+)\)', gam_t)]
    modes96 = [(int(a), int(b), int(c)) for a, b, c in re.findall(r'\((\d+),\s*(-?\d+),\s*(-?\d+)\)', end_t)]
    assert len(gmodes) == 3761 and len(modes96) == 2800
    e96 = [Fr(x.strip()) for x in re.search(r'def e96 : Fin 5 → ℚ := !\[([^\]]+)\]', stm_t).group(1).split(',')]
    return dict(
        eps=Fr(1, 1024),
        L0_q=rq(gam_t, 'L0_q'), b2_lo_q=rq(gam_t, 'b2_lo_q'), b2_hi_q=rq(gam_t, 'b2_hi_q'),
        sigma96_q=rq(end_t, 'sigma96_q'), L96_lo_q=rq(end_t, 'L96_lo_q'), L96_hi_q=rq(end_t, 'L96_hi_q'),
        e96=e96, gamma0Modes=gmodes, modes96=modes96
    )

def own_closure_and_slope(beta_arb, gmodes, N=32768):
    M = max(n for n, _, _ in gmodes)
    co = [arb(0)] * M
    for n, m, e in gmodes:
        co[n - 1] = arb((m, e))
    co[1] = fin(co[1] + beta_arb)
    X = [acb(0)] * N
    for n, c in enumerate(co, 1):
        X[n] = acb(0, 1) * c
    v = [z.real for z in acb.dft(X)]
    tp = 2 * arb.pi() / N
    C_int = arb(0); S_int = arb(0)
    for j in range(N // 2 + 1):
        wt = arb(1) / 2 if j in (0, N // 2) else arb(1)
        ph = tp * j + v[j]
        C_int += wt * ph.cos()
        S_int += wt * ph.sin() * (2 * tp * j).sin()
    a = arb(1) / 100
    s = sum((abs(c) * (a * n).sinh() for n, c in enumerate(co, 1)), arb(0))
    G = (a + s).cosh() * (2 * a).cosh()
    err = fin(2 * arb.pi() * G / ((a * N).exp() - 1))
    r = arb(0, err.upper())
    return fin(tp * C_int + r), fin(tp * S_int + r), co

def own_nm_modes(vec, p):
    return fin((arb.pi() / 2 * sum(((fin(c) * arb(n + 1) ** p) ** 2 for n, c in enumerate(vec)), arb(0))).sqrt())

def own_ends(C):
    K = len(C) - 1; M = len(C[0])
    sA = [fin(sum((C[k][n] * (-1 if k % 2 else 1) for k in range(K + 1)), arb(0))) for n in range(M)]
    eA = [fin(sum((C[k][n] for k in range(K + 1)), arb(0))) for n in range(M)]
    return sA, eA

def own_residual_at(C, h_arb, s_val):
    """Own evaluation from P1X/Level0.lean, Level5.lean, Time.lean (no P1X/step4 imports)."""
    K = len(C) - 1; M = len(C[0])
    N = 1
    while N <= 6 * M: N *= 2
    T = [arb(1), arb(s_val)]; U = [arb(1), 2 * arb(s_val)]
    for k in range(2, K + 1):
        T.append(2 * arb(s_val) * T[-1] - T[-2])
        U.append(2 * arb(s_val) * U[-1] - U[-2])
    dT = [arb(0)] + [k * U[k - 1] for k in range(1, K + 1)]
    fac = arb(2) / fin(h_arb)
    c = [fin(sum((T[k] * C[k][n] for k in range(K + 1)), arb(0))) for n in range(M)]
    cs = [fin(fac * sum((dT[k] * C[k][n] for k in range(1, K + 1)), arb(0))) for n in range(M)]
    def vals(co, p):
        X = [acb(0)] * N; ph = (acb(0, 1), acb(1), acb(0, -1), acb(-1))[p % 4]
        for n, v in enumerate(co, 1): X[n] = ph * (v * arb(n) ** p)
        return [fin(z.real) for z in acb.dft(X)]
    k = [vals(c, p + 1) for p in range(5)]
    k[0] = [1 + y for y in k[0]]
    vdft = acb.dft([acb(y * y) for y in k[1]])
    a = [fin(vdft[0].real / N)] + [fin(2 * vdft[m].real / N) for m in range(1, 2 * M + 1)]
    mm = a[0]
    S = vals([a[m] / m for m in range(1, 2 * M + 1)], 0)
    csv = vals(cs, 0); c4 = vals(c, 4)
    r0 = [csv[j] - (-c4[j] - k[0][j] ** 2 * k[1][j] + k[0][j] * S[j]) for j in range(N)]
    cs3 = vals(cs, 3); c7 = vals(c, 7)
    r3 = [cs3[j] - (-c7[j] - k[0][j] ** 2 * k[4][j] - 6 * k[0][j] * k[1][j] * k[3][j] - 4 * k[0][j] * k[2][j] ** 2
                    - 3 * k[1][j] ** 2 * k[2][j] - 3 * mm * k[2][j] + k[3][j] * S[j]) for j in range(N)]
    nm = lambda v: fin((arb.pi() / N * sum((y * y for y in v), arb(0))).sqrt())
    return nm(r0), nm(r3)

def own_arith_check(Nq, T_list, h_arb, eps_arb):
    pi = arb.pi()
    mu, r0, r3, L, Lam, A0, A1, Q0, Q1 = (fin(arb(Nq[k])) for k in ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1'))
    T = [fin(arb(x)) for x in T_list]; s = [fin(arb(x)) for x in Nq['s']]
    bad = []
    def chk(nm, cond):
        if not bool(cond): bad.append(nm)
    chk('ab', h_arb >= 0); chk('eps0', eps_arb > 0); chk('mu0', mu >= 0); chk('r00', r0 >= 0)
    chk('L0', L > 0); chk('Lam0', Lam > 0); chk('A00', A0 >= 0); chk('Q00', Q1 > 0)
    chk('s0', all(bool(x >= 0) for x in s))
    chk('small', pi * (T[0] * s[0]) + s[0] ** 2 / 2 <= eps_arb / 2)
    chk('growth', ((mu + ((T[0] + s[1]) * s[1] + 2 * T[1] * s[0]) ** 2 / (2 * eps_arb)) * h_arb).exp() * (A0 + r0 * h_arb) < A1)
    chk('box', all(bool(2 * Lam ** (2 * j + 1) * A1 ** 2 <= s[j] ** 2) for j in range(5)))
    chk('QLam', Q1 <= Lam ** 5 * A1); chk('Q01', Q0 < Q1); chk('QL', L ** 5 * A1 < Q1); chk('Qr', 2 * r3 < L ** 2 * Q1)
    V = [T[j] + s[j + 1] for j in range(4)]
    cc = [
        (V[0] + T[0]) * T[4] + 6 * (T[1] * T[3]) + 4 * T[2] ** 2,
        6 * (V[0] * T[3]) + 6 * ((V[1] + T[1]) * T[2]) + 2 * pi * ((V[1] + T[1]) * T[3]),
        4 * (V[0] * (V[2] + T[2])) + 6 * V[1] ** 2,
        6 * (V[0] * V[1]) + pi * V[1] ** 2,
        V[0] ** 2
    ]
    chk('int', sum((cc[j] * L ** (j + 1) for j in range(5)), arb(0)) <= L ** 7 / 4)
    return bad

def own_length_subpieces(C, h_arb, Q):
    K = len(C) - 1; M = len(C[0])
    A = arb_mat(K + 1, M, [fin(C[k][n]) * (n + 1) ** 2 for k in range(K + 1) for n in range(M)])
    G = A * A.transpose()
    Nmax = 2 * K + 1
    nodes = [arb(2 * q) / Q - 1 for q in range(Q + 1)]
    def cheb(x):
        T = [arb(1), x]
        for m in range(2, Nmax + 1): T.append(2 * x * T[-1] - T[-2])
        return T[:Nmax + 1]
    Tn = [cheb(x) for x in nodes]
    def prim(m, idx):
        T = Tn[idx]; x = nodes[idx]
        if m == 0: return x
        if m == 1: return x * x / 2
        return (T[m + 1] / (m + 1) - T[m - 1] / (m - 1)) / 2
    coeff = [arb(0)] * (2 * K + 1); s_sup = arb(0)
    for j in range(K + 1):
        for k in range(j, K + 1):
            g = fin(G[j, k] * (1 if j == k else 2))
            coeff[j + k] += g / 2; coeff[k - j] += g / 2; s_sup += abs(g)
    subs = []
    for q in range(Q):
        Iq = arb(0)
        for m in range(2 * K + 1):
            if not coeff[m].is_zero(): Iq += coeff[m] * (prim(m, q + 1) - prim(m, q))
        subs.append(fin(Iq * h_arb / 4))
    w_own = fin((s_sup / 2 * arb.pi()).sqrt())
    return subs, w_own

def check_run(rundir, n_nodes=3):
    LC = parse_lean()
    bad = []
    def fail(tag, msg): bad.append((tag, msg))

    cfg = json.load(open(os.path.join(rundir, 'config.json')))
    init_p = os.path.join(rundir, 'init.json')
    if not os.path.exists(init_p):
        fail('init', 'missing init.json'); return dict(ok=False, bad=bad)
    init = json.load(open(init_p))
    ctx.prec = 512
    beta_fr = fr_dy(init['beta_dyadic']); beta_arb = arb_dy(init['beta_dyadic'])
    e_fr = Fr(int(init['e_rational'][0]), int(init['e_rational'][1])); e_arb = arb_fr(e_fr)
    if not (LC['b2_lo_q'] <= beta_fr <= LC['b2_hi_q']): fail('beta_mem', 'beta outside [b2_lo_q, b2_hi_q]')
    C_own, S_own, co0 = own_closure_and_slope(beta_arb, LC['gamma0Modes'])
    if not bool(abs(C_own) <= e_arb): fail('close', f'|closureInt| = {C_own} > {e_arb}')
    if not bool(S_own >= arb(3) / 2): fail('slope', f'slope = {S_own} < 3/2')

    i = 0
    while os.path.exists(os.path.join(rundir, f's_{i:05d}.json')): i += 1
    nslabs = i
    if nslabs == 0:
        fail('slabs', 'no s_IIIII.json found'); return dict(ok=False, bad=bad)

    eps_arb = arb_fr(LC['eps'])
    s_cur = fr_dy(cfg['s_start'])
    prev_eA = None; prev_A1 = None; prev_Q1 = None

    for k in range(nslabs):
        jp = os.path.join(rundir, f's_{k:05d}.json'); zp = os.path.join(rundir, f's_{k:05d}.pkl.z')
        j = json.load(open(jp)); zb = open(zp, 'rb').read()
        if sha_bytes(zb) != j['sha256']: fail(f's_{k}', 'pkl.z sha256 mismatch')
        exp_prev = sha_file(init_p) if k == 0 else sha_file(os.path.join(rundir, f's_{k - 1:05d}.json'))
        if j.get('prev_sha256') != exp_prev: fail(f's_{k}', 'prev_sha256 hash chain broken')
        s0_k = fr_dy(j['s0']); h_k = fr_dy(j['h'])
        if s0_k != s_cur: fail(f's_{k}', f's0 {s0_k} != expected {s_cur}')
        s_cur += h_k

        pr, CI = pickle.loads(zlib.decompress(zb))
        ctx.prec = max(512, pr + 64)
        C = [[fin(arb((int(v), -pr))) for v in row] for row in CI]
        if not all(x.rad() == 0 for row in C for x in row): fail(f's_{k}', 'centre is not exact dyadic')
        h_arb = arb_fr(h_k); sA, eA = own_ends(C)

        # start0 / start5 or jump0 / jump5
        Q = int(j['Q']); Nlist = j['N']
        if len(Nlist) != Q: fail(f's_{k}', f'len(N)={len(Nlist)} != Q={Q}')
        if k == 0 and cfg['start'] == 'gamma0':
            Mmax = max(len(co0), len(sA))
            d0 = [(co0[m] if m < len(co0) else arb(0)) - (sA[m] if m < len(sA) else arb(0)) for m in range(Mmax)]
            st0 = own_nm_modes(d0, 0) + 2 * e_arb; st5 = own_nm_modes(d0, 5) + 64 * e_arb
            if not bool(st0 <= arb(Nlist[0]['A0'])): fail('start0', f'{st0} > {Nlist[0]["A0"]}')
            if not bool(st5 <= arb(Nlist[0]['Q0'])): fail('start5', f'{st5} > {Nlist[0]["Q0"]}')
        elif k > 0:
            Mmax = max(len(prev_eA), len(sA))
            dj = [(prev_eA[m] if m < len(prev_eA) else arb(0)) - (sA[m] if m < len(sA) else arb(0)) for m in range(Mmax)]
            if not bool(arb(prev_A1) + own_nm_modes(dj, 0) <= arb(Nlist[0]['A0'])): fail(f'jump0_{k}', 'jump0 fails')
            if not bool(arb(prev_Q1) + own_nm_modes(dj, 5) <= arb(Nlist[0]['Q0'])): fail(f'jump5_{k}', 'jump5 fails')

        # sups T_0..T_4
        K = len(C) - 1; M = len(C[0])
        a_l1 = [sum((abs(C[d][m]) for d in range(K + 1)), arb(0)) for m in range(M)]
        T_own = [fin((1 if p == 1 else 0) + sum((a_l1[m] * arb(m + 1) ** p for m in range(M)), arb(0))) for p in range(1, 6)]
        for p in range(5):
            if not bool(T_own[p] <= arb(j['T'][p])): fail(f'T_{k}_{p}', f'own T {T_own[p]} > stored {j["T"][p]}')

        # sub-piece Arith & internal continuity of A and Q across sub-pieces
        hq_arb = h_arb / Q
        for q in range(Q):
            ab = own_arith_check(Nlist[q], j['T'], hq_arb, eps_arb)
            if ab: fail(f'arith_{k}_{q}', ','.join(ab))
            Nq = Nlist[q]
            if not (float(Nq['r0']) >= float(j['r0']) and float(Nq['r3']) >= float(j['r3'])): fail(f'link_r_{k}_{q}', 'N.r0/r3 below the slab value')
            if not (0 < float(Nq['mu']) and float(Nq['mu']) >= float(j['mu'][q])): fail(f'link_mu_{k}_{q}', 'N.mu below the certified rate')
            if q + 1 < Q:
                if not bool(arb(Nlist[q]['A1']) <= arb(Nlist[q + 1]['A0'])): fail(f'sub_jump0_{k}_{q}', 'A1 > next A0')
                if not bool(arb(Nlist[q]['Q1']) <= arb(Nlist[q + 1]['Q0'])): fail(f'sub_jump5_{k}_{q}', 'Q1 > next Q0')

        # w2 and sub-piece mean [lo_q, hi_q]
        subs_own, w_own = own_length_subpieces(C, h_arb, Q)
        if not bool(w_own <= arb(j['w'])): fail(f'w2_{k}', f'own w {w_own} > stored {j["w"]}')
        if 'Lsub' in j:
            for q in range(Q):
                bq = unball(j['Lsub'][q])
                if not (bool(bq.lower() <= subs_own[q].lower()) and bool(subs_own[q].upper() <= bq.upper())):
                    fail(f'mean_{k}_{q}', f'own {subs_own[q]} not in stored ball {bq}')

        # own DFT residual spot-check on n_nodes Chebyshev points
        if n_nodes > 0:
            for m in range(n_nodes):
                sv = arb(-1) + arb(2 * m) / max(1, n_nodes - 1) if n_nodes > 1 else arb(0)
                r0_v, r3_v = own_residual_at(C, h_arb, sv)
                if not bool(r0_v <= arb(j['r0'])): fail(f'r0_{k}_{m}', f'own r0 {r0_v} > {j["r0"]}')
                if not bool(r3_v <= arb(j['r3'])): fail(f'r3_{k}_{m}', f'own r3 {r3_v} > {j["r3"]}')

        prev_eA = eA; prev_A1 = Nlist[-1]['A1']; prev_Q1 = Nlist[-1]['Q1']

    fin_p = os.path.join(rundir, 'final.json')
    fin_checked = False
    if os.path.exists(fin_p):
        fin_checked = True
        fin_j = json.load(open(fin_p))
        if fin_j.get('prev_sha256') != sha_file(os.path.join(rundir, f's_{nslabs - 1:05d}.json')):
            fail('final', 'prev_sha256 mismatch')
        if cfg['start'] == 'gamma0' and int(cfg['end']) == 96:
            if s_cur != LC['sigma96_q']: fail('tn', f'sum(h) = {s_cur} != sigma96_q')
            ctx.prec = 256; pi = arb.pi()
            sum_hi = arb(0); sum_lo = arb(0)
            for k in range(nslabs):
                jk = json.load(open(os.path.join(rundir, f's_{k:05d}.json')))
                Qk = int(jk['Q']); hq = arb_fr(fr_dy(jk['h'])) / Qk; wk = arb(jk['w'])
                for q in range(Qk):
                    Nq = jk['N'][q]; Lam = arb(Nq['Lam']); A1 = arb(Nq['A1'])
                    dm_q = Lam ** 2 * A1 * (2 * wk + Lam ** 2 * A1) / pi
                    bq = unball(jk['Lsub'][q])
                    sum_hi += arb(bq.upper()) + dm_q * hq
                    sum_lo += arb(bq.lower()) - dm_q * hq
            L0_a = arb_fr(LC['L0_q'])
            if not bool(arb_fr(LC['L96_lo_q']) <= L0_a * (-sum_hi).exp()): fail('len_lo', 'L96_lo_q > lower bound')
            if not bool(L0_a * (-sum_lo).exp() <= arb_fr(LC['L96_hi_q'])): fail('len_hi', 'upper bound > L96_hi_q')
            Mmax = max(len(prev_eA), max(n for n, _, _ in LC['modes96']))
            diff = [arb(0)] * Mmax
            for idx, v in enumerate(prev_eA): diff[idx] += v
            for n_m, m_m, e_m in LC['modes96']: diff[n_m - 1] -= arb((m_m, e_m))
            jlast = json.load(open(os.path.join(rundir, f's_{nslabs - 1:05d}.json')))
            s_last = [arb(v) for v in jlast['N'][-1]['s']]
            for d_idx in range(5):
                sup_d = sum((abs(diff[idx]) * arb(idx + 1) ** d_idx for idx in range(Mmax)), arb(0))
                if not bool(sup_d + s_last[d_idx] <= arb_fr(LC['e96'][d_idx])):
                    fail(f'last_{d_idx}', 'exceeds e96')

    complete = (len(bad) == 0) and bool(fin_checked) and s_cur == LC['sigma96_q']
    return dict(ok=(len(bad) == 0), complete=complete, slabs_checked=nslabs, sigma_reached=float(s_cur), final_checked=fin_checked, bad=bad)

if __name__ == '__main__':
    args = sys.argv[1:]
    rdir = args[0]
    nn = int(args[args.index('--nodes') + 1]) if '--nodes' in args else 3
    outp = args[args.index('--out') + 1] if '--out' in args else None
    res = check_run(rdir, n_nodes=nn)
    if outp: json.dump(res, open(outp, 'w'), indent=1)
    print(json.dumps(res))
    if not res['ok']: sys.exit(1)
