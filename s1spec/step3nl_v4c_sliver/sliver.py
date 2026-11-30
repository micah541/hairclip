#!/usr/bin/env python3
"""V-1 sliver stage for the fin13v4c sigma-box certificates (approved by Micah Nov 26).  See sliver_common.py for the
mechanism and the sliver box.  One child process per certificate (RAM), each writes SLIVER_OUT/<name>.json:

  garding : agent_int/v2/int_garding.py (WS 0.25, P 2) -> v2_T4_P2_0.25.json  (-mu1, -mu2, |e1|, |e0|; Lean uses the
            min/max over all 5 regions on [10.25, 60] -> only x0 = 10.25 is needed; 16.25, 20, 30.25, 40 = region tables, info)
  c2      : v4cert/c2_t3d.py (both alpha levels) -> c2_t3d.json zone sups (Lean: tables/0.00025/{IR,ZA,ZB}/sup/*) and
            c2_t3d_boxes.json (per-box A0, B0, EA1 read by c4_hardy.py).  Needed: IR@10.25, ZA@16.25, ZA@26 (state box
            |w| <= 0.02 -> 0.5), ZB@34.25; info: ZA@20, ZA@30.25, ZB@40 (sub-region tables).  Hardy: the sliver must be
            absorbed by the first right-hand box (its x-ball starts <= x0) at 16.25 and 26.
  c3      : v4cert/c3_modx.py -> c3_modx.json zeta-norms on [10.25, 60] (NP12, NAB, C0P, NP3, NH2); needed x0 = 10.25.
  n3d     : agent_int/v3/int_n3d.py (AMAX 1e-3, WS 0.25) -> int_constants_v3 R=60/F1a_*; needed x0 = 10.25.
  res3    : agent_int/v3/int_res3.py (WS 0.25) -> int_constants_v3 R=60/F1b_*; needed x0 = 10.25.
Integral (norm) certificates: sum over boxes of len * W(x_lo) * zeta_sup^2 * v^2.  The first box's x-ball [xa1, xb1] has
xa1 <= x0 (asserted) and contains the sliver and the box's own true range, so the sliver is covered by the existing term
iff the sliver's integrand bound (zeta_s * v_s, resp. v_s without zeta) <= the first box's (zeta_1 * v_1, resp. v_1);
W_up(x_lo) is the same (x_lo = x0 for both, asserted).  The first box is recomputed by the pinned code (res3: asserted equal
to the stored v3_res_boxes_0.25.json; c2: asserted equal to c2_t3d_boxes.json).
Usage: SLIVER_OUT=<dir under step3nl_v4c_sliver> nice -n 19 python3 -B sliver.py <garding|c2|c3|n3d|res3|collect>"""
import os, sys, json, time, math
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_sliver'
sys.path.insert(0, HERE)
import sliver_common as SC
V4C = SC.V4C
ARGV0 = list(sys.argv); T0 = time.time()
CMD = sys.argv[1]

def fin(name, body, inputs):
    sys.argv = ARGV0
    body['args'] = SC.args_block(inputs)
    body['timing'] = dict(runtime_s=round(time.time() - T0, 1))
    print(name, 'sha256', SC.dump(name + '.json', body), flush=True)

def cmp_block(vs, vu):
    return {k: SC.le(vs[k], vu[k]) for k in vs if k in vu}

# ============================================================================================ garding
def garding():
    D = f'{V4C}/agent_int/v2'; os.chdir(D); sys.path.insert(0, D)
    sys.argv = ['int_garding.py', '0.25', '2']
    import int_garding as G
    from flint import arb
    REF = f'{D}/v2_T4_P2_0.25.json'; ref = json.load(open(REF)); assert ref['P'] == '2' and ref['width_scale'] == 0.25
    sup = ref['sup']; keys = ('-mu2', '|e1|', '|e0|', '-mu1')
    glob = {k: max(sup[r][k] for r in sup) for k in keys}           # Lean: MU1 = min over regions of -value etc.
    WS = 0.25; blg = G.make_segments([('x', 10.25), ('x', 16.25), ('x', 20.0), ('x', 30.25), ('x', 40.0), ('x', 60.0)], [0.01 * WS] * 4 + [0.02 * WS])
    assert "bl = make_segments(bps, [0.01 * WS, 0.01 * WS, 0.01 * WS, 0.01 * WS, 0.02 * WS])" in open(f'{D}/int_garding.py').read()
    out = dict(source=REF, global_used=glob, slivers=[], right_end=SC.right_end(G, 60.0, blg[-1][1]))
    for x0 in (10.25, 16.25, 20.0, 30.25, 40.0):
        b, info = SC.sliver_box(G, x0)
        P = G.Pj_box(b.X, '2')
        vals = {"-mu2": -G.fmu2(*P, b.k, b.m, b.p, b.q), "|e1|": abs(G.fe1(*P, b.k, b.m, b.p, b.q)), "|e0|": abs(G.fe0(*P, b.k, b.m, b.p, b.q)),
                "-mu1": -G.fmu1(*P, b.k, b.m, b.p, b.q)}
        vs = {k: G.up(v) for k, v in vals.items()}
        reg = [r for r in sup if r.startswith(f'[{x0:g},')]; assert len(reg) == 1
        out['slivers'].append(dict(info, needed=(x0 == 10.25), values=vs, vs_global=cmp_block(vs, glob), region=reg[0], vs_region=cmp_block(vs, sup[reg[0]])))
        print('garding', x0, vs, flush=True)
    fin('garding', out, [REF, f'{D}/int_garding.py', f'{D}/int_common.py'])

# ============================================================================================ c2 (+ Hardy absorption)
def c2():
    os.environ['V4OUT'] = os.path.join(SC.outdir(), '_v4out')        # c2_t3d's prefix creates OUT/c2_ckpt (empty); kept inside this stage
    SRC = f'{V4C}/v4cert/c2_t3d.py'; src = open(SRC).read()
    cut = "if os.environ.get('C2TEST'):"; assert src.count(cut) == 1
    g = dict(__name__='c2_t3d_prefix', __file__=SRC)
    sys.argv = [SRC]
    exec(compile(src[:src.index(cut)], SRC, 'exec'), g)
    from flint import arb
    M, PSI, H2, up, chk, box_new, BASEKEYS, ZONES, LEVELS = (g[k] for k in ('M', 'PSI', 'H2', 'up', 'chk', 'box_new', 'BASEKEYS', 'ZONES', 'LEVELS'))
    import pb_common as PBC
    assert g['make_box'] is PBC.make_box
    def obox(b, AMAX, Z):
        """verbatim the per-box body of c2_t3d.run_zone"""
        y = PSI.jets_any(b.X, b.xc, 6); h = H2.jets_any(b.X, b.xc, 6)
        for v in y + h: chk(v)
        M.A = arb(0, AMAX); M.E0b = arb(0, Z['e0'](b.xa)); M.E1b = arb(0, Z['e1'](b.xa))
        d = M.box_vals(y, h, b.p, b.q, b.k, b.m)
        o = {nm: up(d[key]) for nm, key in BASEKEYS.items()}
        o["sup|u0'|"] = up(d["|u0'|"]); o["sup|u0''|"] = up(d["|u0''|"])
        o.update(box_new(y, h, b, AMAX, Z['e0'](b.xa), Z['e1'](b.xa)))
        return o
    TJ = f'{V4C}/v4cert/out/c2_t3d.json'; BJ = f'{V4C}/v4cert/out/c2_t3d_boxes.json'
    T = json.load(open(TJ))['tables']; BX = json.load(open(BJ))['boxes']
    BK = ('A0', 'B0', 'B1', 'A1', 'EA1', 'EA0', 'kU', 'xa', 'xb')
    SL = [('IR', 10.25, True), ('ZA', 16.25, True), ('ZA', 20.0, False), ('ZA', 26.0, True), ('ZA', 30.25, False), ('ZB', 34.25, True), ('ZB', 40.0, False)]
    HARDY = (16.25, 26.0)                      # Z1 = [16.25, 57]: left end + state-box change (34.25: same parameters both sides, ZA+ZB summed)
    out = dict(sources=[TJ, BJ], harness_validation=[], slivers=[],
               right_end={zn: SC.right_end(PBC, x1, ZONES[zn]['bl'][-1][1]) for zn, x1 in (('IR', 16.25), ('ZA', 34.25), ('ZB', 60.0))})
    for lev in LEVELS:
        L = f"{lev:g}"
        for zn, x0, need in SL:
            Z = ZONES[zn]; sa = g['sig_of_x'](x0) if 'sig_of_x' in g else PBC.sig_of_x(x0)
            idx = [i for i, (a, _) in enumerate(Z['bl']) if a == sa]; assert len(idx) == 1, (zn, x0)
            i1 = idx[0]
            # harness validation: the right-hand first box recomputed equals the pinned per-box record
            b1 = PBC.make_box(*Z['bl'][i1]); o1 = obox(b1, lev, Z); o1['xa'] = b1.xa; o1['xb'] = b1.xb
            st = BX[f"{zn}_{L}"][i1]
            assert all(o1[k] == st[k] for k in BK), ('harness differs from c2_t3d_boxes', zn, L, i1, {k: (o1[k], st[k]) for k in BK})
            assert b1.xa <= x0, (zn, x0, b1.xa)
            out['harness_validation'].append(dict(zone=zn, level=L, box=i1, equal_keys=list(BK)))
            b, info = SC.sliver_box(PBC, x0)
            os_ = obox(b, lev, Z)
            subs = T[L][zn]['sub']; sk = [s for s in subs if s.startswith(f'[{x0:g},')]
            rec = dict(info, zone=zn, level=L, needed=need, state_box=dict(e0=Z['e0'](b.xa), e1=Z['e1'](b.xa)), values=os_,
                       vs_zone=cmp_block(os_, T[L][zn]['sup']), first_box=i1, first_box_xa=b1.xa)
            if sk: rec['sub'] = sk[0]; rec['vs_sub'] = cmp_block(os_, subs[sk[0]])
            if x0 in HARDY: rec['hardy_absorb'] = {k: SC.le(os_[k], st[k]) for k in ('A0', 'B0', 'EA1')}
            out['slivers'].append(rec)
            print('c2', L, zn, x0, 'zone ok', all(v['ok'] for v in rec['vs_zone'].values()), 'hardy', rec.get('hardy_absorb') and all(v['ok'] for v in rec['hardy_absorb'].values()), flush=True)
    ins = [SRC, TJ, BJ] + [os.path.join(g['PB'], f) for f in ('pb_nlin.py', 'pb_common.py', 'c4fun.py')] + [f'{V4C}/graph_struct.pkl'] + g['EXT']
    fin('c2', out, ins)

# ============================================================================================ c3_modx
def c3():
    os.environ['V4OUT'] = os.path.join(SC.outdir(), '_v4out')
    SRC = f'{V4C}/v4cert/c3_modx.py'; src = open(SRC).read()
    cut = "acc = {}; sups = {}"; assert src.count(cut) == 1
    g = dict(__name__='c3_modx_prefix', __file__=SRC); sys.argv = [SRC]
    exec(compile(src[:src.index(cut)], SRC, 'exec'), g)
    from flint import arb
    IC, PSI, H2, quantities, zeta_sup, bl = (g[k] for k in ('IC', 'PSI', 'H2', 'quantities', 'zeta_sup', 'bl'))
    REF = f'{V4C}/v4cert/out/c3_modx.json'
    def ev(b):
        y = PSI.jets_any(b.X, b.xc, 5); h = H2.jets_any(b.X, b.xc, 5)
        for v in y + h: IC.chk(v)
        return quantities(b, y, h), zeta_sup(b.xa, b.xb)
    b1 = IC.make_box(*bl[0]); q1, z1 = ev(b1); assert b1.xa <= 10.25 and bl[0][0] == IC.sig_of_x(10.25)
    b, info = SC.sliver_box(IC, 10.25); qs, zs = ev(b)
    absorb = {nm: SC.le(IC.up(arb(zs) * arb(qs[nm])), IC.up(arb(z1) * arb(q1[nm]))) for nm in qs}
    # W_up(x_lo) identical: both boxes have x_lo = 10.25
    assert b.xa == b1.xa == 10.25 or b1.xa <= 10.25
    out = dict(source=REF, sliver=dict(info, needed=True, values=qs, zeta_sup=zs), first_box=dict(xa=b1.xa, xb=b1.xb, values=q1, zeta_sup=z1),
               absorb_zeta_weighted=absorb, W_lo_x=dict(sliver=b.xa, first_box=b1.xa), right_end=SC.right_end(IC, 60.0, bl[-1][1]))
    print('c3', zs, z1, all(v['ok'] for v in absorb.values()), flush=True)
    fin('c3', out, [SRC, REF, os.path.join(g['V2'], 'int_common.py'), os.path.join(g['PB'], 'c4fun.py')] + g['EXT'])

# ============================================================================================ int_n3d (F1a)
def n3d():
    D = f'{V4C}/agent_int/v3'; os.chdir(D); sys.path.insert(0, D)
    sys.argv = ['int_n3d.py', '0.001', '0.25']
    import int_n3d as N
    from flint import arb
    assert N.AMAX == 1e-3 and N.WS == 0.25
    WS = N.WS
    bl = N.make_segments([('x', 10.25), ('x', 16.25), ('x', 20.0), ('x', 30.25), ('x', 40.0), ('x', 60.0)], [0.02 * WS, 0.02 * WS, 0.025 * WS, 0.025 * WS, 0.05 * WS])  # = int_n3d.run()
    rsrc = open(f'{D}/int_n3d.py').read()
    assert "bl = make_segments([('x', 10.25), ('x', 16.25), ('x', 20.0), ('x', 30.25), ('x', 40.0), ('x', 60.0)], [0.02 * WS, 0.02 * WS, 0.025 * WS, 0.025 * WS, 0.05 * WS])" in rsrc
    def ev(b):
        y = N.PSI.jets_any(b.X, b.xc, 6); h = N.H2.jets_any(b.X, b.xc, 6)
        for v in y + h: N.chk(v)
        tot, d3, totv, cv, cd = N.gd_bound(y, h, b.p, b.q, b.k, b.m)
        return dict(best=N.up(tot), d3=N.up(d3), bestv=N.up(totv)), N.zeta_sup(b.xa, b.xb, 60.0)
    b1 = N.make_box(*bl[0]); v1, z1 = ev(b1); assert b1.xa <= 10.25
    b, info = SC.sliver_box(N, 10.25); vs, zs = ev(b)
    absorb = {'C3W_level0_C4 (bestv, no zeta)': SC.le(vs['bestv'], v1['bestv']),
              'C3W_deriv_zeta (zeta*best)': SC.le(N.up(arb(zs) * arb(vs['best'])), N.up(arb(z1) * arb(v1['best']))),
              'C3W_deriv_nozeta (best)': SC.le(vs['best'], v1['best'])}
    REF = f'{D}/v3_n3d_0.001_0.25.json'; REF2 = f'{D}/int_constants_v3.json'
    out = dict(source=[REF, REF2], sliver=dict(info, needed=True, values=vs, zeta_sup_R60=zs), first_box=dict(xa=b1.xa, xb=b1.xb, values=v1, zeta_sup_R60=z1), absorb=absorb,
               right_end=SC.right_end(N, 60.0, bl[-1][1]))
    print('n3d', vs, v1, flush=True)
    fin('n3d', out, [REF, REF2, f'{D}/int_n3d.py', f'{D}/int_common.py', f'{D}/c4fun.py'])

# ============================================================================================ int_res3 (F1b)
def res3():
    D = f'{V4C}/agent_int/v3'; os.chdir(D); sys.path.insert(0, D)
    sys.argv = ['int_res3.py', '0.25']
    import int_res3 as R
    from flint import arb
    assert R.WS == 0.25
    bl = R.boxlist(); BXF = f'{D}/v3_res_boxes_0.25.json'; st = json.load(open(BXF))[0]
    b1 = R.make_box(*bl[0]); assert bl[0][1] <= R.SB_END
    r1 = R.bt(b1)
    assert b1.xa == st['xa'] and b1.xb == st['xb'] and all(list(r1[w]) == list(st['r'][w]) for w in r1), ('res3 harness', r1, st)
    z1 = R.zeta_sup(b1.xa, b1.xb, 60.0); assert z1 == st['z']['60.0'] and b1.xa <= 10.25
    b, info = SC.sliver_box(R, 10.25); assert b.sb <= R.SB_END
    rs = R.bt(b); zs = R.zeta_sup(b.xa, b.xb, 60.0)
    absorb = {}
    for w in rs:
        absorb[f'{w}_level0 (no zeta)'] = SC.le(rs[w][0], r1[w][0])
        absorb[f'{w}_level1_zeta'] = SC.le(R.up(arb(zs) * arb(rs[w][1])), R.up(arb(z1) * arb(r1[w][1])))
    REF = f'{D}/v3_res_0.25.json'; REF2 = f'{D}/int_constants_v3.json'
    # additive bound (no absorption needed): ||.||^2 <= N_stored^2 + L_s W_up(x0) zeta_s^2 v_s^2, N_stored = the pinned norm (an upper
    # bound of the sqrt of the certificate's box sum), L_s = up(x_hi - x0) >= sliver length; compared with the value USED
    # (int_constants_v3.json R=60/F1b_*, 4 significant digits rounded up by collate_v3.ub; = the Lean literal's raw)
    NR = json.load(open(REF)); NU = json.load(open(REF2))['R=60']
    Ls = arb(R.up(arb(b.xb) - arb(b.xa))); Wv = R.W_up(R.PK, b.xa); additive = {}
    for w, wn in (('psi', 'psi3'), ('h2', 'h2')):
        for lev, zf, key in ((0, arb(1), f'F1b_{wn}_residual_level0'), (1, arb(zs), f'F1b_{wn}_residual_level1_zeta')):
            N0 = NR[f'{w}_level{lev}_R=60']['norm']
            new = R.up((arb(N0) ** 2 + Ls * Wv * zf * zf * arb(rs[w][lev]) ** 2).sqrt())
            additive[key] = dict(SC.le(new, NU[key]), stored_norm=N0, term_upper=R.up(Ls * Wv * zf * zf * arb(rs[w][lev]) ** 2))
    out = dict(source=[REF, REF2, BXF], harness_validation='first box (bt) equal to v3_res_boxes_0.25.json[0]',
               sliver=dict(info, needed=True, values=rs, zeta_sup_R60=zs), first_box=dict(xa=b1.xa, xb=b1.xb, values=r1, zeta_sup_R60=z1),
               absorb=absorb, additive=additive, sliver_len_upper=R.up(Ls), W_up_x0=R.up(Wv), right_end=SC.right_end(R, 60.0, bl[-1][1]))
    print('res3', rs, r1, flush=True)
    fin('res3', out, [REF, REF2, BXF, f'{D}/int_res3.py', f'{D}/int_common.py', f'{D}/c4fun.py', f'{D}/resid_sym.py'])

# ============================================================================================ collect
def collect():
    d = SC.outdir(); R = {n: json.load(open(os.path.join(d, n + '.json'))) for n in ('garding', 'c2', 'c3', 'n3d', 'res3')}
    rows = []
    def row(cert, qty, sl, used_desc, c, needed):
        rows.append(dict(cert=cert, quantity=qty, sliver=sl, used=used_desc, sliver_bound=c['sliver'], value_used=c['used'], ok=c['ok'], margin=c['margin'], needed=needed))
    for s in R['garding']['slivers']:
        sl = f"x in [{s['x0']:g}, {s['x_hi']!r}]"
        for k, c in s['vs_global'].items(): row('int_garding (v2_T4_P2_0.25)', k, sl, 'max over regions (Lean MU1/MU2/E1/E0)', c, s['needed'])
        for k, c in s['vs_region'].items(): row('int_garding (v2_T4_P2_0.25)', k, sl, 'region ' + s['region'] + ' (info)', c, False)
    for s in R['c2']['slivers']:
        sl = f"x in [{s['x0']:g}, {s['x_hi']!r}], e0={s['state_box']['e0']:g}, e1={s['state_box']['e1']:g}"
        for k, c in s['vs_zone'].items(): row(f"c2_t3d {s['level']}", f"{s['zone']}/{k}", sl, f"zone sup {s['zone']}", c, s['needed'])
        for k, c in s.get('vs_sub', {}).items(): row(f"c2_t3d {s['level']}", f"{s['zone']}/{k}", sl, f"sub {s['sub']} (info)", c, False)
        for k, c in s.get('hardy_absorb', {}).items(): row(f"c4_hardy via c2_t3d_boxes {s['level']}", f"{k} (h,H integrands)", sl, f"right-hand first box #{s['first_box']}", c, True)
    sl = f"x in [10.25, {R['c3']['sliver']['x_hi']!r}]"
    for k, c in R['c3']['absorb_zeta_weighted'].items(): row('c3_modx', f'zeta*{k}', sl, 'first box (absorbed)', c, True)
    for k, c in R['n3d']['absorb'].items(): row('int_n3d (F1a)', k, sl, 'first box (absorbed)', c, 'nozeta' not in k)
    for k, c in R['res3']['absorb'].items(): row('int_res3 (F1b)', k, sl, 'first box (absorbed; info if additive row passes)', c, False)
    for k, c in R['res3']['additive'].items(): row('int_res3 (F1b)', k, sl, 'int_constants_v3 R=60 value used (norm with the sliver term added)', c, True)
    need = [r for r in rows if r['needed']]; bad = [r for r in need if not r['ok']]; bad_info = [r for r in rows if not r['needed'] and not r['ok']]
    inputs = {n: R[n]['args']['inputs'] for n in R}
    from sliver_common import sha
    out = dict(rows=rows, n_rows=len(rows), n_needed=len(need), n_needed_fail=len(bad), needed_fail=bad, n_info_fail=len(bad_info), info_fail=bad_info,
               min_margin_needed=min((r['margin'] for r in need if r['margin'] is not None), default=None),
               child_outputs={n: sha(os.path.join(d, n + '.json')) for n in R}, all_needed_ok=not bad)
    sys.argv = ARGV0; out['args'] = SC.args_block([os.path.join(d, n + '.json') for n in R])
    out['timing'] = dict(runtime_s=round(time.time() - T0, 1))
    print('collect: needed rows', len(need), 'fail', len(bad), '; info rows fail', len(bad_info), 'min needed margin', out['min_margin_needed'])
    print('summary sha256', SC.dump('sliver_summary.json', out))

dict(garding=garding, c2=c2, c3=c3, n3d=n3d, res3=res3, collect=collect)[CMD]()
