# executed by final_tail_v42.py: SUPERSEDED (index in v41 -> note) and STAGES
C4T, C4R, PRM = f'{S1}/step3nl_v4c_c4transfer', f'{S1}/step3nl_v4c_c4repad', f'{S1}/step3nl_v4c_premises'
SUPERSEDED = {int(k): v for k, v in json.load(open(f'{OV}/superseded.json'))['v41_stages'].items()}
core = [f'{V}/ns42.py', f'{V}/rep_knots.py', f'{OV}/tip_knots.json', f'{S4}/t1/rep.py'] + tree(f'{S4}/t1/polished_v2')
pas = lambda t: tree(f'{OV}/{t}')
recs = lambda *n: [f'{TK}/{x}' for x in n]
tkd = lambda n: tree(f'{TK}/{n}')
B = lambda p: [q for q in tree(p, skip=('ov', 'shadow', 'runs_attempt1_prehook'))]
PJ = [json.load(open(f'{PRM}/out/{f}.json'))['args']['inputs'] for f in ('s1_arms', 'step4_clock', 'misc_checks')]
PREM_LEAN = sorted({p for d in PJ for p in d if p.startswith('/mnt')}); PREM_IN = sorted({p for d in PJ for p in d if p.startswith(H + '/')})
STAGES = [
 dict(name='knots', title='B-1: the 41 tip knots of the base mesh as exact doubles; equality with the original-machine record and the review fit; rep.py + stored-knot lines; t6c of slabs 2-180 reproduced bit for bit', kind='rerun',
      cmds=[dict(cmd=py('check_knots42.py'))], inputs=core + [f'{S4}/t7/fixed_coarse.json', f'{V}/mk_knots.py', f'{V}/out_cmp_t6c_kn.json', f'{V}/out_cmp_t6c_ctl.json', f'{V}/t6c_rerun.py', f'{V}/cmp_t6c.py'],
      outputs=[f'{OV}/tip_knots.json', f'{OV}/knots_check.json'], repo=recs('R_P2V43/xtip_fit.json', 'R_P2V43/REVIEW.md'), note='the t6c rerun itself (66 min) is recorded, not repeated by the driver'),
 dict(name='loaders', title='which pinned stages load the store (static import closure + dynamic use log)', kind='rerun', cmds=[dict(cmd=py('classify42.py'))], inputs=[V41MAN, f'{P2}/out/FINAL_manifest.json'], outputs=[f'{OV}/store_loaders.json', f'{OV}/superseded.json']),
 dict(name='cloud', title='closed-manifest stages that load the store (made on the original machine): switch, clam, Lemma O x2, axis crossing, H1 points, rerun here with the stored knots, compared with the pins', kind='recorded',
      cmds=[dict(cmd=py('compare42.py', 'cloud', 'pinned', 'cmp_cloud')), dict(cmd=py('compare42.py', 'h1', 'pinned', 'cmp_h1'))], inputs=core, outputs=pas('cloud') + pas('h1') + [f'{OV}/cmp_cloud.json', f'{OV}/cmp_h1.json']),
 dict(name='pin', title='all stages of v33-v41 that loaded the store on this machine, and their dependants, rerun with the stored knots and the pinned amplification; compared with the pins', kind='recorded',
      cmds=[dict(cmd=py('compare42.py', 'pin', 'pinned', 'cmp_pin'))], inputs=core + [f'{P2}/t8se/constants/amp_A1_w180.json'], outputs=pas('pin') + [f'{OV}/cmp_pin.json']),
 dict(name='v43', title='repair of Theorem P2 (v43: scripts, text, original outputs) and its rerun with the stored knots (terms off and full); compared with v43/out', kind='recorded',
      cmds=[dict(cmd=py('compare42.py', 'v43', 'pinned', 'cmp_v43'))], inputs=core + [p for p in tree(f'{P2}/v43', skip=('logs',))], outputs=pas('v43') + [f'{OV}/cmp_v43.json']),
 dict(name='final', title='downstream of the v43 amplification (closed-manifest and v33-v41 stages, audit_h4, hfar, GZ_H6, C1_AUDIT checks, step4_clock) with the stored knots: THE CURRENT HAND-OFF DATA; compared with v43/down/final and the pins; thresholds and Lean tags', kind='recorded',
      cmds=[dict(cmd=py('compare42.py', 'final', 'v43', 'cmp_final_v43')), dict(cmd=py('compare42.py', 'final', 'pinned', 'cmp_final_pinned')), dict(cmd=py('handoff42.py')), dict(cmd=py('leantags42.py')), dict(cmd=py('clock_carry42.py'))],
      inputs=core + [f'{OV}/v43/step4/p2/v43/out/amp43.json'], outputs=pas('final') + [f'{OV}/{x}.json' for x in ('cmp_final_v43', 'cmp_final_pinned', 'handoff42', 'leantags42', 'dbl42', 'clock_carry')], repo=tkd('C1_AUDIT')),
 dict(name='switch_flat', title='M-1: switch value with the flattened weight', kind='rerun', cmds=[dict(cmd=py('switch_flat.py'))], inputs=[f'{P2}/out/switch_s2.json', f'{S4}/t7/constants.json', f'{P2}/switch.py', f'{P2}/t6c/residuals.json'], outputs=[f'{OV}/switch_flat.json']),
 dict(name='c4transfer', title='step3nl_v4c_c4transfer (C^4 slow functions: transfer stage, FAIL on 73 literals, superseded by the re-pad)', kind='files', inputs=[], outputs=B(C4T), note='own double run c4_1/c4_2 recorded in the stage; runs_attempt1_prehook not pinned'),
 dict(name='c4repad', title='step3nl_v4c_c4repad (C^4 re-pad: certificates cited by the Lean tags in out/cert)', kind='files', cmds=[dict(cmd=['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=f'{C4R}/out/cert')], inputs=[], outputs=B(C4R), note='own double run c4_1 = c4_2 recorded in out/cmp_c4_1_c4_2.json; ov/ and shadow/ (scratch copies) not pinned; out/cert hashes re-checked'),
 dict(name='premises', title='step3nl_v4c_premises (76 certified premise rows): rerun in a private overlay, compared with out/', kind='rerun', cmds=[dict(cmd=['unshare', '-rm', *py('premises42.py', 'drv')]), dict(cmd=['cp', '/tmp/claude-1000/s/232534144914/scratchpad/ov42_prem_drv/premises_repro.json', f'{OV}/premises_repro.json'])],
      inputs=[f'{H}/s1_tight/curve_br2.txt', f'{S1}/step3nl_v4c/v4cert/out/c4_hardy.json', f'{P2}/out/t1clock.json'] + PREM_IN + [p for p in B(PRM) if '/out' not in p], outputs=[p for p in B(PRM) if '/out' in p] + [f'{OV}/premises_repro.json'],
      repo=PREM_LEAN, note='Lean files read: pinned at their current bytes'),
 dict(name='SDDEF', title='SDDef tools: check_sddef (Lean slow functions = c4fun PSI/H2)', kind='rerun', cmds=[dict(cmd=py(f'{TK}/SDDEF/tools/check_sddef.py', SDL), stdout=f'{OV}/check_sddef.out'), dict(cmd=['diff', f'{OV}/check_sddef.out', f'{TK}/SDDEF/check_sddef.out'])],
      inputs=[f'{S1}/{x}' for x in ('step3nl/psi3md2_14.json', 'step3nl/h2md_14.json', 'step3nl_v4c/agent_int/v3/c4fun.py', 'step3/gen_hs3.py')], outputs=[f'{OV}/check_sddef.out'], repo=tkd('SDDEF') + sorted(glob.glob(f'{SDL}/CWFlow/Hairclip/SDDef/*.lean'))),
 dict(name='doc_checks', title='checks of step4_proof_v4: base_change, graph_factor, lambda_factor, alpha_shift (rerun with the stored knots, private overlay), sym44 (file); the texts themselves are under review and NOT pinned', kind='rerun',
      cmds=[dict(cmd=['unshare', '-rm', *py('doccheck42.py', 'drv')])] + [dict(cmd=['cp', f'/tmp/claude-1000/s/232534144914/scratchpad/ov42_doc_drv/{a}', f'{OV}/{b}']) for a, b in (('doccheck.json', 'doccheck.json'),)],
      inputs=core + [f'{S1}/writeup/step4_proof_v4/checks/{x}.py' for x in ('base_change', 'graph_factor', 'lambda_factor', 'alpha_shift', 'sym44')] + [f'{P2}/t6c/residuals.json', f'{P2}/out/switch_s2.json', f'{P2}/v43/out/amp43.json', f'{P2}/v43/out/clam_wide_1e-10.json', f'{P2}/out/h1slab/summary.json'] + [f'{P2}/v43/down/final/res/step4/p2/out_v33/{x}.json' for x in ('h2u_v33', 'h2f_result', 'h3_arb')],
      outputs=[f'{S1}/writeup/step4_proof_v4/checks/{x}.json' for x in ('base_change', 'graph_factor', 'lambda_factor', 'alpha_shift')] + [f'{OV}/doccheck.json'], note='cone_ray is in stage final; sym44 pinned as a file; check_numbers not pinned (it reads the text under review)'),
 dict(name='records', title='review and audit records R_C4PI, R_P2V43, STEP4_INDEP, P2_INDEP', kind='files', inputs=[], outputs=[], repo=[p for n in ('R_C4PI', 'R_P2V43', 'STEP4_INDEP', 'P2_INDEP') for p in tkd(n)]),
]
