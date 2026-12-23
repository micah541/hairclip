# executed by final_tail_v44.py: STAGES (no v42 stage is superseded)
SUPERSEDED = {}
tkd = lambda n: tree(f'{TK}/{n}')
SC = f'{S1}/indep_check_scratch'; RS = f'{S1}/step4_recheck_scratch'; PL = json.load(open(f'{TK}/INDEP_CHECK/PIN_LIST.json'))
STAGES = [
 dict(name='indep_check', title='independent interval checker of the numerical premises in Cert1L-Cert3L, written from the Lean statements (1065 rows: 1064 PASS, 1 HAND)', kind='files',
      cmds=[dict(cmd=py(f'{TK}/INDEP_CHECK/scripts/litcheck.py')), dict(cmd=py('tally44.py'))], inputs=list(PL['inputs_step3']) + list(PL['data_not_copied']) + [f'{V}/tally44.py'], outputs=[f'{OV}/tally44.json'],
      repo=tkd('INDEP_CHECK') + [f'{SDL}/CWFlow/Hairclip/{p}' for p in PL['inputs_lean']], note='full rerun about 3 h (run_order in PIN_LIST.json), not repeated by the driver; the profile data (231 MB) stay in indep_check_scratch and are pinned by hash'),
 dict(name='r_indep', title='review of the independent checker, with its delta check', kind='files', inputs=[], outputs=[], repo=tkd('R_INDEP')),
 dict(name='step4_recheck', title='independent recheck of step-4 constants (own code; partial coverage, see REPORT.md; not itself reviewed)', kind='files', inputs=[p for p in tree(RS) if p.endswith(('.json', '.jsonl', '.log'))], outputs=[], repo=tkd('STEP4_RECHECK'),
      note='tallied by tally44.py in stage indep_check; H1, windows, shells and residual norms are floating point only'),
]
