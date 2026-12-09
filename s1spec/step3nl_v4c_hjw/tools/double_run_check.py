"""double-run check: out/ vs out_run2/ must be byte-identical apart from timing.json and the OUTDIR argument (args.argv[1])."""
import json, sys, os
B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
a, b = os.path.join(B, 'out'), os.path.join(B, 'out_run2')
ok = open(f'{a}/hjw_stage.log', 'rb').read() == open(f'{b}/hjw_stage.log', 'rb').read()
print('hjw_stage.log byte-identical:', ok)
ta, tb = open(f'{a}/hjw_export.json').read(), open(f'{b}/hjw_export.json').read()
ja, jb = json.loads(ta), json.loads(tb)
assert ja['args']['argv'][1] == 'out' and jb['args']['argv'][1] == 'out_run2'
jb['args']['argv'][1] = 'out'
same = json.dumps(ja, indent=1, sort_keys=True) + '\n' == ta and json.dumps(jb, indent=1, sort_keys=True) + '\n' == tb.replace('"out_run2"', '"out"') and ja == jb
print('hjw_export.json identical apart from argv[1]:', same, '| raw byte diff only in argv:', ta == tb.replace('"out_run2"', '"out"'))
sys.exit(0 if ok and same else 1)
