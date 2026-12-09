"""assert the n1_chart stage inputs equal the manifest_v39 pins (stage 20 'f12_sliver' lists n1_chart.py, its output and all modules)."""
import json, hashlib, sys
M = '/home/claude/s1spec/step4/p2/out_v39/FINAL_manifest_v39.json'
P2 = '/home/claude/s1spec/step4/'
m = json.load(open(M)); pins = {}
for st in m['stages']:
    for i in st.get('inputs', []) + st.get('outputs', []):
        p = i['path']; p = p if p.startswith('/') else P2 + p
        if 'sha256' in i: pins.setdefault(p, set()).add(i['sha256'])
need = ['/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py',
        '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json',
        '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/v36cfg.py',
        '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json',
        '/home/claude/s1spec/step3nl/agent_int/v3/c4fun.py', '/home/claude/s1spec/step3nl/psi3fun.py', '/home/claude/s1spec/step3nl/h2fun.py',
        '/home/claude/s1spec/step4/p2/t9h/s1chart.py', '/home/claude/s1spec/step3/hstail.py', '/home/claude/s1spec/lin/lintail2.py']
res = {}
for p in need:
    h = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    assert p in pins, ('not pinned', p)
    assert pins[p] == {h}, ('hash mismatch', p, h, pins[p])
    res[p] = h
json.dump(dict(manifest=M, manifest_sha256=hashlib.sha256(open(M, 'rb').read()).hexdigest(), inputs=res), sys.stdout, indent=1); print()
print('ALL INPUTS MATCH MANIFEST PINS', file=sys.stderr)
