"""doccheck42.py TAG (inside unshare -rm): base_change, graph_factor, lambda_factor, alpha_shift of writeup/step4_proof_v4/checks, unmodified, with the stored tip knots, in the overlay of ns42.py
(graph_factor and lambda_factor load the store; base_change reads the pinned t6c jets only; alpha_shift reads v43 outputs only); values compared with the stored outputs -> <scratch>/doccheck.json, outputs under <scratch>/v4doc/up"""
import sys, json; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42'); import ns42; from ns42 import *
D = S + '/writeup/step4_proof_v4/checks'; DIRS['v4doc'] = D; ref = {f: json.load(open(f'{D}/{f}.json')) for f in ('base_change', 'graph_factor', 'lambda_factor', 'alpha_shift')}
n = NS('doc_' + sys.argv[1]); r = {}
for f in ref:
    n.go(f, ['python3', '-I', '-B', f + '.py'], D); a = json.load(open(f'{D}/{f}.json')); b = ref[f]
    ch = {k: (a.get(k), b.get(k)) for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k) and k not in ('cpu_s', 'inputs')}
    r[f] = dict(ok=a.get('ok'), rc=n.rows[-1]['rc'], loads_store=n.rows[-1]['loads_store'], value_changes=ch, input_hash_changes=sorted(k for k in a['inputs'] if a['inputs'][k] != b['inputs'].get(k)))
json.dump(r, open(n.scr + '/doccheck.json', 'w'), indent=1); print(json.dumps(r)[:3000]); sys.exit(0 if all(v['ok'] and v['rc'] == 0 for v in r.values()) else 1)
