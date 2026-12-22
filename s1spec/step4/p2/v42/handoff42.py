"""handoff42.py (copy of v43 handoff43.py) : pinned vs v42 (out_v42/final) hand-off quantities against their thresholds -> out_v42/handoff42.json"""
import json
R = '/home/claude/s1spec/step4/'; N = R + 'p2/out_v42/final/step4/'; g = lambda f: (json.load(open(R + f)), json.load(open(N + f))); out = {}
def pr(k, a, b, note=''): out[k] = dict(old=a, new=b, note=note); print(k, a, '->', b, note)
for f, nm in (('p2/out_v33/h2u_v33_arb.json', 'H2'), ('p2/out_v33/h2f_result_arb.json', 'H2f'), ('p2/out_v33/h3_arb.json', 'H3/K4'), ('p2/out/t9_v32_checks.json', 'checks'), ('p2/out/t9_h6_v32.json', 'H6'),
              ('p2/out_v38/h4far_v38.json', 'H4 far'), ('p2/out_v33/h4loc_v33.json', 'H4 cone'), ('p2/out_v33/t9_cone_v33.json', 'cone'), ('p2/out/t9_lemmaO_far.json', 'Lemma O far'), ('p2/out_v38/iface/C1_ke.json', 'C1_ke'), ('p2/out_v38/iface/GS_tau1.json', 'GS'), ('p2/out_v40/hfar_assert.json', 'hfar'), ('p2/out/t9_far_v32.json', 'far'), ('p2/out_v33/t9_lemmaO_v33_arb.json', 'Lemma O cone')):
    a, b = g(f)
    def fl(o, k=''):
        if isinstance(o, dict):
            for x, y in o.items():
                if x != 'args': yield from fl(y, k + '.' + str(x))
        elif isinstance(o, list):
            for i, y in enumerate(o): yield from fl(y, f'{k}[{i}]')
        else: yield k, o
    A, B = dict(fl(a)), dict(fl(b)); bad = [k for k in B if isinstance(B[k], bool) and B[k] is not A.get(k)]
    out[nm + ' flags'] = dict(n=sum(isinstance(v, bool) for v in B.values()), changed=bad, all_ok=b.get('all_ok')); print('==', nm, out[nm + ' flags'])
    for k in B:
        if any(w in k.lower() for w in ('margin', 'with_error', 'bound', 'value', 'slack', 'thr', 'worst', 'sup')) and isinstance(B[k], (int, float)) and not isinstance(B[k], bool) and A.get(k) != B[k] and '[' not in k.split('.')[-1] and len([1 for q in out if q.startswith(nm + k.split('[')[0])]) < 14: pr(nm + k, A.get(k), B[k])
json.dump(out, open(R + 'p2/out_v42/handoff42.json', 'w'), indent=1)
