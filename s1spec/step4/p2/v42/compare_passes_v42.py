"""compare two v42 manifests apart from timing fields (stage 'seconds' and 'log.sha256'); writes out_v42/double_run_v42.json.
usage: python3 -I -B compare_passes_v42.py A.json B.json"""
import sys, json, hashlib
def strip(m):
    m = json.loads(json.dumps(m))
    for P in m['stages']:
        P.pop('seconds', None)
        if isinstance(P.get('log'), dict): P['log'].pop('sha256', None)
    return m
a, b = (json.load(open(p)) for p in sys.argv[1:3])
ca, cb = (json.dumps(strip(x), indent=1, sort_keys=True).encode() for x in (a, b))
ok = ca == cb
res = dict(a=sys.argv[1], b=sys.argv[2], sha256_raw=[hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in sys.argv[1:3]],
           sha256_without_timing=[hashlib.sha256(ca).hexdigest(), hashlib.sha256(cb).hexdigest()], identical_apart_from_timing=ok,
           timing_fields='stages[*].seconds, stages[*].log.sha256')
json.dump(res, open('/home/claude/s1spec/step4/p2/out_v42/double_run_v42.json', 'w'), indent=1)
print(json.dumps(res, indent=1)); sys.exit(0 if ok else 1)
