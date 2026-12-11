"""U_GATE: H6 / ray_to_cyl numbers (gate g_prim.h6_rows) at candidate BhFine values; consumer literals checked."""
import sys, json; sys.path.insert(0, 'base'); sys.dont_write_bytecode = True
from common import Q, A, upf
import g_zone3 as GZ, g_prim as GPR
S3 = GZ.setup()
C = {'current': ('4.87165e-6', '2.62614e-4', '0.02582'),
     'cur_zone3_grid0.0025': ('4.87166e-6', '2.62614e-4', '0.02582'),
     'padD2_grid0.0025': ('4.87187e-6', '2.62661e-4', '0.0258611'),
     'padD2_numU_sweeps': ('4.87181e-6', '2.62654e-4', '0.0258572'),
     'padD2_grid0.01': ('4.87276e-6', '2.62746e-4', '0.0259046')}
LIT2 = {'U23a': '0.046957', 'U23b': '0.10151', 'U23c': '0.047685', 'U23d': '0.054146'}
out = {}
for nm, bf in C.items():
    rr = GPR.h6_rows(S3, [A(Q(x)) for x in bf], None)
    d = {}
    for r in rr:
        d[r['id']] = dict(upper=r['upper'], lean_lit=r['literal'], room=r['room'], status=r['status'])
        if r['id'] in LIT2: d[r['id']]['room_vs_H6_consumer_literal_' + LIT2[r['id']]] = float(Q(LIT2[r['id']])) / r['upper']
    out[nm] = dict(BhFine=bf, rows=d)
json.dump(out, open('../out/h6_probe.json', 'w'), indent=1, sort_keys=True)
for nm, v in out.items():
    print(nm, v['BhFine'], {k: (round(x['upper'], 9), x['status'], round(x['room'], 7)) for k, x in v['rows'].items() if k.startswith('U23')})
