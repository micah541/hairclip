#!/bin/bash
# negative tests on altered files -> out/neg.log ; the altered tables go to a temporary directory
cd "$(dirname "$0")/.."; D=${TMPDIR:-/tmp}/witn3neg; mkdir -p $D; : > out/neg.log
one() { # program table keys...
  p=$1; t=$2; shift 2; echo "== $p $*" >> out/neg.log; bash scripts/py.sh mut.py out/$t $D/$t "$@" > $D/keys.json || exit 1; bash scripts/py.sh $p check $D/$t $D/res.json > $D/log.txt 2>&1 || tail -1 $D/log.txt >> out/neg.log
  python3 - $D $# >> out/neg.log <<'P'
import json, sys, os
D = sys.argv[1]; ks = json.load(open(D + '/keys.json')); f = D + '/res.json'
if not os.path.exists(f): print('program stopped (assert)'); sys.exit()
r = json.load(open(f)); os.remove(f); cells = {str(a) for v in r['bad'].values() for a in v[1]}; print('all:', r['all'], '| failed clauses:', {k: v[0] for k, v in r['bad'].items()})
if sys.argv[2] == '0': print('altered', len(ks), '; NOT detected in their cell:', [k for k in ks if k.split('.')[0] not in cells])
P
}
one c6tip2.py c6tip_table.json
for k in q0.0 q0.1 q0.2 A.0.0 A.2.2 rn.500 rn.960 t.300; do one c6tip2.py c6tip_table.json $k; done
one c6ray2.py c6ray_table.json
for k in psi mc dgm X0 XL X1 Y.100 h3.300.C h3.300.s; do one c6ray2.py c6ray_table.json $k; done
for f in cK cC cF; do for k in k0 k1 k2 kb.0 kb.3 m s e3 r0 r1 Q kappa0 kappa1 kappa2 a G; do one c6cyl2.py c6cyl_table.json $f.$k; done; done
one c7c.py c7_table.json
one c7c.py c7_table.json x.3000
echo done >> out/neg.log
