#!/bin/bash
# negative tests on altered files -> out/negE.log ; the altered tables go to a temporary directory
cd "$(dirname "$0")/.."; D=${TMPDIR:-/tmp}/witn3negE; mkdir -p $D; : > out/negE.log
one() { # program table keys...
  p=$1; t=$2; shift 2; echo "== $p $*" >> out/negE.log; bash scripts/py.sh mut.py out/$t $D/$t "$@" > $D/keys.json || exit 1; bash scripts/py.sh $p check $D/$t $D/res.json > $D/log.txt 2>&1 || tail -1 $D/log.txt >> out/negE.log
  python3 - $D $# >> out/negE.log <<'P'
import json, sys, os
D = sys.argv[1]; ks = json.load(open(D + '/keys.json')); f = D + '/res.json'
if not os.path.exists(f): print('program stopped (assert)'); sys.exit()
r = json.load(open(f)); os.remove(f); cells = {str(a) for v in r['bad'].values() for a in v[1]}; print('all:', r['all'], '| failed clauses:', {k: v[0] for k, v in r['bad'].items()})
if sys.argv[2] == '0': print('altered', len(ks), '; NOT detected in their cell:', [k for k in ks if k.split('.')[0] not in cells])
P
}
one c6tip3.py c6tipE_table.json
for k in 300.W.0 300.W.3 300.W0.2 300.G.3.0 300.P.0 300.dd.1 300.sx 300.tb 300.dt 300.e0 300.e1 300.ew 300.ta; do one c6tip3.py c6tipE_table.json $k; done
one c6ray2.py c6ray_table.json
for k in cK.k1 cC.k2 cF.k0; do one c6cyl2.py c6cyl_table.json $k; done
echo done >> out/negE.log
