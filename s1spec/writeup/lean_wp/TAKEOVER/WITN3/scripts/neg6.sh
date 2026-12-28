#!/bin/bash
# usage: neg6.sh TMPDIR      round 4: padded numbers reduced by 0.2 % (mut2.py) or one digit changed (mut.py, centres and coefficients); all must fail
cd "$(dirname "$0")"; O=$(cd ../out; pwd); T=$1; P="bash py.sh"
neg() { m=$1; p=$2; t=$3; shift 3; for k in "$@"; do python3 -I -B $m $O/$t $T/neg.json $k >/dev/null; echo "== $p $k"; $P $p.py check $T/neg.json $T/negr.json 2>&1 | grep -v '^[0-9.]* s$' | tail -1 | cut -c1-200; done; }
{ neg mut2.py c6tip5 c6tipH_table.json 300.tb 300.P.0 300.P.1 300.P.2 300.P.3 300.W0.0 300.W0.1 300.W0.2 300.W0.3 700.W0.3 300.G.1.0 300.G.2.1 300.G.3.2 300.G.3.3 300.W.2 300.M.1 300.eps P.300.eps.1
neg mut.py c6tip5 c6tipH_table.json 300.X.0 300.X.2 300.V.0 300.V.3 P.300.c.2 q0.2
neg mut2.py c6ray4 c6rayH_table.json 300.K.1 300.u.0 psi
neg mut2.py c6cyl4 c6cylH_table.json cC.k1 cK.kb.1
neg mut2.py c7e c7H_table.json 40.V0 80.V4; } > $O/negH.log 2>&1
echo NEG6DONE
