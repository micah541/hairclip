#!/bin/bash
# usage: neg2.sh TMPDIR      padded numbers reduced by 0.2 %
cd "$(dirname "$0")"; O=$(cd ../out; pwd); T=$1; P="bash py.sh"
neg() { p=$1; t=$2; shift 2; for k in "$@"; do python3 -I -B mut2.py $O/$t $T/neg.json $k; echo "== $p $k"; $P $p.py check $T/neg.json $T/negr.json 2>&1 | grep -v '^[0-9.]* s$' | tail -1 | cut -c1-200; done; }
{ neg c6tip4 c6tipG_table.json P.300.r P.300.eps.0 P.300.eps.1 P.300.eps.2 P.300.tau P.300.eg 300.eps 300.eps0_ 300.Dr 300.Vm 300.dt 300.e0 300.ta 300.dd.2 300.P.0 300.W0.3 300.G.3.1 300.W.2 300.M.1 300.mF.0 300.I.0.1.r 300.c0.3
neg c6ray3 c6rayG_table.json P.500.r P.500.eps.3 P.500.eg P.500.tau 300.mr.3 300.K.1 300.u.0 psi
neg c6cyl3 c6cylG_table.json cC.kb.1
neg c7d c7G_table.json 40.S0 80.S4; } > $O/negG2.log 2>&1
echo NEG2DONE
