#!/bin/bash
# round 3: make (twice, compared), check (twice, compared), negative tests of the tables with a position chain.   usage: run_G.sh TMPDIR
cd "$(dirname "$0")"; O=$(cd ../out; pwd); T=$1; P="bash py.sh"
for m in tip:c6tip4 ray:c6ray3 cyl:c6cyl3; do n=${m%%:*}; p=${m##*:}
 $P $p.py make $T/c6${n}G_2.json >/dev/null 2>&1; cmp $T/c6${n}G_2.json $O/c6${n}G_table.json && echo "$n table: second make identical"
 for i in 1 2; do $P $p.py check $O/c6${n}G_table.json $T/c6${n}G_c$i.json | head -1; done
 cmp $T/c6${n}G_c1.json $T/c6${n}G_c2.json && cp $T/c6${n}G_c1.json $O/c6${n}G_check.json && echo "$n check: two runs identical"; done
neg() { p=$1; t=$2; shift 2; for k in "$@"; do python3 -I -B mut.py $O/$t $T/neg.json $k >/dev/null; echo "== $p $k"; $P $p.py check $T/neg.json $T/negr.json 2>&1 | grep -v '^[0-9.]* s$' | tail -1 | cut -c1-300; done; }
{ neg c6tip4 c6tipG_table.json P.300.x P.300.m P.300.h P.300.c.0 P.300.c.3 P.300.Gx P.300.Gy P.300.r P.300.eps.0 P.300.eps.1 P.300.eps.2 P.300.tau P.300.eg 300.eps 300.eps0_ 300.Dr 300.Vm 300.dt 300.e0 300.ta 300.sx 300.dd.2 300.P.0 300.W0.3 300.G.3.1 300.c0.3 300.del
neg c6ray3 c6rayG_table.json P.200.x P.500.m P.500.c.2 P.500.Gx P.500.r P.500.eps.3 P.500.eg P.500.tau 300.mr.3 300.d.0 psi
neg c6cyl3 c6cylG_table.json cK.k1 cF.k0; } > $O/negG.log 2>&1
echo done
