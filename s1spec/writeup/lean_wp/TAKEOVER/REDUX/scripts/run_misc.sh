cd "$(dirname "$0")"; P=/tmp/claude-1000/py
$P id_kernel.py run1 > ../log/idk1.log 2>&1; cp ../out/id_kernel.json ../out/id_kernel_run1.json
$P id_kernel.py run2 > ../log/idk2.log 2>&1; $P id_kernel.py neg > ../log/idkneg.log 2>&1
(cd .; export INDEP_OUT=../REDUX/outneg NEG=1; for t in "launch" closed gamma1 tails "sweep inn 0 400" "sweep rs 0 400" "sweep E 0 400" "sweep X 0 400"; do $P rdx_numu.py $t; done) > ../log/numuneg.log 2>&1
$P s4prof.py run1 > ../log/s4prof1.log 2>&1; $P s4prof.py run2 > ../log/s4prof2.log 2>&1; $P s4prof.py negk neg > ../log/s4prof3.log 2>&1
echo DONE > ../log/misc.done
