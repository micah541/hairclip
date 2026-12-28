cd "$(dirname "$0")"; P=/tmp/claude-1000/py
$P s4prof.py run1 > ../log/s4prof1.log 2>&1; $P s4prof.py run2 > ../log/s4prof2.log 2>&1; $P s4prof.py negk neg > ../log/s4prof3.log 2>&1
$P rdx_cells.py neg neg > ../log/cells_neg.log 2>&1
echo DONE > ../log/misc.done
