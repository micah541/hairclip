#!/bin/bash
# enlarged S1 hulls (REDUX item 3), one process after the other; output only in REDUX/out (guarded in hull_infl.py)
cd "$(dirname "$0")"; L=log/hull
/tmp/claude-1000/py scripts/hull_infl.py 1e-7 tau1 > ${L}_tau1.log 2>&1
while read tk ref; do
 H1REF=$ref /tmp/claude-1000/py scripts/hull_infl.py 1e-7 h1 p$tk > ${L}_h1_p$tk.log 2>&1
done <<X
$(python3 -I -c "
a = (1.04655427e-4, 0.99999491111, -1.17386340e-4); b = (1.00712248e-4, 0.99999510274, -1.12963590e-4)
for k in (0, 5, 10, 15):
    t = -1 + (2 * k + 1) / 16; f = (t + 1) / 1.9990234375
    print(t, ','.join(repr(x + f * (y - x)) for x, y in zip(a, b)))")
X
date > ${L}.done
