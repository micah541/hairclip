D=/home/claude/s1spec/step4_recheck_scratch
while kill -0 $(cat $D/queue2.pid) 2>/dev/null; do sleep 5; done
echo "start $(date)" > $D/queue3.log
N="nice -n 19 python3 -I -B"
$N atp.py $(seq 2 180) > $D/atp.log 2>&1; echo "atp rc $? $(date)" >> $D/queue3.log
for s in $(seq 6 180); do case $s in 10|20) ;; *) $N run_re2.py $s;; esac; done >> $D/re2.log 2>&1; echo "re2 done $(date)" >> $D/queue3.log
$N gam.py $(for s in $(seq 2 180); do echo $s,4; done) > $D/gam.log 2>&1; echo "gam rc $? $(date)" >> $D/queue3.log
$N run_far3.py > $D/far3.log 2>&1; echo "far3 rc $? $(date)" >> $D/queue3.log
echo ALLDONE >> $D/queue3.log
