D=/home/claude/s1spec/step4_recheck_scratch
while kill -0 $(cat $D/resid.pid) 2>/dev/null; do sleep 5; done
R(){ echo "$1 start $(date)" >> $D/queue.log; nice -n 19 python3 -I -B "${@:2}" > $D/$1.log 2>&1; echo "$1 rc $? $(date)" >> $D/queue.log; }
R coer run_coer.py 41 180
R c3 run_c3.py
R farg run_farg.py
R far run_far.py
R gard run_gard.py 2 180
R tip tipjets.py 2 180 4
R coer2 run_coer.py 2 40
