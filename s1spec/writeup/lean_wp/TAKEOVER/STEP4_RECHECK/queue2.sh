D=/home/claude/s1spec/step4_recheck_scratch
R(){ echo "$1 start $(date)" >> $D/queue2.log; nice -n 19 python3 -I -B "${@:2}" > $D/$1.log 2>&1; echo "$1 rc $? $(date)" >> $D/queue2.log; }
R coer2 run_coer2.py 2 180
R gard2 run_gard2.py 2 180
R tip tipjets.py 2 180 4
R far run_far.py
R farg run_farg.py
R c3 run_c3.py
echo ALLDONE >> $D/queue2.log
