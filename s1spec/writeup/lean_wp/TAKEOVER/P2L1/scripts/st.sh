#!/usr/bin/env bash
# st.sh <sec>: wait at most that long for the queue; then list rc of recent files and the errors of the newest result (short)
T=$(cd "$(dirname "$0")/.." && pwd)
for ((i=0;i<$1;i+=5)); do kill -0 $(cat $T/raw/run.pid) 2>/dev/null || break; sleep 5; done
kill -0 $(cat $T/raw/run.pid) 2>/dev/null && echo "[running]"
for f in $(ls -t $T/raw/q_*.txt | head -4); do echo "$(basename $f) $(date -r $f +%H:%M) $(grep -o 'rc=[0-9]*.*time=[0-9]*s' $f)"; done
n=$(ls -t $T/raw/q_*.txt | head -1); n=$(basename $n .txt); L=$T/raw/${n#q_}.log
grep -q "error" $L && awk '/error/{print "-----";c=9} /^⊢/{print;g=4;next} c>0{print substr($0,1,330);c--} g>0{print substr($0,1,330);g--}' $L | head -${N:-110}
exit 0
