#!/bin/bash
# run.sh NAME ARGS...
D=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1FIN; n=$1; shift; tag=$1
cd $D; setsid nohup nice -n 19 ~/venv/bin/python3 -I -B -c "import sys; sys.path.insert(0,'$D/scripts'); sys.argv=['$n']+sys.argv[1:]; exec(compile(open('$D/scripts/$n.py').read(),'$n','exec'))" "$@" >> out/$n.log 2>&1 < /dev/null &
echo $! > $D/tmp/$n.pid
