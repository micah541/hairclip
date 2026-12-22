#!/bin/bash
# wait for PID $1, then run the chain modes given
P=$1; shift
while kill -0 $P 2>/dev/null; do sleep 5; done
exec /home/claude/s1spec/step3nl_v4c_c4repad/tools/run_chain.sh "$@"
