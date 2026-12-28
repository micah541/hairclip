#!/bin/bash
# wait.sh PIDFILE SECONDS : poll by PID only
for i in $(seq $(($2/10))); do kill -0 $(cat $1) 2>/dev/null || { echo ended; break; }; sleep 10; done
