#!/bin/bash
# compile one Cells file via lq.sh 4000; full log to WP22S/logs/<name>.log; print rc and error lines
n=$1; L=/home/claude/s1spec/writeup/lean_wp/WP22S/logs/$n.log
cd /mnt/c/Users/micahw/agents/lean/CWFlow && /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/Cells/$n.lean 4000 2>&1 | grep -v "lock busy" > $L
grep "rc=" $L; grep -A${2:-6} "error" $L | head -${3:-80}
