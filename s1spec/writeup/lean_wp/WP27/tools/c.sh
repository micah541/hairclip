#!/bin/bash
# compile one P3 file via the queue; log to WP27/logs/<name>.log
f=$1; n=$(basename $f .lean)
/home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/P3/$f 4000 > /home/claude/s1spec/writeup/lean_wp/WP27/logs/$n.log 2>&1
grep -E "error|rc=" /home/claude/s1spec/writeup/lean_wp/WP27/logs/$n.log | head -40
