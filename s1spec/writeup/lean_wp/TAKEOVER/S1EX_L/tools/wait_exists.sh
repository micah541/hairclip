#!/usr/bin/env bash
# waits (max $1 s) for TailMain.olean newer than TailCore/TailTube sources, then compiles Exists
R=/mnt/c/Users/micahw/hairclip; O=$R/lean/.lake/build/lib/lean/CWFlow/Hairclip/S1Ex; S=$R/lean/CWFlow/Hairclip/S1Ex
for ((i=0;i<$1;i+=15)); do
 if [ -f $O/TailMain.olean ] && [ $O/TailMain.olean -nt $S/TailMain.lean ] && [ $O/TailCore.olean -nt $S/TailCore.lean ] && [ $O/TailMain.olean -nt $O/TailTube.olean ] && [ $O/TailTube.olean -nt $O/TailCore.olean ]; then sleep 5; bash $R/s1spec/writeup/lean_wp/TAKEOVER/S1EX_L/tools/cq.sh Exists; exit; fi; sleep 15; done; echo TIMEOUT
