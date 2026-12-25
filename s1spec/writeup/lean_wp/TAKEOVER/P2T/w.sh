#!/usr/bin/env bash
# w.sh X Y ... : compile in order, stop at the first failure (start detached: setsid nohup bash w.sh ... &). Never wrap in `timeout`:
# the Windows side keeps running and its output is lost (then read hc_tools/out_<pid>.txt).
D=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T
echo $$ > $D/raw/pid; rm -f $D/raw/STATE
for x in "$@"; do echo "$x" > $D/raw/CUR; bash $D/run.sh $x; grep -q 'rc=0' $D/raw/$x.log || { echo "FAIL $x" > $D/raw/STATE; exit 1; }; done; echo "DONE $*" > $D/raw/STATE
