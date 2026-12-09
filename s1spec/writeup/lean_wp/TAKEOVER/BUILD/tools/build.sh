#!/bin/bash
# usage: build.sh <logname> <minFreeCommitMB> <targets...>
R=/home/claude/s1spec/writeup/lean_wp/TAKEOVER/BUILD
name=$1; minmb=$2; shift 2
mem(){ powershell.exe -NoProfile -c "\$o=Get-CimInstance Win32_OperatingSystem; [int](\$o.FreePhysicalMemory/1024), [int](\$o.FreeVirtualMemory/1024) -join ' '" | tr -d '\r'; }
while true; do m=$(mem); c=${m#* }; [ "$c" -ge "$minmb" ] && break; echo "$(date '+%F %T') waiting free commit $c < $minmb (phys/commit $m)" >> $R/logs/$name.wait; sleep 60; done
touch $R/tools/marker_$name
echo "- $(date '+%F %T %Z') START build $name targets: $* (free phys/commit MB: $m)" >> $R/LOG.md
s=$(date +%s)
cmd.exe /c "cd /d C:\\Users\\micahw\\hairclip\\lean && set LEAN_NUM_THREADS=1&& start /belownormal /wait /b C:\\Users\\micahw\\.elan\\bin\\lake.exe build $* > C:\\Users\\micahw\\hairclip\\lean\\.lake\\$name.log 2>&1" >/dev/null 2>&1
rc=$?
e=$(date +%s)
cp /mnt/c/Users/micahw/hairclip/lean/.lake/$name.log $R/logs/
w=$(cd /mnt/c/Users/micahw/agents/lean; find CWFlow/.lake/packages/*/.lake MM/.lake -newer $R/tools/marker_$name 2>/dev/null | wc -l)
echo "- $(date '+%F %T %Z') END build $name rc=$rc elapsed $((e-s)) s; last line: $(tail -1 $R/logs/$name.log | tr -d '\r'); files newer than start in CWFlow/.lake/packages/*/.lake + MM/.lake: $w" >> $R/LOG.md
