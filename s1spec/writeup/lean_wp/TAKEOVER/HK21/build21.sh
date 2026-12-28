#!/bin/bash
H=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/HK21
LOCK="/mnt/c/Users/micahw/agents/lean/SLAG master/.lake/compile.lock"
mem(){ powershell.exe -NoProfile -c "\$o=Get-CimInstance Win32_OperatingSystem; [int](\$o.FreePhysicalMemory/1024), [int](\$o.FreeVirtualMemory/1024) -join ' '" | tr -d '\r'; }
log(){ echo "- $(date '+%F %T %Z') $*" >> $H/LOG.md; }
echo $$ > $H/build21.pid
for T in CWFlow.Hairclip.All19 CWFlow.Hairclip.P2W.Main CWFlow.Hairclip.P2W2.Main CWFlow.Hairclip.P2W3.Main; do
  until mkdir "$LOCK" 2>/dev/null; do sleep 20; done
  log "lock taken for $T (build21.sh pid $$)"
  while true; do m=$(mem); c=${m#* }; [ "$c" -ge 6000 ] && break; sleep 60; done
  log "START $T (free phys/commit MB $m)"
  s=$(date +%s)
  cmd.exe /c "cd /d C:\\Users\\micahw\\hairclip\\lean && set LEAN_NUM_THREADS=1&& start /belownormal /wait /b C:\\Users\\micahw\\.elan\\bin\\lake.exe build $T > C:\\Users\\micahw\\hairclip\\lean\\.lake\\hk21_$T.log 2>&1" >/dev/null 2>&1
  rc=$?
  rmdir "$LOCK" 2>/dev/null; log "lock released"
  cp /mnt/c/Users/micahw/hairclip/lean/.lake/hk21_$T.log $H/$T.build.log
  last=$(tail -1 $H/$T.build.log | tr -d '\r')
  log "END $T rc=$rc elapsed $(( $(date +%s)-s )) s; last: $last"
  if ! grep -q "Build completed successfully" $H/$T.build.log; then log "FAILED $T - stopping"; echo FAIL > $H/rc.txt; exit 1; fi
done
echo OK > $H/rc.txt; log "ALL DONE"
