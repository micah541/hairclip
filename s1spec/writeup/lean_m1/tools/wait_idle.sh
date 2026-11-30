#!/usr/bin/env bash
# wait until no lean.exe/lake.exe for 2 consecutive checks (60 s apart) and free commit > $1 MB
need=${1:-4000}; ok=0
while true; do
  n=$(tasklist.exe 2>/dev/null | tr -d '\r' | grep -c -i -E "^(lean|lake)\.exe")
  c=$(cd /mnt/c/Users/micahw && cmd.exe /c "python C:\\Users\\micahw\\AppData\\Local\\Temp\\m1v2\\mem.py" 2>/dev/null | tr -d '\r' | awk '{print $2}')
  if [ "$n" = "0" ] && [ "${c:-0}" -gt "$need" ]; then ok=$((ok+1)); else ok=0; fi
  echo "$(date +%T) lean/lake=$n commit_free=$c ok=$ok"
  [ $ok -ge 2 ] && exit 0
  sleep 60
done
