D=$(cd "$(dirname "$0")/.." && pwd); O=$D/out/smoke; P=$HOME/venv/bin/python3
rm -rf "$O"; cd "$D/../P1X/scripts"
nice -n 19 $P -I -B drive.py "$O" --init start=gamma0 end=96 h=5e-14 > "$D/out/smoke.log" 2>&1 &
p=$!; echo $p > "$D/out/smoke.pid"
until [ -f "$O/s_00000.json" ] || ! kill -0 $p 2>/dev/null; do sleep 2; done
sleep 25; kill -9 $p; wait $p 2>/dev/null; echo "killed during slab 1" >> "$D/out/smoke.log"
nice -n 19 $P -I -B drive.py "$O" >> "$D/out/smoke.log" 2>&1 & p=$!
until [ -f "$O/s_00000.json" -a -f "$O/s_00001.json" ] || ! kill -0 $p 2>/dev/null; do sleep 1; done
touch "$O/STOP"; wait $p; echo "rc $?" >> "$D/out/smoke.log"; echo done > "$D/out/smoke.done"
