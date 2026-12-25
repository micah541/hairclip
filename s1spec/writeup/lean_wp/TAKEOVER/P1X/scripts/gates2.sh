cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
while kill -0 $(cat out/gates.pid) 2>/dev/null; do sleep 5; done
P="nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py"
$P 47 40 900 7 60 320 8192 1e-36 1e-24 > out/gate_47.log 2>&1
$P 48 40 1000 7 60 320 8192 1e-36 1e-24 chain > out/gate_48.log 2>&1
