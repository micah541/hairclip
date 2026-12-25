cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
P="nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py"
$P 48 48 1000 8 60 320 8192 1e-36 1e-24 > out/gate_48.log 2>&1
$P 95 32 3600 6 60 320 32768 1e-21 1e-5 > out/gate_95.log 2>&1
$P -1 48 6200 9 40 400 32768 0 0 1e-13 > out/gate_-1.log 2>&1
