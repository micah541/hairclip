cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
P="nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py"
$P 47 52 1250 10 60 400 8192 1e-43 1e-28 > out/gate_47.log 2>&1
$P 48 52 1250 10 60 400 8192 1e-43 1e-28 chain > out/gate_48.log 2>&1
Q=64 FINE=3e-4 REUSE=1 $P 95 32 3600 6 60 320 32768 2.7e-21 1e-5 > out/gate_95b.log 2>&1
