cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
while kill -0 $(cat out/g3.pid) 2>/dev/null; do sleep 3; done
P="nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py"
FINE=1e-4 $P -1 60 7800 13 40 400 32768 0 0 1e-13 > out/gate_-1.log 2>&1
