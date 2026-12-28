cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
while kill -0 $(cat out/g4.pid) 2>/dev/null; do sleep 3; done
Q=64 FINE=3e-4 nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py 95 36 3800 7 60 320 32768 2.7e-21 1e-5 > out/gate_95.log 2>&1
