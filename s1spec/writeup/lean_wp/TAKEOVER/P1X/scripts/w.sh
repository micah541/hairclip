cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X
while pgrep -u micahw -x bash >/dev/null && kill -0 $1 2>/dev/null; do sleep 5; done
nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/fore.py > out/fore.log 2>&1
REUSE=1 nice -n 19 /home/micahw/venv/bin/python3 -I -u scripts/gate.py 95 32 3600 6 60 320 32768 1e-21 1e-5 > out/gate_95b.log 2>&1
