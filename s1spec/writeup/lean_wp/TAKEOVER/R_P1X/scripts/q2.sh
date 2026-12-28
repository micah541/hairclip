cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X
while kill -0 $(cat out/q1.pid) 2>/dev/null; do sleep 5; done
P="nice -n 19 /home/micahw/venv/bin/python3 -I -B -u"
$P scripts/decay_t.py > out/decay_t.log 2>&1
$P scripts/res_grad.py 1e-9 1.7 60 3600 1e-56 > out/res_grad.log 2>&1
