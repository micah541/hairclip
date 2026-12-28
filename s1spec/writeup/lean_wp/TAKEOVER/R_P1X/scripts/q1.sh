cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X
P="nice -n 19 /home/micahw/venv/bin/python3 -I -B -u"
$P scripts/e1.py 47 8192 312 400 > out/e1_47.log 2>&1
$P scripts/e2.py 47 0 32 0.3333 32768 0.0003 > out/e2_47.log 2>&1
$P scripts/res_probe.py 72 .3 44 700 1e-42 > out/res_72.log 2>&1
$P scripts/res_probe.py 1 .3 60 2300 1e-57 > out/res_1.log 2>&1
$P scripts/res_probe.py 90 .3 40 2600 1e-30 > out/res_90.log 2>&1

