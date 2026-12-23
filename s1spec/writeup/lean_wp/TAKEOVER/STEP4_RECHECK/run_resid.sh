for s in 2 3 4 10 40 100 150 180; do NQ=14 nice -n 19 python3 -I -B resid.py $s 255 -1 -.97 -.9 -.8 -.65 -.5 -.3 -.1 .1 .3 .5 .7 .85 .95 1; done
