#!/bin/bash
export OPENBLAS_NUM_THREADS=1; N="nice -n 19 python3 -I"; W="import sys;sys.path.insert(0,'.');"
$N conv.py > out/conv.txt 2>&1
$N -c "$W exec(open('frame_res.py').read())" > out/frame_res.txt 2>&1
$N -c "$W exec(open('handx.py').read())" > out/handx.txt 2>&1
for t in M1 M3 M2x2 T7; do /usr/bin/env $N -c "$W sys.argv=['x','$t'];exec(open('embed.py').read())" > out/embed_$t.txt 2>&1; done
echo done > out/post.done
