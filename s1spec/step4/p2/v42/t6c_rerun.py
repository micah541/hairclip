"""t6c_rerun.py TAG KNOTS(0|1) SLABS: reruns p2/t6c/runc.py (residual r, (SE) correction, jets of the corrected base) unmodified into the scratch overlay"""
import sys; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42')
from ns42 import *
n = NS(sys.argv[1], sys.argv[2] == '1', keep=True); o = P2 + '/t6c/out_v42'
n.go('t6c runc ' + sys.argv[3], ['python3', '-I', '-B', 'runc.py', '--slabs', sys.argv[3], '--out', o], P2 + '/t6c')
