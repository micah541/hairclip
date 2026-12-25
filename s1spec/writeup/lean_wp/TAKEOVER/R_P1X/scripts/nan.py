import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from cert import *
setprec(200); C=[[arb(1)/(n+1)**9/(k+1)**9 for n in range(20)] for k in range(9)]
print('clean',residual2(C,1e-6)); C[2][3]=arb('nan'); print('one NaN centre coefficient',residual2(C,1e-6)); C[2][3]=arb(0,'inf'); print('one infinite ball',residual2(C,1e-6))
