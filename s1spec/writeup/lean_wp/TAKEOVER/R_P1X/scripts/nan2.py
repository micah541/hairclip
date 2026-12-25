import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/snap')
from core2 import *
setprec(200); C=[[arb(1)/(n+1)**9/(k+1)**9 for n in range(20)] for k in range(9)]; w={0:1e-30,3:1e300}
a=residual3(C,arb('1e-6'),w); b=residual2(C,1e-6); print('clean residual3',a[0],'residual2',b[0])
C[2][3]=arb('nan'); r=residual3(C,arb('1e-6'),w); print('NaN coefficient residual3',r[0]); finite(r[0][0],r[0][3]); print('finite() accepts it')
try: print('sups',sups(C)[1])
except Exception as e: print('sups raises',repr(e))
