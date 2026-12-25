"""closing step again from the stored numbers: close_gate.py; also scan of the allowed start values"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *
import re,ast
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
T=[231.,1.73e4,2.15e6,3.71e8,8.3e10]
for A0,Y0 in ((1e-21,1e-5),(1e-20,1e-4),(1e-18,1e-3),(1e-16,1e-2),(1e-15,1e-1)):
    try: print(A0,Y0,close(A0,Y0,T,0.66919067609952,1.2030187644131683e-09,8.987703379966571e-16,4.300452449597287e-05))
    except AssertionError as e: print(A0,Y0,'no',e)
