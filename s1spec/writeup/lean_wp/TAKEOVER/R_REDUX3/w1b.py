"""actual quotient (ac(b)-ac(0))/b for ALIN_AB, W1B, BB, W1B clause as typed"""
import sys; src=open('R_REDUX3/e0t_run.py').read(); sys.argv=['x','none']; exec(src)
x=np.linspace(0,xC0,6001); C=Ctx(x)
for n,f in(('ALIN_AB',lambda z:C.ac(z,0,2)+C.ac(z,2,0)),('ALIN_W1B',lambda z:C.ac(z,1,2)+C.ac(z,2,1)),('ALIN_BB',lambda z:C.ac(z,2,2))):
    print(n,'max |f(b)|/|b|:',max(abs(f(b+0j).real/b).max() for b in(-1e-3,-5e-4,-1e-4,1e-4,5e-4,1e-3)),'lit',lc[n])
