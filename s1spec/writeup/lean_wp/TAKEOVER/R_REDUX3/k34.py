import os,sys; os.chdir('R_REDUX2'); g={}
exec(open('lib.py').read(),g); import numpy as np
xs=np.array([16.25,20,26,30,34.25,40,50.]); a=g['km'](xs)[0]
n={'__name__':'x'}; src=open('nl0own.py').read(); src=src[:src.index('# adjoint profile')]; sys.argv=['x','none']; exec(src,n)
for x,k in zip(xs,a):
    try: v=n['prof'](str(x),1)[0][0]; print(x,'float lib',k,'300-bit Taylor',v.str(8),'ratio',k/float(v))
    except Exception as e: print(x,k,e)
sys.path.insert(0,'../S1FINE/scripts')
