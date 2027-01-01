"""R_REDUX2/e0t.py (previous reviewer's float evaluator from the Lean text), with an accurate tail of k"""
import os,sys; os.chdir('R_REDUX2'); sys.path.insert(0,'.'); src=open('e0t.py').read().replace('from lib import *',"exec(open('lib.py').read())\n_km=km\n"+'''def km(x):
    o=_km(x); s=np.asarray(x,float)+stip; T=s>Sx; z=np.maximum(s,1e-3); r=(z/4)**(1/3)+1/(3*z); dr=(z/4)**(-2/3)/12-1/(3*z*z); k=o[0]*np.where(T,(Sx/z)**(1/3),1.); o[0]=k; o[1]=np.where(T,-k*r,o[1]); o[2]=np.where(T,4*k*(r*r-dr),o[2]); return o
''')
exec(src)
