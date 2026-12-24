# [float arithmetic] closing with the REQUIRED (rounded-up) certificate values of PROOF_v2 section 10, not the sampled ones
import numpy as np
s1,s2,s4,C4,A0,N40=4.6e-14,1.25e-14,2.7e-8,2.0e10,1e-14,1e-8; nw=.27
AA=np.geomspace(1e-16,1e-10,2500)[:,None]; B=np.geomspace(1e-16,1e-10,3000)
F=np.max(s1*np.sqrt(AA*B+nw*AA**2)+(s2+3.4e-15+s1*.005)*AA-.016*AA**2-.0145*B**2); F+=1e-28   # 1e-28: zone constants (delta_e)
Y2=A0**2+F/.04; Ph=1.25*1.51**2*s4**2+s4**2/2+(1.0e-7)**2/.4
N4=np.sqrt(N40**2+2*C4*Y2*(1/.08+1/.05)+Ph/.04); print('Phi0 %.4e  Y0 %.4e  Phi4 %.3e  N4 %.4e'%(F,Y2**.5,Ph,N4))
