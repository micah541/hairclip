from handoff import *
for nm,wt in (('stored column = w* (dx pairing)',1),('stored column = F (rho pairing)',rhoq)):
    F=np.interp(Xq,FX,FV); I=lambda f: np.sum((Wq*wt*F*f)[inr])/np.sum((Wq*wt*abs(F*f))[inr])
    print(nm,'normalised pairings with psi1=p, psi2=Re nu, psi3:',[float('%.3g'%I(f)) for f in (sq['p'],(1j*sq['T']).real,psi3(Xq))])
