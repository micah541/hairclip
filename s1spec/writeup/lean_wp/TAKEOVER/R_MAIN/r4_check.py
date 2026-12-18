# Recompute Lemma R cone instance R4(t) from the Lean formula lemmaR_g4_l2 (mpmath, 60 digits)
from mpmath import mp, mpf, sqrt
mp.dps = 60
Cs, Ct = mpf(468673)/1000, mpf(1034383)/1000
th, de = mpf(7)/20, mpf(3)/20
aMin = (mpf(16)/17)**2
Zq = mpf(125)/8
t = mpf(16001)/10**11
R4 = (1/(1-de))*(sqrt(Cs*Ct/(4*th*aMin))*sqrt(t) + Zq**2*Cs/(2*de)*t)
print("R4(t_hor) =", mp.nstr(R4, 15), " literal 0.366035  room rel =", mp.nstr(mpf('0.366035')/R4-1, 6))
k4 = sqrt(2)*mpf(3)/25 + sqrt(mpf('0.366035'))
print("kappa4 =", mp.nstr(k4, 12), " kappa4^2 =", mp.nstr(k4**2, 12))
