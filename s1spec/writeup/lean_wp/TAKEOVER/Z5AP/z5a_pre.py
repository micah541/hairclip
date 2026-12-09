"""Z5AP exact pre-checks (Fractions) for the cone regime of h6GeomCone_v2_statement.
nice 19; RSS watchdog (800 MB) via resource limit."""
import resource, json
resource.setrlimit(resource.RLIMIT_AS, (800*2**20, 800*2**20))
from fractions import Fraction as Fr
F=lambda s: Fr(str(s))
AX300,AXc,AX490=F('0.07357'),F('0.09308'),F('0.1228')
d0c,d0f=F('0.00227'),F('0.00093'); s0=F('0.08'); H=F('37.6135')
cosLo=lambda A: 1-A*A/2
reg=lambda L,A,d0: L*(cosLo(A)-(s0+d0)*A)
h300,h380,h490=reg(50,AX300,d0c),reg(50,AXc,d0c),reg(113,AX490,d0f)
R={}
def chk(name,cond,val=None):
    R[name]=(bool(cond), None if val is None else float(val)); assert cond,name
chk('H_eq',H==(d0c+F(3)/4)*50)
chk('ylow',300-150-H*AXc>=146, 300-150-H*AXc)
chk('yhigh',380+150+H*AXc<=490+h490, 380+150+H*AXc)
chk('cut300lo',300-h300<=252,300-h300); chk('cut300hi',340<=300+h300)
chk('cut380lo',380-h380<=340); chk('cut380hi',420<=380+h380); chk('cut490lo',490-h490<=420)
den=cosLo(AXc)-AXc/4
chk('len300',88/den<=100,88/den); chk('len380',80/den<=85,80/den)
x420=(F(420)-380)/50-(H/50)*AXc
chk('len490',50*(3-x420)<=115,50*(3-x420))
# chart-arc membership at t1: |dy|(1+A/2) < X*Lrel
A=max(AXc,AX300,AX490)
chk('arc_cone',80*(1+A/2)<150); chk('arc_C420',120*(1+AXc/2)<150,120*(1+AXc/2))
chk('arc_m420',70*(1+AX490/2)<=F('169.5'),70*(1+AX490/2))
# meet gap: (H + 0.08*3*50)*0.16 < (X_m-1.5) L_m
chk('gap_cone',(H+12)*F('0.16')<F('1.5')*50); chk('gap_far',(H+12)*F('0.16')<F('0.5')*113)
# drift: Re r >= 0.987 from |Im r|<=0.16
chk('re987',F('0.987')**2+F('0.16')**2<=1)
kap=F('0.987')-s0*F('0.16')
dxc,dxf=d0c*F('0.16')/kap,d0f*F('0.16')/kap
chk('dx_cone',dxc<=F('3.73e-4'),dxc); chk('dx_far',dxf<=F('1.53e-4'),dxf)
chk('ang_cone',F('0.03')*F('3.73e-4')<=F('1.6e-5')); chk('ang_far',F('0.04')*F('1.53e-4')<=F('1.6e-5'))
# curvature drift: n3*sqrt(dx) <= 8e-5 (cone, ratio 1); (50/113)*n3*sqrt(dx) <= 8e-5 (far): via squares
chk('curv_cone',F('0.004')**2*F('3.73e-4')<=F('8e-5')**2)
chk('curv_far',(F(50)/113)**2*F('0.004')**2*F('1.53e-4')<=F('8e-5')**2)
# frame change angle: arctan(sm)+beta<pi/2, beta=arcsin 0.16 < 0.161; sm <= 0.0876 -> arctan <= 0.0876
chk('beta',F('0.0876')+F('0.161')<F('1.57'))
# x_e interior: x' - dx > -X_m  (|x'|<=1)
chk('xe_int', 1+dxc < 2)

# assembly numbers (ConeFinal/ConeThm)
chk('kappa97', cosLo(AXc)-AXc/4 >= F('0.97'), cosLo(AXc)-AXc/4)
chk('len300_485', 50*F(88)/F('48.5') <= 100, 50*F(88)/F('48.5'))
chk('len380_485', 50*F(80)/F('48.5') <= 85, 50*F(80)/F('48.5'))
chk('x420_07', 50*(F('0.7')+F('0.75227')*AXc) < 40, 50*(F('0.7')+F('0.75227')*AXc))
chk('len490_07', 50*(3-F('0.7')) <= 115)
chk('psi_end', 50*(3*cosLo(AXc)-F('0.75227')*AXc) >= 145, 50*(3*cosLo(AXc)-F('0.75227')*AXc))
chk('cut_range', max(abs(252-380),abs(420-300)) <= 145)
chk('H_g', F('37.6135') == 50*F('0.75227'))
chk('low146', 300-(150+H*AXc) >= 146)
chk('dAc', F('0.007481')+F('1.6e-5') == F('0.007497'))
chk('dA_cone', F('0.007481')+F('0.03')*F('3.73e-4') <= F('0.007497'))
chk('dA_far', F('0.0043727')+F('0.04')*F('1.53e-4') <= F('0.007497'))
chk('dK_cone', F('0.03956')+F('0.004')*F('0.02') <= F('0.03964'))
chk('dK_far', F(50)/113*(F('0.038095')+F('0.004')*F('0.0124')) <= F('0.03964'))
chk('sq373', F('0.02')**2 >= F('3.73e-4')); chk('sq153', F('0.0124')**2 >= F('1.53e-4'))
chk('trat_cone', 1/(F(50)**4*(1-F(4)/10**6)) <= F('1.6001e-7')); chk('trat_far', 1/(F(113)**4*(1-F(4)/10**6)) <= F('6.134e-9'))
json.dump({k:v for k,v in R.items()},open('z5a_pre.json','w'),indent=1)
print('ALL PASS', len(R))
