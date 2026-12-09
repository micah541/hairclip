from fractions import Fraction as F
import json, math
d=json.load(open('/home/claude/s1spec/step3nl_v4c_hjw/out/hjw_export.json'))
oU=d['optionU']; tl=d['tail']
aU=F('1.6000000000000001e-4'); LU=F('2.8180157518940013e-15'); r1U=F('1.387143031e-2')
aT=F('3.6845925283608938e-5'); LT=F('2.8356286606946663e-15'); r1T=F('-2.67665966e-3')
PhiU=F('8.399862488e-17'); PhiT=F('2.398583036e-18')
def fu(x): return math.nextafter(x, math.inf)
print('aU<=double', aU<=F(oU['alpha_up']), 'aU<=fu(double)', aU<=F(fu(oU['alpha_up'])), float(aU/F(oU['alpha_up'])-1))
print('LU<=double', LU<=F(oU['Ly_hi']))
print('r1U>=raw', r1U>=F(d['optionU']['r1']) if 'r1' in oU else oU.keys())
print('aT<=double a*', aT<=F(tl['a_star']), 'LT<=anchor hi', LT<=F(tl['anchor_Ly_hi']))
print([k for k in tl.keys()]); print([k for k in oU.keys()])
for k in ('r1_star','r1'):
    if k in tl: print(k, tl[k], r1T>=F(tl[k]))
print('PhiU>=exact', PhiU>=F(oU['Phi_exact']), float(F(oU['Phi_exact'])/PhiU-1))
print('PhiT>=exact', PhiT>=F(tl['Phi_star_exact']), float(F(tl['Phi_star_exact'])/PhiT-1))
# is Phi_exact evaluated at alpha >= aU (Lean literal)?
print('Phi_exact_alpha >= aU', F(oU['Phi_exact_alpha'])>=aU, 'tail alpha >= aT', F(tl['Phi_star_exact_alpha'])>=aT)
kap=F('6.95385251358487815108266e2'); N=F('2.8075531294006589e-15')
print('kappa^2 N <= aT^2', kap**2*N<=aT**2, 'rel room', float(1-kap**2*N/aT**2))
twoC=F('5.304e-26'); print('N+2C<=LT',N+twoC<=LT,'N+2C<=LU',N+twoC<=LU, float((N+twoC)/LU))
print('peak^2 vs LU', float(F('5.3085e-8')**2/LU-1))
# thin rows
p=F(5123,5000); cU=F(816,625); a1=F(3,20000)
x=p*cU*a1*350*F('1.202'); print('seg Z1', float((F('0.52')+x)/F('0.61')), 'p cU a1 420.7<=0.09', x<=F('0.09'), float(x))
print('seg Z0', float((F('0.16')+F('1.46343e-8')*350*F('1.202'))/F('0.161')))
print('1.202^32>=350', F('1.202')**32>=350, float(F('1.202')**32), 'p-1<=1/32', p-1<=F(1,32))
pk=F('5.3085e-8'); print('B box', float(pk**2*100000/F('1.679e-5')**2))
print('b2core s1: kapY ok')
