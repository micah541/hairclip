"""Float sanity: random feasible states vs the certified witness bounds (not a certificate)."""
import json, random, math, sys
o = json.load(open(sys.argv[1])); from fractions import Fraction as Fr; L = {k: float(Fr(v.replace(' ',''))) for k, v in o['literals'].items()}
R = L['peak']; eps = L['epsE']; c1 = L['c1']; al = L['alpha1']
Fn = L['FN0']*al + L['FN1']*al**2 + L['C3']*al**3
random.seed(1); worst = {}
for _ in range(200000):
    th = random.random()*math.pi/2; r = math.sqrt(random.random())
    A = R*r*math.cos(th); B = R*r*math.sin(th)/math.sqrt(eps); W1 = math.sqrt(A*(B+c1*A))*random.random()**0.1
    a = random.random()*al
    fab = (L['CAB0']+L['CAB0_dlead']+L['MAB']*a)*A + L['QAB']*(A+W1+B)**2 + L['PHIAB']*(L['FN0']*a+L['FN1']*a*a+L['C3']*a**3) + L['stripABR2']
    fb = (L['BETA0']+L['BETA0_dlead']+L['BETA1']*a)*A + L['QB']*(A+W1+B)**2 + L['BETAF']*(L['FN0']*a+L['FN1']*a*a+L['C3']*a**3) + L['stripBR2']
    i1 = math.sqrt(W1*30300*(1.0830000000000002*W1+2*B)); i0 = math.sqrt(A*30300*(1.0830000000000002*A+2*W1))
    for k, val in (('AB', fab), ('BETA', fb), ('IR1', i1), ('IR0', i0)):
        worst[k] = max(worst.get(k, 0), val / o['rows'][k]['bound'])
print({k: round(v, 8) for k, v in worst.items()}, 'all<=1:', all(v <= 1 for v in worst.values()))
