# Exact / high-precision checks for REVIEW_W1D (read-only on the repo). mpmath iv at 60 digits + Fractions.
import json, resource
from fractions import Fraction as F
from mpmath import iv, mp
iv.dps = 60
out = {}
def Q(s): return F(s)
# hairK
Eh = [Q('1.2004e-6'), Q('1.0442e-4'), Q('0.0567904')]
Bh = [Q('4.92217e-6'), Q('5.64998e-4'), Q('0.370787')]
H2 = [Q('1e-8'), Q('1e-6'), Q('1e-3')]; H2f = [Q('1e-6'), Q('5e-6'), Q('1e-5')]
out['K6'] = [str(float((2*Eh[j])/(H2[j]+H2f[j]))) for j in range(3)]
assert all(H2[j]+H2f[j] <= 2*Eh[j] for j in range(3))
# Closure.Bfine_le_two_Bh lower bounds on Bh
lowB = [Q('4.8735e-6'), Q('5.5941e-4'), Q('0.36712')]
assert all(lowB[j] <= Bh[j] for j in range(3)); out['Bh_ge_closure_lower'] = True
Bfine = [Q('4.87165e-6'), Q('2.62614e-4'), Q('0.02582')]
assert all(Bfine[j] <= 2*Bh[j] for j in range(3))
# BeBox arithmetic
r = Q('0.6'); assert r + Q('1e-3') < 1
assert Q('1.1e-5') <= Q('1e-3')*Q('0.0153')
out['be_margin'] = float((r+Q('1e-3')))
# be0 at level r=1 against B1(c) row 0.02*0.9 (improve .b1c on [34.25,60])
assert Q('0.0153') + Q('1.1e-5') <= Q('0.9')*Q('0.02'); out['b1c_OR_wprime_at_r1'] = float((Q('0.0153')+Q('1.1e-5'))/Q('0.02'))
# improve-level B2' core rows at EhdispR (need <= 0.6 x bound)
def I(q): return iv.mpf(q.numerator)/iv.mpf(q.denominator)
E = [I(e) for e in Eh]
ell = iv.log(iv.mpf(60)/28)
c = iv.mpf(60)/28
S0 = iv.sqrt(c*E[0]/ell + 2*iv.sqrt(c*E[0]*c*E[1]))
S1 = iv.sqrt(c*E[1]/ell + 2*iv.sqrt(c*E[1]*(c*E[1]+c*E[2])))
dC0 = I(Q('4.222461018298487e-5')); dC1 = I(Q('8.557312384026056e-5')); chiC1 = I(Q('2.140015886974352e-17'))
cU = iv.mpf(816)/625; p = iv.mpf(5123)/5000; a1 = iv.mpf(3)/20000
U60 = cU*a1*iv.mpf(60)**p
rows = {'s0': (S0+dC0, 0.0153), 's1': (S1+dC1+chiC1, 0.6), 'f0': (U60+S0, 0.11), 'f1': (p*U60+S1, 0.52)}
for k,(v,b) in rows.items():
    ratio = (v/iv.mpf(str(b))).b
    out['core_'+k] = {'value_hi': float(v.b), 'bound': b, 'ratio_hi': float(ratio), 'le_0.6': bool(ratio <= mp.mpf('0.6'))}
# same rows at |alpha| <= 2.5e-4 (B1(c) level) for f0,f1
a25 = iv.mpf(25)/100000; U60b = cU*a25*iv.mpf(60)**p
out['core_f0_at_2.5e-4'] = float(((U60b+S0)/iv.mpf('0.11')).b); out['core_f1_at_2.5e-4'] = float(((p*U60b+S1)/iv.mpf('0.52')).b)
# flux slack facts
mu=None
out['maxrss_MB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
print(json.dumps(out, indent=1))
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/R_W1D/tools/chk_w1d.json','w'), indent=1)
