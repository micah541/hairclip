"""[cert, reads out/pilot] length margins; [float] exponent of the certificate rate along the pilot's own T0(s)"""
import json,glob,sys
from flint import arb,ctx
from fractions import Fraction as Fr
import numpy as np
ctx.prec=256; R=sys.argv[1]; f=json.load(open(R+'/final.json')); i=json.load(open(R+'/init.json'))
b=lambda a: arb((int(a[0]),a[1]))
q=lambda a: arb(int(a[0]))/int(a[1])
lo,hi=q(i['L96_lo_q']),q(i['L96_hi_q']); l,u=b(f['L_lower_ball']),b(f['L_upper_ball'])
print('L96 width',float(hi-lo),'low room',float(l-lo),'high room',float(hi-u))
s=[];K=[];t=[];M=[];KK=[];n=0
for p in sorted(glob.glob(R+'/s_*.json')):
    j=json.load(open(p)); a=Fr(int(j['s0'][0]))*Fr(2)**j['s0'][1]; h=Fr(int(j['h'][0]))*Fr(2)**j['h'][1]
    s.append((float(a),float(h))); K.append(j['T'][0]); t.append(sum(j['time'])); M.append(j['M']); KK.append(j['K'])
print('sum T0^4 h * .25 (over-estimate, T0 = l1 sup over the slab):',sum(.25*k**4*h for k,(a,h) in zip(K,s)))
for r in zip(range(99),[x[0] for x in s],[x[1] for x in s],KK,M,K,t): print('%2d s=%.4e h=%.2e K=%d M=%d T0=%.1f t=%.0f'%r)
