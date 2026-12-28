"""[float] certificate exponent per slab from fore.json rates: own (index interpolation, exact h) against the forecast's G"""
import json,math,numpy as np
fo=json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/fore.json')); h=[q['h'] for q in json.load(open('/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.json'))['history']]
idx=[r[0] for r in fo]; mu=np.exp(np.interp(range(97),idx,[math.log(r[2]**4*r[3]) for r in fo])); e=[max(mu[i],mu[i+1])*h[i] for i in range(96)]
print('slab 47 %.3f 48 %.3f 95 %.3f (gates .641 .643 .633)'%(e[47],e[48],e[95]),'total with the max per slab %.1f'%sum(e))
for a,b in zip(fo,fo[1:]): print(a[0],b[0],'own %.2f forecast %.2f'%(sum(e[a[0]:b[0]]),b[4]-a[4]))
