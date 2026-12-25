"""[arb] old run: relative radius of the L box and radius of the per-slab Lint (int m over slab i-1)"""
import json; from flint import arb,ctx
ctx.prec=200; CK='/home/claude/s1spec/step4/t3/p1/ckpt/'; f=lambda x:'%.2e'%float(x); s=arb(0)
g=lambda q:(arb(int(q[0]))*arb(2)**q[1],arb(int(q[2]))*arb(2)**q[3] if int(q[2]) else arb(0))
for i in range(97):
    j=json.load(open(CK+f'slab_{i:05d}.json')); L,r=g(j['L']); I,ri=g(j['Lint']) if j['Lint'] else (arb(0),arb(0)); s+=ri
    if i in (0,1,2,3,5,10,20,30,40,47,48,49,50,55,60,65,70,72,80,90,94,95,96): print(i,'L',L.str(12),'rel rad',f(r/L),'Lint rad',f(ri),'sum',f(s))
