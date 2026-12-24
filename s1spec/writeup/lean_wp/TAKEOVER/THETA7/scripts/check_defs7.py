"""Reads R7Defs.lean back (independently of gen_defs.py): every decimal equals out/coef.json, and the SpecCert fields name the right corner/sign/literal.
usage: python3 -I check_defs7.py"""
import re,json,os
from fractions import Fraction as F
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); s=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/ThetaL/R7Defs.lean').read(); J=json.load(open(HERE+'/out/coef.json'))
q=lambda z:F(int(z),J['den']); num=r'-?\d+\.\d+|(?<![\w.])0(?![\w.])'; dec=lambda t:[F(z) for z in re.findall(num,t)]
body=lambda n:s.split('def '+n)[1].split('\n\n')[0].split('\n/--')[0]; k=0
def eq(a,b):
    global k
    assert a==b,(a,b); k+=len(b)
eq(dec(body('cProj').split(':=')[1].split('- (',1)[1]),[q(z) for z in J['c']])
for i in (0,1): eq(dec(body('cGb%d'%(i+1)).split('- (',1)[1]),[q(z) for z in J['cg'][i]])
def m(r): return [q(z) for z in r['P'][0]+r['P'][1]]+[q(z) for d in r['D'] for z in (d+['0']*3)[:3]]
eq(dec(body('mult_q2').split('⟨')[1]),m(J['q2'])); assert 'q2 : Lead S D C2.MODE2 (sAdj (f1 S)) (sAdj (f2 S)) mult_q2' in s
fl=re.findall(r'  qf_(\w+) : Lead S D C\.Qfull \(qA S D \((-?1)\) C\.(\w+)\) \(qB S D \((-?1)\) C\.(\w+)\) (mult_\w+)',s); assert len(fl)==8
seen=set()
for (n,a,ca,b,cb,mn),r in zip(fl,J['qf']):
    assert a==b and int(a)==r['sg'] and ca==r['ca'] and cb==r['cb'] and mn=='mult_'+n; seen.add((a,ca,cb)); eq(dec(body(mn+' ').split('⟨')[1]),m(r))
assert len(seen)==8; print('decimals compared',k,'all equal; 8 distinct corners/signs')
