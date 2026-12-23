import leanx,inspect
from leanx import *
from fractions import Fraction as Fr
def val(s):
    p=P(tokenize(s)); e=p.term(); assert p.pk().k=='eof',p.pk()
    L=type('L',(),dict(cands=lambda s,n,a,b:[n],d={}))()
    import math
    E=Ev(L,float,{},math.sqrt,max,min,abs,powf=lambda a,b:a**b)
    return E.ev(e,{'x':3.0,'y':2.0,'f':(lambda t:t+1)},type('D',(),dict(name='t',ns='',opens=[]))())
for s,v in [('-x^2',-9),('x/y*y',3),('x - y - 1',0),('x / y / 2',.75),('2^3^2',512),('-x*y',-6),('|x-5|^2',4),('x⁻¹',1/3),('f x^2',16),('f x * 2',8),('-x⁻¹',-1/3),('|y - 3| * |x - 5|',2),('x - |y - 3| + 1',3),('(x+1)⁻¹ ^ 2',1/16),('1/2*x',1.5),('- x ^ 2 / y',-4.5),('2 * -x',-6),('if x ≤ y then 1 else 2',2),('fun t => t',None)]:
    try: r=val(s); print(s,r if not callable(r) else 'fn',v,'OK' if v is None or abs(r-v)<1e-12 else 'BAD')
    except Exception as ex: print(s,'EXC',ex)
