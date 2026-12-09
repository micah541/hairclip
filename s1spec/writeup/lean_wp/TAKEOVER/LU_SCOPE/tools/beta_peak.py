import re, math, sys
root='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
txt=open(root+'/EIS/Const.lean',encoding='utf-8').read()
def c(n):
    return float(re.search(r'^\s*%s\s*:=\s*([-0-9.eE]+)'%re.escape(n),txt,re.M).group(1))
eps=1e-5
B0,B0d,B1,QB,BF=c('BETA0'),c('BETA0_dlead'),c('BETA1'),c('QB'),c('BETAF')
FN0,FN1,C3,c1=c('FN0'),c('FN1'),c('C3'),c('c1')
strip=7.7866336896566245e-11
def Fn(a): return FN0*a+FN1*a*a+C3*a**3
def be(A,W1,B,a): return (B0+B0d+B1*a)*A+QB*(A+W1+B)**2+BF*Fn(a)+strip
for s in (5e-8,5.3085e-8):
  for a in (1.5e-4,):
    A,B=s,s/math.sqrt(eps); box=be(A,math.sqrt(A*(B+c1*A)),B,a)
    circ=max(be(s*math.cos(t),math.sqrt(s*math.cos(t)*(s*math.sin(t)/math.sqrt(eps)+c1*s*math.cos(t))),s*math.sin(t)/math.sqrt(eps),a) for t in [(math.pi/2)*i/20000 for i in range(20001)])
    print(s,a,'beta box %.5e circle %.5e  betabar 2.35488e-9'%(box,circ))
