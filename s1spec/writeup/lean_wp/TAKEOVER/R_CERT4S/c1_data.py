"""Independent recomputation: Lean literals vs P1 data; radii; b2 cover; dt."""
import re,json,math
from fractions import Fraction as F
import numpy as np
from flint import arb,ctx,fmpq
ctx.prec=200
R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; S4='/home/claude/s1spec/step4/'
def q(f): return arb(fmpq(f.numerator,f.denominator))
def ex(x): return q(F(float(x)))
t=open(R+'Cert4Split/End96Data.lean').read()
# order of concatenation
blocks=dict((n,re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',b)) for n,b in re.findall(r'private def (modes96_\d+) .*?:= \[(.*?)\n\]',t,re.S))
used=re.search(r'def modes96 :.*?\[(.*?)\]\.flatten',t,re.S).group(1).replace(' ','').split(',')
assert sorted(used)==sorted(blocks) and len(set(used))==len(used)
md={}
for b in used:
    for n,m,e in blocks[b]:
        assert int(n) not in md; md[int(n)]=F(int(m))*F(2)**int(e)
r=json.load(open(S4+'t3/p1/ckpt/slab_00096.json')); z=np.load(S4+'t3/p1/ckpt/slab_00096.npz')
xb={i+1:F(int(m))*F(2)**int(e) for i,(m,e) in enumerate(r['xbar']) if int(m)}
print('modes96 == xbar',md==xb,len(md),'M',len(r['xbar']))
def rat(n):
    a,b=re.search(r'def '+n+r' : ℚ := (-?\d+) / (\d+)',t).groups(); return F(int(a),int(b))
sig=sum(F(h['h']) for h in r['history']); print('sigma96',sig==rat('sigma96_q'),float(sig),'tau',r['tau'],float(sig-F(r['tau'])),len(r['history']),[h['slab'] for h in r['history']]==list(range(1,97)))
v=r['L'];Lm=F(int(v[0]))*F(2)**int(v[1]);Lr=F(int(v[2]))*F(2)**int(v[3])
print('L',rat('L96_lo_q')==Lm-Lr,rat('L96_hi_q')==Lm+Lr,float(Lm),float(Lr))
s=open(R+'Cert4Split/Statements.lean').read()
e96=[F(x) for x in re.search(r'def e96 .*?!\[(.*?)\]',s).group(1).split(', ')]
G,w,box=z['G'],z['w'],z['box']; M=G.shape[0]; Nc=len(box); assert (w>=0).all() and (box>=0).all() and M==len(r['xbar'])
# exact integer arithmetic for col sums: use arb
rad=[]
for i in range(Nc):
    a=ex(box[i])
    if i<M: a+=sum((ex(abs(G[i,k]))*ex(w[k]) for k in range(G.shape[1])),arb(0))
    rad.append(a)
sw=json.load(open(S4+'p2/out/switch_s2.json'))['raw']['meta']['ball']
for j in range(5):
    tot=sum((rad[i]*arb(i+1)**j for i in range(Nc)),arb(0))+ex(r['T'])*arb(Nc)**(j-5)/(5-j)
    print('e',j,tot.str(15),'lit ok',bool(tot<=q(e96[j])),'switch ball>=lit',F(sw[j])>=e96[j],'rel room',float((q(e96[j])/tot-1).mid()))
np.save('rad.npy',np.array([float(x.upper()) for x in rad]))
# Gamma0
g=json.load(open(S4+'t2/gamma0_final.json')); T0=open(R+'C1/Gamma0Data.lean').read()
m0={int(n):F(int(m))*F(2)**int(e) for n,m,e in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',T0)}
bh={i+1:F(float.fromhex(x)) for i,x in enumerate(g['b_hex'])}; jj=int(g['j'])
print('Gamma0 modes',all(m0.get(n,0)==bh[n] for n in bh if n!=jj),len(bh),jj, 2 in m0, 'L0',F(float.fromhex(g['L0_hex']))==F(1823474361025053,17592186044416))
c=F(int(g['b_j_center_exact']['man']))*F(2)**int(g['b_j_center_exact']['exp']); hw=F(float(g['b_j_halfwidth']))
print('bits of centre',int(g['b_j_center_exact']['man']).bit_length())
lo,hi=[F(re.search(r'def '+n+r' : ℚ := (\S+)',T0).group(1)) for n in ('b2_lo_q','b2_hi_q')]
need=max(c-lo,hi-c)-hw*(1+F(1,10**12)); print('b2 excess',float(need),'eps0/64',1e-30/64,'ok',need<F(1,10**30)/64*(1-F(1,10**10)))
s0=np.load(S4+'t3/p1/ckpt/slab_00000.npz'); r0=json.load(open(S4+'t3/p1/ckpt/slab_00000.json')); c0=F(int(r0['xbar'][1][0]))*F(2)**int(r0['xbar'][1][1])
print('slab0: w[2]',s0['w'][1],'covers',max(c0-lo,hi-c0)<=F(float(s0['w'][1])),'G col2 unit',s0['G'][1,1],abs(s0['G'][:s0['G'].shape[1],1]).sum())
x0={i+1:F(int(m))*F(2)**int(e) for i,(m,e) in enumerate(r0['xbar'])}; print('slab0 centre==b_hex n<=M',all(x0[n]==bh[n] for n in x0 if n!=2),len(x0),'beyond in box',all(abs(bh[n])<=F(float(s0['box'][n-1])) for n in bh if n>len(x0)))
v=r0['L']; print('slab0 L exact',F(int(v[0]))*F(2)**int(v[1])==F(1823474361025053,17592186044416),v[2])
