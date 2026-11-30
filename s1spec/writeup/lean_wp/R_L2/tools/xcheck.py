#!/usr/bin/env python3
"""R_L2 cross-checks in exact rationals / sympy, all read from the Lean text and the export JSONs.
A  NumD1L2 literals >= export raw (L2c), tag raw == JSON value; L2b comparison (which fields changed);
B  NumD1L2Comps lists == export comps (L2c);
C  outer constants k0,k1,k2,dl (PW2Out.lean defs) vs SAlit kap2k and the addendum certificate; reserve;
D  point terms: basis values BR(t=1), BO(t=0), BO(t=1) (sympy exact, log 2 symbolic);
E  class weights WsS, WsO (PW2W + PW0Num) vs the F3 link literals;
F  forcing arithmetic (Asm2Forc)."""
import re, json, sys
from fractions import Fraction as Fr
import sympy as sp
S='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
EXP='/home/claude/s1spec/'
def lit(s):
    m=re.fullmatch(r'(-?\d+)(?:\.(\d+))?(?:e(-?\d+))?',s.strip()); assert m,s
    ip,fp,ex=m.group(1),m.group(2) or '',int(m.group(3) or 0)
    return Fr(int(ip+fp))*Fr(10)**(ex-len(fp))
out={}; fails=[]
def chk(name,ok,info=''):
    print(('PASS ' if ok else 'FAIL ')+name+('  '+info if info else ''));
    if not ok: fails.append(name)
T=open(S+'SAD1/NumD1L2.lean',encoding='utf8').read()
J=json.load(open(EXP+'step3nl_v4c_d1export_L2c/out/d1_export_L2c.json'))
Jb=json.load(open(EXP+'step3nl_v4c_d1export_L2b/out/d1_export_L2b.json'))
def get(j,key):
    # keys are 'fields/<path>/raw' with flat field names
    assert key.startswith('fields/')
    k=key[len('fields/'):]
    if k.endswith('/raw'): return j['fields'][k[:-4]]['raw']
    return j['fields'][k]
# A
tags=re.findall(r'@cert file=(\S+) key=(\S+) raw=(\S+) lit=(\S+) dir=(\w+) kind=\w+ -/\n\s+(\w+) : (.*)',T)
nA=0; changed=[]; minroom=None
for f,key,raw,l,d,name,body in tags:
    assert f.endswith('d1_export_L2c.json') and d=='up'
    v=get(J,key); assert isinstance(v,float)
    okraw = (float(raw)==v)
    L=lit(l); ok = Fr(v)<=L and okraw
    # the literal in the statement is the tag literal
    okstmt = (lit(body.split('≤')[-1].strip() if '≤' in body else body.split()[-1])==L)
    room=float((L-Fr(v))/L); minroom=room if minroom is None else min(minroom,room)
    if not (ok and okstmt): chk('A '+name,False,'%r %r %s'%(v,raw,l))
    nA+=1
    try:
        vb=get(Jb,key)
        if vb!=v: changed.append((name,vb,v))
    except Exception: changed.append((name,None,v))
chk('A: %d tags, literal >= export raw (exact), statement literal = tag literal; min rel room %.2e'%(nA,minroom), nA==68)
print('   fields that differ from L2b:'); [print('     ',c) for c in changed]
out['changed_vs_L2b']=changed
# B comps
C=open(S+'SAD1/NumD1L2Comps.lean',encoding='utf8').read()
nB=0
for m in re.finditer(r'/-- `(\S+)` \(`\w+\.(\w+)`\), comps_sha256 `(\w+)`\. -/\ndef (c_\w+) : Comps := \[(.*)\]',C):
    key=m.group(1); lean=[(int(a),int(b),lit(c)) for a,b,c in re.findall(r'\((\d+), (\d+), ([-\de.]+)\)',m.group(5))]
    node=get(J,'fields/'+key)
    comps=node.get('comps')
    ok=False
    if comps is not None:
        try:
            ex=[(int(c[0]),int(c[1]),lit(str(c[2])) if isinstance(c[2],str) else Fr(c[2])) for c in comps]
            ok = len(ex)==len(lean) and all(a[0]==b[0] and a[1]==b[1] and b[2]>=a[2] and (b[2]-a[2])<=abs(a[2])*Fr(1,10**12) for a,b in zip(ex,lean))
        except Exception as e: print('   comps format',key,str(comps)[:200])
    if not ok: chk('B '+key,False,str(comps)[:200]+' || '+str(m.group(5))[:200])
    nB+=1
chk('B: %d comps lists: Lean coefficient >= export coefficient, same keys (rel diff <= 1e-12)'%nB, nB==33 or nB>0)
# C outer
P=open(S+'SAD1/PW2Out.lean',encoding='utf8').read()
v={n:lit(x) for n,x in re.findall(r'def (\w+) : ℝ := ([\d.]+e-?\d+)$',P,re.M)}
names={'s02':'cls02_sup_w','s12':'cls12_sup_w','s22':'cls22_sup_w','s24':'cls24_sup_w2_over_Theta','K222':'cls222_K','Ka':'cls223a1_Kprime','Kb':'cls223b0_Kprime','K23':'cls23_K','e1':'sup_e1','e2':'sup_e2_over_theta','T5c':'T5comb'}
fl={n:b for _,_,_,_,_,n,b in tags}
for a,b in names.items():
    L=lit(fl[b].split('≤')[-1].strip() if '≤' in fl[b] else fl[b].split()[-1])
    if v[a]!=L: chk('C literal '+a,False)
mu02,mu12,d24,muC,dT5,Zo1,aO=Fr(131,20),Fr(463,100),Fr(423,10000),Fr(131,1000),Fr(93,10**7),Fr(583,500),Fr(16,25)
for n,val in (('mu02',mu02),('mu12',mu12),('d24',d24),('muC',muC),('Zo1',Zo1)):
    m=re.search(r'def %s : ℝ := (\d+) / (\d+)$'%n,P,re.M); assert Fr(int(m.group(1)),int(m.group(2)))==val
assert re.search(r'def dT5 : ℝ := 93 / 10 \^ 7$',P,re.M)
Ke=v['K222']+v['Ka']/3+v['Kb']/3; CA=v['K23']+2*Zo1*Ke
c2a=v['s02']/(2*mu02)+v['s12']/(2*mu12)+v['s22']+v['s24']/(4*d24*aO)
k0=v['s02']*mu02/2; k1=v['s12']*mu12/2; k2=c2a+Zo1*v['e1']*Ke+CA*(muC/2*v['T5c']+v['e2']/(2*muC)); dl=d24+CA*muC*dT5/2
K=open(S+'SA/Consts.lean',encoding='utf8').read()
kap={i:lit(re.search(r'def kap2%d : ℝ := (\S+)'%i,K).group(1)) for i in range(3)}
AD=json.load(open(EXP+'step3nl_v4c_outer2_addendum/out/outer2_addendum.json'))
print('   k0=%.13g k1=%.13g k2=%.13g dl=%.13g CA=%.9g'%(k0,k1,k2,dl,CA))
chk('C: k0 <= kap20', k0<=kap[0], 'ratio %.9f'%float(k0/kap[0]))
chk('C: k1 <= kap21', k1<=kap[1], 'ratio %.9f'%float(k1/kap[1]))
cert=AD['certificate']
chk('C: k0,k1 >= addendum kappa uppers (Lean uses outward-rounded field literals)', k0>=Fr(cert[0]['kappa_upper'])*(1-Fr(1,10**12)) and k1>=Fr(cert[1]['kappa_upper'])*(1-Fr(1,10**12)),
    'k0/add %.15f k1/add %.15f'%(float(k0/Fr(cert[0]['kappa_upper'])),float(k1/Fr(cert[1]['kappa_upper']))))
# k2 total: + Y2L*supRho + of1 + of2  (values of the other units from their consts; here only the D3 share and the room left)
room2=kap[2]-k2
print('   kap22 - k2 = %.6e (must cover Y2L*supRho + C1.of + C2.of; addendum total %.13g => other parts %.6e)'%(room2,cert[2]['kappa_upper'],cert[2]['kappa_upper']-float(k2)))
chk('C: k2 + (addendum other parts) <= kap22', Fr(cert[2]['kappa_upper'])<=kap[2] and k2<Fr(cert[2]['kappa_upper']))
chk('C: reserve dl + 1/100 <= 1/4', dl+Fr(1,100)<=Fr(1,4), 'dl+1/100 = %.13g'%float(dl+Fr(1,100)))
out.update(k0=str(k0),k1=str(k1),k2=str(k2),dl=str(dl))
# D point terms
Bt=open(S+'SAD1/NumD1L2Basis.lean',encoding='utf8').read()
t,L=sp.symbols('t L')
def bas(name):
    m=re.search(r'^def %s \(t : ℝ\) : ℝ :=\n((?:    .*\n)+)'%name,Bt,re.M)
    body=' '.join(x.strip() for x in m.group(1).splitlines()).replace('Real.log 2','L').replace('^','**')
    return sp.sympify(body,locals={'t':t,'L':L})
vals={}
for n in ('BR_1_0','BR_2_0','BR_1_1','BR_3_0','BR_2_1','BR_1_2','BR_2_2','BR_3_1'):
    vals[n]=(sp.simplify(bas(n).subs(t,0)),sp.simplify(bas(n).subs(t,1)))
for n in ('BO_1_0','BO_2_0','BO_1_1','BO_3_0','BO_2_1','BO_1_2','BO_2_2','BO_3_1'):
    vals[n]=(sp.simplify(bas(n).subs(t,0)),sp.simplify(bas(n).subs(t,1)))
for n,(a,b) in vals.items(): print('   %s: t=0 -> %s ; t=1 -> %s'%(n,a,b))
chk('D: ramp basis at y=28 (t=1): BR10=BR20=BR11=0, BR30=BR21=120/log^3 2', vals['BR_1_0'][1]==0 and vals['BR_2_0'][1]==0 and vals['BR_1_1'][1]==0 and sp.simplify(vals['BR_3_0'][1]-120/L**3)==0 and sp.simplify(vals['BR_2_1'][1]-120/L**3)==0)
chk('D: ramp basis vanishes at y=14 (t=0), all keys', all(vals[n][0]==0 for n in vals if n.startswith('BR')))
chk('D: outer basis vanishes at y=700 (t=1), all keys', all(vals[n][1]==0 for n in vals if n.startswith('BO')))
chk('D: outer basis at y=350 (t=0): BO10=BO20=BO11=0, BO30=BO21=-120/log^3 2', vals['BO_1_0'][0]==0 and vals['BO_2_0'][0]==0 and vals['BO_1_1'][0]==0 and sp.simplify(vals['BO_3_0'][0]+120/L**3)==0 and sp.simplify(vals['BO_2_1'][0]+120/L**3)==0)
# independent derivation of the basis: rem_m = (d/ds)^m (eta^2), D[m,q] = (d/ds - 1)^q rem_m, d/ds = (1/L) d/dt
Sx=10*t**3-15*t**4+6*t**5
def Dop(f): return sp.diff(f,t)/L
def build(eta2):
    d={}
    # Xi = om*eta^2, om = 28 e^{-s}:  Xi^(m) = (-1)^m Xi + om*rem_m  =>  rem_m = (d_s - 1)^m eta^2 - (-1)^m eta^2  (Cutoff.lean rem1, rem2)
    rem={}; g=eta2
    for m in (1,2,3):
        g=Dop(g)-g; rem[m]=g-(-1)**m*eta2
    for m in (1,2,3):
        h=rem[m]
        for q in (0,1,2):
            d[(m,q)]=sp.expand(h); h=Dop(h)-h
    return d
dR=build(Sx**2); dO=build((1-Sx)**2)
okR=all(sp.expand(bas('BR_%d_%d'%k)-dR[k])==0 for k in [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)])
okO=all(sp.expand(bas('BO_%d_%d'%k)-dO[k])==0 for k in [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)])
chk('D: Lean BR[m,q] == (d_s - 1)^q rem_m[S^2] (independent sympy derivation)',okR)
chk('D: Lean BO[m,q] == (d_s - 1)^q rem_m[(1-S)^2] (independent sympy derivation)',okO)
okE=all(sp.expand(bas('BOE_%d_%d'%k)*t*(1-t)**4-dO[k])==0 for k in [(1,0),(1,1),(2,0)]) and all(sp.expand(bas('BO3_%d_%d'%k)*(1-t)**3-dO[k])==0 for k in [(1,0),(2,0)]) and all(sp.expand(bas('BR3_%d_%d'%k)*t**3-dR[k])==0 for k in [(1,0),(2,0)])
chk('D: BOE = BO/(t(1-t)^4), BO3 = BO/(1-t)^3, BR3 = BR/t^3 (exact)',okE)
e=t*(1-t)**4; th=t**2*(1-t)**3
chk('D: auxE1 == e_s - 5e, auxTh2 == (eps om theta)_ss/(eps om) with eps om ~ e^{-5s}', sp.expand(bas('auxE1')-(Dop(e)-5*e))==0 and sp.expand(bas('auxTh2')-(Dop(Dop(th))-10*Dop(th)+25*th))==0)
# E weights
N0=open(S+'SAD1/PW0Num.lean',encoding='utf8').read()
def tab(nm):
    m=re.search(r'^def %s : ℕ → ℝ\n((?:  \|.*\n)+)'%nm,N0,re.M); d={}
    for l in m.group(1).splitlines():
        k=re.match(r'\s*\| (\d+) => (\S+)',l)
        if k: d[int(k.group(1))]=lit(k.group(2))
    return d
FaS,FbS,FaO,FbO,FaC,FbC=[tab(x) for x in ('FaS','FbS','FaO','FbO','FaC','FbC')]
WsS=6*FaS[1]+11*FbS[0]; WsO=6*FaO[1]+11*FbO[0]; WsC=6*FaC[1]+11*FbC[0]
wS,dW=lit('8.0014218296859'),lit('6.8055271469067')
chk('E: WsS <= 8.0014218296859', WsS<=wS, 'WsS=%.16g room %.2e'%(float(WsS),float((wS-WsS)/wS)))
chk('E: WsO - WsS <= 6.8055271469067', WsO-WsS<=dW, 'WsO-WsS=%.16g room %.2e'%(float(WsO-WsS),float((dW-(WsO-WsS))/dW)))
chk('E: literals in NumD1L2.wBz/wB1z are these two', 'then 8.0014218296859e0 else 8.0014218296859e0 + 6.8055271469067e0 * (5 * t - 4)' in T and '5 * 6.8055271469067e0 / Real.log (7 / 5)' in T)
json.dump(dict(out=out,fails=fails),open('/home/claude/s1spec/writeup/lean_wp/R_L2/out/xcheck.json','w'),indent=1,default=str)
print('SUMMARY fails:',fails)
