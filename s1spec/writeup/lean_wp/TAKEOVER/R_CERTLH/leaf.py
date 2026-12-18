from mpmath import mp, mpf, exp, log
mp.dps=50
p=mpf(5123)/5000; cU=mpf(816)/625; a1=mpf(3)/20000
ab=mpf('2.140390000000001e-7'); bb=mpf('2.354880000000001e-9'); DL=mpf('3.2224577463e-6')
Md=bb+DL*a1+p*ab*a1; cd=cU*Md/(p*(mpf(1)/4-ab))
print('cdU',cd)
def phi(s): return exp(mpf(1)/1000*exp(-s))
L28=log(28)
rows=[('D28phi28',(1+361147*exp(-4*L28))*phi(L28),'1.58762','le'),
('phi28',phi(L28),'1.0000358','le'),('exp0p6',exp(mpf(3)/5),'1.82211881','le')]
for j,v in enumerate(['5.67488e-13','5.95752e-13','6.25423e-13']):
    rows.append(('deltaU_%d'%j,(p**j*cd*mpf(56)**p)**2*log(2),v,'le'))
ys=[('U1_84',84,'1.83450102e-2'),('c56_60',90,'1.9688756e-2'),('c76_84',126,'2.77933606e-2'),('c150_159',mpf(477)/2,'5.3441175e-2'),('c159',mpf(3)/2*mpf(16867)/100,'5.67737369e-2')]
for n,y,v in ys: rows.append((n,cU*a1*mpf(y)**p,v,'le'))
rows.append(('pU1_3795',p*cU*a1*mpf('379.5')**p,'8.81284521e-2','le'))
for n,t,v,_ in rows: print(n, mp.nstr(t,15), v, 'room rel', mp.nstr(mpf(v)/t-1,4))
print('ell1', mp.nstr(log(mpf(3)/2),15),'lit 0.4054651 room', mp.nstr(log(1.5)-mpf('0.4054651'),4))
