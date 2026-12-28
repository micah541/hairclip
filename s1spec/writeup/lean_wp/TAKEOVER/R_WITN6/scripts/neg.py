"""negative tests: one mutation per run; tip cells near the mutation only"""
import json,subprocess,sys
from fractions import Fraction as Fr
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; H=json.load(open(T+'WITN3/out/c6tipH_table.json')); Y=json.load(open(T+'WITN3/out/c6rayH_table.json'))
def P(s):
    if '/2^' in s: a,b=s.split('/2^'); return Fr(int(a),2**int(b))
    return Fr(s)
f=Fr(998,1000); L=[(k,f) for k in ('227.W0.0','700.W0.3','400.G.3.1','844.G.2.0','203.P.0','600.P.3','161.W.2','986.tb','100.M.1','500.M.2')]
L+=[('300.V.1',Fr(1)+Fr(1,10**6)),('300.X.1',Fr(1)+Fr(1,10**7)),('800.X.3',Fr(3,2))]
for k,m in L:
    d=dict(H); v=P(d[k])*m; d[k]='%d/%d'%(v.numerator,v.denominator); json.dump(d,open(T+'R_WITN6/tmp/negtip.json','w')); c=int(k.split('.')[0])
    r=subprocess.run(['nice','-n','19',sys.executable,'-I','-B',T+'R_WITN6/scripts/tiph.py','neg',str(c),str(c)],capture_output=True,text=True)
    o=json.load(open(T+'R_WITN6/out/neg_tiph_%d.json'%c)) if r.returncode==0 else r.stderr[-300:]
    print('tip',k,float(m),{a:b[:1] for a,b in o['bad'].items() if a not in('lam','contr','start')} if isinstance(o,dict) else o,flush=True)
for k,m in (('77.mr.3',f),('300.K.0',Fr(1,400)),('XL',Fr(9995,10000)),('P.100.eps.1',f),('400.dx',f)):
    d=dict(Y); v=P(d[k])*m; d[k]='%d/%d'%(v.numerator,v.denominator); json.dump(d,open(T+'R_WITN6/tmp/negray.json','w'))
    r=subprocess.run(['nice','-n','19',sys.executable,'-I','-B',T+'R_WITN6/scripts/raycylh.py','neg'],capture_output=True,text=True); 
    print('ray',k,float(m),{a:b[:1] for a,b in json.load(open(T+'R_WITN6/out/neg_raycylh.json'))['bad'].items()} if r.returncode==0 else r.stderr[-300:],flush=True)
