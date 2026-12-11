import sys, json
B='/home/claude/s1spec/step3nl_v4c_uexport/tools/base'; sys.path.insert(0,B)
sys.dont_write_bytecode=True
from flint import arb, ctx
import common as C
from common import Q, A
import g_ghat as GG, g_K as GK
ctx.prec=128; GK.init()
EF=json.load(open('/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json'))['fields']
fl=lambda n: Q(EF[n]['lit'])
for kind in 'ab':
    for k in range(9):
        for M0q,tg in ((Q(15,100),'base'),(Q(11,100),'ramp')): GG._SUP[(kind,k,M0q,GG.NCELL)]=A(fl('F%s_%d_%s'%(kind,k,tg)))
T=GG.load_tables()
GamL={0:arb(1),1:A(fl('G1_Theta_phi')),2:A(fl('G2_Theta_phi')),3:A(fl('G3_Theta_phi'))}
L=GG.run_levels(T,Q(15,100),Q(52,100),Q(9,100),Q(4,25),Q(267,500),GamL,A(fl('kap_Theta_phi')),A(fl('kap2_Theta_phi')))
for j,Lj in enumerate(L):
    s={}
    for it in Lj['items']:
        if it[0]=='L4': s[it[1]]=s.get(it[1],0)+float(it[2].mid())
        if it[0]=='S33': s['S33']=s.get('S33',0)+float(it[1].mid())
    print(j, s, 'w33', float(arb(Lj['w33']).mid()) if Lj['has33'] else None)
