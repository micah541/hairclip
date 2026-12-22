# Lemma J / Corollary C with the omissions put in: switch-time offset in w0 (N1), R1 x1.2831 + zeta-ramp/end terms (G6,G8), Cg0/Cg2 += G3, lower couplings G4,
# strip in |x| (C_x += 1.3e-3).  Imports T8's camp.py read-only.
import sys,json; sys.dont_write_bytecode=True
sys.path.insert(0,'/home/claude/s1spec/step4/p2/t8se'); import os; os.chdir('/home/claude/s1spec/step4/p2/t8se')
import camp; from flint import arb
F0=[4e-23,3e-22,5e-19,3.4e-15]
def run(fix):
    C=camp.apply_n3(json.load(open('constants/constants_b1.json')),'constants/n3_b1.json'); t7=dict(C['t7'])
    orig=camp.cascade
    if fix:
        t7['Cg0']+=5.3e-4; t7['Cg2']+=5.3e-4+.08; t7['Cx']+=1.3e-3
        def casc(lam,dt,P,R1=0.,RIs=0.):
            d=dt-arb('0.15')*camp.SWF
            if float(d.lower())<0: d=arb(0)
            return orig(lam,d,P,2*R1,2*RIs)
        camp.cascade=casc
    R=camp.integrate(C,F0,t7); h=camp.handoff(C,R,(180,180)); camp.cascade=orig
    return R,h
a,ha=run(False); b,hb=run(True)
U=camp.U
print('A_j',{j:(U(v),) for j,v in ha['A'].items()} if 0 else ha['A'],'->',hb['A']); print('lim',ha['lim'],'\n ->',hb['lim'])
print('max ratio aF per slab',{j:max(U(q)/U(p) for p,q in zip(a['aF'][j],b['aF'][j])) for j in a['aF']})
