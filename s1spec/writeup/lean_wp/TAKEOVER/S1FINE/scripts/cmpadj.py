"""adj_A.pkl before and after F-3: overlap, largest midpoint difference, radii"""
import pickle,os; from flint import arb,ctx; ctx.prec=300; D=os.path.dirname(os.path.abspath(__file__)); a,b=[pickle.load(open(D+p,'rb')) for p in('/../tmp/pre_fix/adj_A.pkl','/../data/adj_A.pkl')]
for lo,hi in ((0,4),(4,548)):
    P=[(arb(*x),arb(*y),j) for i in range(lo,hi) for j,(x,y) in enumerate(zip(a['pieces'][i],b['pieces'][i]))]; print('pieces',lo,hi,'coefficients',len(P),'all overlap',all(x.overlaps(y) for x,y,_ in P),'largest mid diff',max(float(abs(x-y).mid()) for x,y,_ in P),'identical',sum(x.mid()==y.mid() and x.rad()==y.rad() for x,y,_ in P)); print('  node radii old/new',max(float(x.rad()) for x,y,j in P if j==0),max(float(y.rad()) for x,y,j in P if j==0))
