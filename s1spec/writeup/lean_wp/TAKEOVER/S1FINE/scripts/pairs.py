"""compare out/ with INDEP_CHECK/out (read only): same fields, statuses, literals and values; and list thin rows"""
import json,os; D=os.path.dirname(os.path.abspath(__file__)); N=json.load(open(D+'/../out/SUMMARY.json')); O=json.load(open(D+'/../../INDEP_CHECK/out/SUMMARY.json'))
n={r['field']:r for r in N['rows']}; o={r['field']:r for r in O['rows']}
print('new',len(n),N['total'],'old',len(o),O['total']); print('only old',[k for k in o if k not in n]); print('only new',[k for k in n if k not in o])
c=[k for k in n if k in o]; print('literal differs',[k for k in c if n[k]['lean']!=o[k]['lean']]); print('status differs',[(k,o[k]['status'],n[k]['status']) for k in c if n[k]['status']!=o[k]['status']])
d=[k for k in c if (n[k].get('own_lo'),n[k].get('own_hi'))!=(o[k].get('own_lo'),o[k].get('own_hi'))]; print('stored bound differs in',len(d),'rows')
for k in d[:60]: print('  ',k,o[k].get('own_hi'),n[k].get('own_hi'))
