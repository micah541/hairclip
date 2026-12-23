"""REPORT.md from the template (first argument) and out/SUMMARY.json: count table, open rows, smallest room per structure"""
import json,sys,os,collections
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'); S=json.load(open(D+'/out/SUMMARY.json')); G=collections.OrderedDict()
def room(r):
    if r.get('room_rel') is None: return None
    return abs(r['room_rel']) if r['sense']!='<=' else r['room_rel']
for r in S['rows']:
    k='ChartNum' if r['field'].startswith('ChartNum') else r['field'].split(' ')[0].rsplit('.',1)[0]; g=G.setdefault(k,[collections.Counter(),None]); g[0][r['status']]+=1; v=room(r)
    if r['status']=='PASS' and v is not None and v>=0 and (g[1] is None or v<g[1][0]): g[1]=(v,r['field'])
T=S['total']; c='**%d rows: %d PASS, %d UNDECIDED, %d FAIL, %d HAND.** (A row is one Lean inequality or one part of it.)\n\n| Lean structure | PASS | UNDECIDED | FAIL | smallest relative room of the own bound |\n|---|---|---|---|---|\n'%(sum(T.values()),T.get('PASS',0),T.get('UNDECIDED',0),T.get('FAIL',0),T.get('HAND',0))
for k in sorted(G): n,m=G[k]; c+='| `%s` | %d | %d | %d | %s |\n'%(k,n['PASS'],n['UNDECIDED'],n['FAIL'],'' if m is None else '%.1e (`%s`)'%(m[0],m[1].split('.',1)[-1]))
o=[r for r in S['rows'] if r['status'] not in('PASS','HAND')]; o='No row is open.' if not o else 'Open rows:\n\n'+'\n'.join('- `%s`: own upper bound %s, Lean %s'%(r['field'],r['own_hi'],r['lean']) for r in o)
open(D+'/REPORT.md','w').write(open(sys.argv[1]).read().replace('@@COUNTS@@',c).replace('@@OPEN@@',o))
