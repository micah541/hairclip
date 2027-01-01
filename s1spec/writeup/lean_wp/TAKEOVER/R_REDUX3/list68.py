import json
j=json.load(open('REDUX3/out/coverage_FJ.json')); print(j['comparison'],j['clauses'])
n=0
for o in j['rows']:
    c=o['lean_clause']
    if c['cmp'] not in('agree',) and not c['cmp'].startswith('square'):
        n+=1; print(n,c['cmp'],'|',o['premise'],o['structure'],o['clause'],'|',o['output'],len(o['rows']),'|',c.get('sample'),[ (a[0][-30:],a[1][:60]) for a in c.get('notes',[])[:2]])
