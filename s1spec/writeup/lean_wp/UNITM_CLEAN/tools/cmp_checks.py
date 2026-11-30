#!/usr/bin/env python3
"""Compare pre/post statement dumps (split_checks.py output). usage: cmp_checks.py pre.json preFFc.json preFF.json post.json out.json
Text compared (trailing whitespace stripped) after removing the declaration's own name from the first line ('@Name :' / 'theorem Name' ...)."""
import sys,json,re
pre,ffc,ff,post=(json.load(open(p)) for p in sys.argv[1:5])
def body(k,t):
    nm=k.split(':',1)[1]
    return t.replace(nm,'<NAME>',1).rstrip()
rep={'identical':[],'changed':[],'missing_in_post':[]}
def cmp(tag,src,mapname=lambda n:n):
    for k,t in sorted(src.items()):
        pp,nm=k.split(':',1); k2=pp+':'+mapname(nm)
        if k2 not in post: rep['missing_in_post'].append(tag+' '+k); continue
        (rep['identical'] if body(k,t)==body(k2,post[k2]) else rep['changed']).append(tag+' '+k+' -> '+k2)
cmp('pre',pre); cmp('FFc',ffc,lambda n:n.replace('.ModM.FFc.','.ModM.')); cmp('FFDerive',ff)
out={k:(v if k!='identical' else len(v)) for k,v in rep.items()}; out['identical_list']=rep['identical']
json.dump(out,open(sys.argv[5],'w'),indent=1,ensure_ascii=False)
print('identical',len(rep['identical'])); print('changed',rep['changed']); print('missing',rep['missing_in_post'])
