import json,sys
R=[json.loads(l) for l in open(sys.argv[1])]
for r in R[-int(sys.argv[2]):]: print(r['i'],r['ok'],r['bad'],'M',r.get('M'),'K',r.get('K'),'room r0,r3 %.4f %.4f'%(r['r0'][2],r['r3'][2]) if 'r0' in r else '',r.get('t'),r.get('rss'))
print(len(R),'bad:',[r['i'] for r in R if not r['ok']])
