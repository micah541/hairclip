#!/usr/bin/env python3
"""Split a gen_checks compile log into {name: text} (default pp) and {name: text} (pp.all); usage: split_checks.py log out.json"""
import sys,json,re
cur=None; d={}
for ln in open(sys.argv[1],encoding='utf-8'):
    m=re.match(r'"@@MARK(-PPALL)? (\S+)" : String',ln)
    if m: cur=('ppall:' if m.group(1) else 'pp:')+m.group(2); d[cur]=''; continue
    if ln.startswith('== '): cur=None; continue
    if cur: d[cur]+=ln
json.dump(d,open(sys.argv[2],'w'),indent=1,ensure_ascii=False,sort_keys=True); print(len(d),'entries')
