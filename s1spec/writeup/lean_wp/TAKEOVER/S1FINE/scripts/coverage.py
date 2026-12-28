"""field names of every premise structure (Lean text) against the rows of out/SUMMARY.json"""
import sys,os,re,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from leanx import strip_comments,ROOT
rows=[r['field'] for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','SUMMARY.json')))['rows']]
T={}
for d,_,fs in os.walk(ROOT):
    for f in fs:
        if f.endswith('.lean'):
            s=strip_comments(open(os.path.join(d,f),encoding='utf-8').read())
            for m in re.finditer(r'^structure (\w+)([^\n]*(?:\n(?!  \w+ :|  \w+ :)[^\n]*)*)\n((?:  .*\n|\n)*)',s,re.M): T.setdefault(m[1],[]).append((os.path.relpath(os.path.join(d,f),ROOT),re.findall(r'^  (\w+(?: \w+)*) :',m[0],re.M)))
for st in sys.argv[1:]:
    for f,fl in T.get(st,[('NOT FOUND',[])]):
        a=[y for x in fl for y in x.split()]; print(st,f,len(a),'missing:',[x for x in a if not any(re.search(r'(?<![\w])'+re.escape(x)+r'(?![A-Za-z])',r) for r in rows)])
