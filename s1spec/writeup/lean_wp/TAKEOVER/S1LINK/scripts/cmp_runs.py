"""run2/out against out: every result file must be equal apart from time and argv fields"""
import json,glob,os; D=os.path.dirname(os.path.abspath(__file__)); n=0; bad=[]; miss=[]
def cl(d):
    if isinstance(d,dict): return {k:cl(v) for k,v in d.items() if k not in('seconds','time','argv')}
    return [cl(x) for x in d] if isinstance(d,list) else d
for f in sorted(glob.glob(D+'/../out/*.json')):
    b=os.path.basename(f)
    if b.startswith(('chain','contain','tubecheck','SUMMARY','litcheck','untouched')): continue
    g=D+'/../run2/out/'+b
    if not os.path.exists(g): miss.append(b); continue
    n+=1
    if cl(json.load(open(f)))!=cl(json.load(open(g))): bad.append(b)
print('files equal',n-len(bad),'different',bad,'missing',miss)
