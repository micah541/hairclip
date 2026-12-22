import json,os
S='/tmp/claude-1000/s/232534144914/scratchpad'
def cl(o):
    if isinstance(o,dict): return {k:cl(v) for k,v in o.items() if k not in('args','inputs','code') and not any(w in k.lower() for w in('cpu','wall','time_s','elapsed','sha','seconds'))}
    return [cl(v) for v in o] if isinstance(o,list) else o
n=0
for f in ('nl_terms43','lin43','closure43','closure43_off','ycomp43','ycomp43_off','amp43','amp43_off','h1check43','clam_wide_0','clam_wide_1e-10'):
    a,b=(cl(json.load(open(f'{S}/{r}/{f}.json'))) for r in('r1','r2')); print(f,a==b)
