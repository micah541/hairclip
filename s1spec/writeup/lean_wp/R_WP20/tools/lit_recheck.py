#!/usr/bin/env python3
"""Independent (not numerics_table) exact recheck of the 227 @cert literals of E02S/Const.lean:
 (i) the e02C literal == the tag's lit; (ii) direction, exact Fractions, against the value read from the certificate file;
 (iii) the tag's raw == the certificate value.  JSON numbers are compared as exact binary doubles."""
import re, json, sys
from fractions import Fraction as Fr
P='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S/Const.lean'
t=open(P,encoding='utf-8').read().replace('\r\n','\n')
i=t.index('def e02C '); inst={m.group(1):m.group(2) for m in re.finditer(r'^  (\w+) := (-?[0-9][0-9.eE+-]*)',t[i:],re.M)}
tags=re.findall(r'@cert file=(\S+) key=(".*?"|\S+) raw=(\S+) lit=(\S+) dir=(\w+) kind=(\w+) -/\n\s*(\w+) :',t)
print('tags',len(tags),'instance fields',len(inst))
cache={}
def load(f):
    if f not in cache: cache[f]=json.load(open(f)) if f.endswith('.json') else open(f).read()
    return cache[f]
def resolve(f,key):
    d=load(f)
    if key.startswith('re:'):
        m=re.search(key[3:], d if isinstance(d,str) else open(f).read()); s=m.group(1)
        return Fr(float(s)) if f.endswith('.json') else Fr(s)
    key=key.strip('"'); parts=key.split('/')
    def walk(o,ps):
        if not ps:
            if isinstance(o,dict): o=o['raw'] if 'raw' in o else o['value']
            return [Fr(float(o))] if not isinstance(o,str) else [Fr(o)]
        h=ps[0]
        if h=='*': return [v for kk in o for v in walk(o[kk],ps[1:])]
        return walk(o[h],ps[1:])
    return max(walk(d,parts))
bad=0; unres=0; rooms=[]
for f,key,raw,lit,dr,kind,name in tags:
    if inst.get(name) is None or Fr(inst[name])!=Fr(lit): print('LIT != INSTANCE',name,inst.get(name),lit); bad+=1
    try: v=resolve(f,key)
    except Exception as e:
        unres+=1; print('UNRESOLVED',name,key,repr(e)[:80]); continue
    L=Fr(lit)
    if v!=Fr(float(raw)) and v!=Fr(raw): print('RAW != CERT',name,raw,float(v)); bad+=1
    good = (L>=v) if dr=='up' else (L<=v) if dr=='down' else (L==v)
    if not good: print('DIRECTION FAIL',name,dr,lit,float(v)); bad+=1
    rooms.append((abs(float((L-v)/v)) if v else 0.0,name,dr))
rooms.sort()
print('zero-room (lit == cert double exactly):',[(n,d) for r,n,d in rooms if r==0.0])
print('smallest nonzero rel rooms:',[(n,'%.2e'%r) for r,n,d in rooms if r>0][:6])
print('largest rel rooms:',[(n,'%.2e'%r) for r,n,d in rooms[-8:]])
print('bad',bad,'unresolved',unres,'checked',len(rooms)); sys.exit(bad!=0 or unres!=0)
