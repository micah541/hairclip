#!/usr/bin/env python3
"""For each live E02S file (+Cells/E02SLink): last compile run whose recorded source hash = live hash, rc=0;
and staleness: no E02S import acquired its current hash in a later run than the importer's last compile."""
import hashlib, os, re, sys, glob
WP='/home/claude/s1spec/writeup/lean_wp'
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
runs=[('WP20P','Z'),('WP20Q','Z'),('WP20R','Z'),('WP20R','Y'),('WP20R','X')]
def h(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
def rec(d,run,f):
    out=[]
    for suf in ['','_pre','_post']:
        p=f'{WP}/{d}/logs/sha_{f}_{run}{suf}.txt'
        if os.path.exists(p): out.append(open(p).read().split()[0])
    return out
def rc(d,run,f):
    p=f'{WP}/{d}/logs/raw_{f}_{run}.log'
    if not os.path.exists(p): return None
    t=open(p,errors='replace').read()
    m=re.findall(r'rc=(\d+)',t)
    err=len(re.findall(r'error:',t))
    return (m[-1] if m else '?', err)
files=sorted(f[:-5] for f in os.listdir(L+'/E02S') if f.endswith('.lean'))
last={}; first={}; bad=0
for f in files+['E02SLink']:
    live=h(L+('/Cells/' if f=='E02SLink' else '/E02S/')+f+'.lean')
    for i,(d,run) in enumerate(runs):
        r=rec(d,run,f)
        if r and all(x==live for x in r):
            c=rc(d,run,f)
            if c and c[0]=='0' and c[1]==0:
                last[f]=i; first.setdefault(f,i)
    if f not in last: print('NO MATCHING rc=0 RECORD',f); bad+=1
imp={}
for f in files:
    t=open(f'{L}/E02S/{f}.lean').read()
    imp[f]=[m for m in re.findall(r'^import CWFlow\.Hairclip\.E02S\.(\w+)',t,re.M)]
def clos(f,seen=None):
    seen=set() if seen is None else seen
    for g in imp.get(f,[]):
        if g not in seen: seen.add(g); clos(g,seen)
    return seen
for f in files:
    if f not in last: continue
    for g in clos(f):
        if g in first and first[g]>last[f]:
            print('STALE',f,'compiled',runs[last[f]],'but import',g,'current hash first compiled',runs[first[g]]); bad+=1
for f in files+['E02SLink']:
    if f in last: print(f, 'first',runs[first[f]], 'last',runs[last[f]])
t=open(f'{L}/Cells/E02SLink.lean').read(); print('E02SLink imports',re.findall(r'^import (\S+)',t,re.M))
print('BAD',bad)
