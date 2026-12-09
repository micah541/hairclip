#!/usr/bin/env python3
"""Topologically ordered reverse-import closure (tracked modules only) of the edited files. usage: rdeps_order.py out.txt"""
import re, sys
root = '/mnt/c/Users/micahw/hairclip/lean/'
files = [l.strip() for l in open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/WAVE0/out/tracked_lean.txt')]
mods = {f[:-5].replace('/', '.'): f for f in files}
imp = {m: [x for x in re.findall(r'^import\s+(\S+)', open(root + f, encoding='utf-8').read(), re.M) if x in mods] for m, f in mods.items()}
edited = ['CWFlow.Hairclip.LemmaU.B3bcStrict', 'CWFlow.Hairclip.LemmaU.Spec', 'CWFlow.Hairclip.LemmaU.Closure',
          'CWFlow.Hairclip.Glue.BootstrapInst', 'CWFlow.Hairclip.Glue.LateClosedInst']
aff = set(edited); ch = True
while ch:
    ch = False
    for m, ii in imp.items():
        if m not in aff and any(i in aff for i in ii): aff.add(m); ch = True
order = []; done = set()
def visit(m):
    if m in done: return
    done.add(m)
    for i in imp[m]:
        if i in aff: visit(i)
    order.append(m)
for m in sorted(aff): visit(m)
open(sys.argv[1], 'w').write('\n'.join(mods[m] for m in order) + '\n')
print(len(order)); print('\n'.join(order))
