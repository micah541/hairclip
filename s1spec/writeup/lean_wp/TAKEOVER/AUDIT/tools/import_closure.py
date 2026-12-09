#!/usr/bin/env python3
"""Import closure of a Lean module inside a CWFlow tree (text scan of `import` lines).
usage: import_closure.py <lean_root> <Module.Name> [--within CWFlow.Hairclip]"""
import sys, re, os
root, mod = sys.argv[1], sys.argv[2]
def path(m): return os.path.join(root, *m.split('.')) + '.lean'
seen, stack = set(), [mod]
while stack:
    m = stack.pop()
    if m in seen or not m.startswith('CWFlow'): continue
    p = path(m)
    if not os.path.exists(p): print('MISSING', m); continue
    seen.add(m)
    for line in open(p, encoding='utf-8'):
        mm = re.match(r'\s*(?:public\s+)?import\s+(\S+)', line)
        if mm: stack.append(mm.group(1))
        elif line.strip() and not line.startswith(('--', '/-', 'module')) and 'import' not in line: 
            if not line.lstrip().startswith(('-', '*', ' ')): break
for m in sorted(seen): print(m)
