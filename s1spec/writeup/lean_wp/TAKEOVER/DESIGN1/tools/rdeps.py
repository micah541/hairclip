#!/usr/bin/env python3
"""Reverse import closure (text scan of `import` lines) of given modules in lean/CWFlow + lean/CWFlow/../HairclipGlue.
Usage: rdeps.py <repo> Mod1 Mod2 ...   (module names relative to CWFlow.Hairclip, e.g. SA.Consts)
Prints the number of modules that must be rebuilt if the given module is edited, and whether heavy modules are hit."""
import os, re, sys
repo = sys.argv[1]; root = os.path.join(repo, 'lean')
imp = {}
for dp, dn, fn in os.walk(root):
    if '.lake' in dp: continue
    for f in fn:
        if not f.endswith('.lean'): continue
        p = os.path.join(dp, f)
        mod = os.path.relpath(p, root)[:-5].replace(os.sep, '.')
        deps = []
        for l in open(p, encoding='utf-8', errors='replace'):
            m = re.match(r'\s*import\s+([\w.]+)', l)
            if m: deps.append(m.group(1))
            elif l.strip() and not l.startswith('--') and not l.startswith('/-') and not l.startswith('import') and deps: break
        imp[mod] = deps
rev = {}
for m, ds in imp.items():
    for d in ds: rev.setdefault(d, set()).add(m)
def closure(m):
    seen = set(); st = [m]
    while st:
        x = st.pop()
        for y in rev.get(x, ()):
            if y not in seen: seen.add(y); st.append(y)
    return seen
for a in sys.argv[2:]:
    m = a if a.startswith('CWFlow') else 'CWFlow.Hairclip.' + a
    if m not in imp: print(a, 'NOT FOUND'); continue
    c = closure(m)
    heavy = sorted(x for x in c if 'HairclipGlue' in x or '.Curve.' in x)
    top = {}
    for x in c:
        k = x.split('.')[2] if x.startswith('CWFlow.Hairclip.') else x.split('.')[1]
        top[k] = top.get(k, 0) + 1
    print(f'{a}: {len(c)} importers; heavy: {heavy[:6]}; by dir: ' + ', '.join(f'{k}:{v}' for k, v in sorted(top.items(), key=lambda t: -t[1])[:14]))
