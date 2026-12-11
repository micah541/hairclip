import sys, os, re
root = sys.argv[1]; target = sys.argv[2]
mods = {}
for d, _, fs in os.walk(os.path.join(root, 'CWFlow')):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f); m = os.path.relpath(p, root)[:-5].replace(os.sep, '.')
            imps = []
            for line in open(p, encoding='utf-8'):
                mm = re.match(r'\s*import\s+(.*)', line)
                if mm: imps += mm.group(1).split()
            mods[m] = imps
rev = {}
for m, ims in mods.items():
    for i in ims: rev.setdefault(i, []).append(m)
dep = set(); st = [target]
while st:
    x = st.pop()
    for y in rev.get(x, []):
        if y not in dep: dep.add(y); st.append(y)
dep.add(target)
order = []; seen = set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for i in mods.get(m, []):
        if i in dep: visit(i)
    order.append(m)
for m in sorted(dep): visit(m)
for m in order: print(m.replace('.', '/') + '.lean')
