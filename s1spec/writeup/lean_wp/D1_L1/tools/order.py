"""topological order of the D1_L1 files (Asm1*, PW1*) by their imports"""
import re, os
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
fs = sorted(f[:-5] for f in os.listdir(H) if re.match(r'^(Asm1|PW1)\w*\.lean$', f))
dep = {f: [m for m in re.findall(r'^import CWFlow\.Hairclip\.SAD1\.(\w+)', open(H + f + '.lean').read(), re.M) if m in fs] for f in fs}
out, seen = [], set()
def visit(f):
    if f in seen: return
    seen.add(f)
    for d in dep[f]: visit(d)
    out.append(f)
for f in fs: visit(f)
print(' '.join(out))
