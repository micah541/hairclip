"""for out/changes.json: (1) hard-coded duplicates of every old literal elsewhere in the shadow tree; (2) import closure (modules to recompile) of the changed files.  output out/consumers.json"""
import json, re, os, glob
from fractions import Fraction as Fr
R = '/home/claude/s1spec/step3nl_v4c_c4repad'; SH = R + '/shadow'; LEAN = '/mnt/c/Users/micahw/hairclip/lean'
ch = json.load(open(R + '/out/changes.json'))['changes']; old = {}
for c in ch: old.setdefault(abs(Fr(c['old'])), []).append(c['file'] + ':' + c['field'])
num = re.compile(r'(?<![\w.])\d+\.\d+(?:[eE][-+]?\d+)?(?![\w.])'); dup = []
for f in sorted(glob.glob(SH + '/**/*.lean', recursive=True)):
    for i, l in enumerate(open(f, encoding='utf-8'), 1):
        for m in num.findall(l):
            q = Fr(m)
            if q in old and len(m) > 6: dup.append((os.path.relpath(f, SH), i, m, old[q], l.strip()[:160]))
mods = {}
for f in glob.glob(LEAN + '/CWFlow/**/*.lean', recursive=True):
    m = os.path.relpath(f, LEAN)[:-5].replace('/', '.'); mods[m] = set(re.findall(r'^(?:public )?import (CWFlow[\w.]*)', open(f, encoding='utf-8').read(), re.M))
files = sorted({c['file'] for c in ch} | {'ModM/Arith.lean'}); root = {'CWFlow.Hairclip.' + f[:-5].replace('/', '.') for f in files}
def clo(rs):
    s = set(rs); go = True
    while go:
        n = {m for m, im in mods.items() if im & s} - s; go = bool(n); s |= n
    return s
cl = clo(root); per = {r: len(clo({r})) - 1 for r in root}
aggr = sorted(m for m in cl if re.search(r'\.All\d*$|HairclipMain', m))
json.dump(dict(duplicates=dup, changed_files=files, recompile=sorted(cl), n_recompile=len(cl), dependants_per_file=per, aggregators=aggr), open(R + '/out/consumers.json', 'w'), indent=1)
print('changed files', files); print('recompile closure', len(cl), per); print('duplicates', len(dup)); [print(' ', d) for d in dup]
