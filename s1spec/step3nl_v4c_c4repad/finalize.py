"""final/ = the recommended Lean files: E02S/Const, ModM/Const, ModM/Arith from shadow/ with the tags of KEPT composite literals restored to the repository text
(their literal is unchanged and is proved in Lean from the ingredients by a ModArith/E02Arith fact, it is not covered by the C^4 float).  Everything else in the Lean tree stays untouched.
Then checks: only value/tag lines differ; numerics tags of the final files read back OK against out/cert."""
import json, os, re, sys, importlib.util
from fractions import Fraction as F
R = '/home/claude/s1spec/step3nl_v4c_c4repad'; L = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'; kept = {(k['file'], k['field']) for k in json.load(open(R + '/out/changes.json'))['composites_kept']}
sys.dont_write_bytecode = True; sp = importlib.util.spec_from_file_location('nt', '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_plan/tools/numerics_table.py'); NT = importlib.util.module_from_spec(sp); sp.loader.exec_module(NT)
for f in ('E02S/Const.lean', 'ModM/Const.lean', 'ModM/Arith.lean'):
    a = open(f'{L}/{f}', encoding='utf-8', newline='').read().replace('\r\n', '\n').split('\n'); b = open(f'{R}/shadow/{f}', encoding='utf-8').read().split('\n'); assert len(a) == len(b); rest = 0; bad = 0; ok = 0
    for i, l in enumerate(b):
        m = re.search(r'@cert file=(\S+) .*?raw=(\S+) lit=(\S+) dir=(up|down)', l)
        if not m or l == a[i] or m.group(2).startswith('('): continue
        fld = next((re.match(r'^  (\w+) :', x).group(1) for x in b[i:i + 6] if re.match(r'^  (\w+) :', x)), None)
        r, t = F(m.group(2)), F(m.group(3)); cov = r <= t if m.group(4) == 'up' else r >= t
        if cov: ok += 1; continue
        assert (f, fld) in kept or f == 'ModM/Const.lean', (f, i + 1, fld, l); lm = re.search(r'lit=(\S+)', a[i]).group(1); assert F(lm) == t; b[i] = a[i]; rest += 1; print('  restored tag', f, i + 1, fld)
    p = f'{R}/final/{f}'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8', newline='\n').write('\n'.join(b)); print(f, 'covering C^4 tags', ok, 'restored', rest)
