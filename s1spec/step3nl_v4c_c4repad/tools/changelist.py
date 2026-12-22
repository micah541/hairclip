"""out/CHANGE_LIST.md (field-level) and out/patch/<file>.patch (exact, line-level, LF-normalised) : repo Lean tree -> shadow.  Not applied."""
import os, re, glob, json, difflib, hashlib
from fractions import Fraction as F
R = '/home/claude/s1spec/step3nl_v4c_c4repad'; SH = R + '/final'; L = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'; P = R + '/out/patch'
os.makedirs(P, exist_ok=True); out = []; summ = []
cm = {(c['file'], c['field']): c for c in json.load(open(R + '/out/changes.json'))['changes']}
for p in sorted(glob.glob(SH + '/**/*.lean', recursive=True)):
    f = os.path.relpath(p, SH); a = open(f'{L}/{f}', encoding='utf-8', newline='').read(); crlf = '\r\n' in a; al = a.replace('\r\n', '\n').split('\n'); bl = open(p, encoding='utf-8').read().replace('\r\n', '\n').split('\n')
    if al == bl: continue
    assert len(al) == len(bl), (f, len(al), len(bl)); val = []; com = 0
    for i, (x, y) in enumerate(zip(al, bl), 1):
        if x == y: continue
        mx, my = [re.match(r'^  (\w+) := ([-+0-9.eE]+)', z) for z in (x, y)]
        if mx and my and F(mx.group(2)) != F(my.group(2)): val.append((i, mx.group(1), mx.group(2), my.group(2)))
        elif 'raw=' in x or 'lit=' in x or x.lstrip().startswith(('--', '/-', '@cert')) or (mx and my): com += 1
        else: val.append((i, '?', x.strip()[:150], y.strip()[:150]))
    open(f"{P}/{f.replace('/', '_')}.patch", 'w', newline='\n').writelines(l + '\n' for l in difflib.unified_diff(al, bl, 'a/lean/CWFlow/Hairclip/' + f, 'b/lean/CWFlow/Hairclip/' + f, n=0, lineterm=''))
    summ.append((f, len(val), com, 'CRLF' if crlf else 'LF', hashlib.sha256(open(f'{L}/{f}', 'rb').read()).hexdigest()[:16]))
    if val: out.append(f'\n## {f}\n\n| line | field | old | new | kind |\n|---|---|---|---|---|\n' + '\n'.join(f"| {i} | {n} | `{o}` | `{w}` | {'certified field' if (f, n) in cm else 'derived (ModArith fact)' if f.startswith('ModM') else ''} |" for i, n, o, w in val))
hd = '# Lean change list (NOT applied)\n\nLines refer to the repo files with the sha256 prefix given; exact line patches in out/patch/.\n\n| file | value lines changed | comment/tag lines changed | EOL | repo sha256 |\n|---|---|---|---|---|\n' + '\n'.join('| ' + ' | '.join(map(str, s)) + ' |' for s in summ) + '\n'
open(R + '/out/CHANGE_LIST.md', 'w').write(hd + '\n'.join(out) + '\n'); print(hd)
