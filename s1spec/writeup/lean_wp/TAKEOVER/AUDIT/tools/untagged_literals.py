#!/usr/bin/env python3
"""Heuristic: list `def`/`structure`/`abbrev` declarations that contain decimal literals
(d.d, de-d) and have no `@cert` in their docstring or body.  Reports per file.
usage: untagged_literals.py <Hairclip dir> [closure.txt]   (closure.txt = module list to restrict to)"""
import sys, re, os, collections
root = sys.argv[1]
only = None
if len(sys.argv) > 2:
    only = set(l.strip() for l in open(sys.argv[2]) if l.strip())
LIT = re.compile(r'(?<![\w.])(\d+\.\d+(?:e-?\d+)?|\d+e-?\d+)(?![\w.])')
DECL = re.compile(r'^(?:noncomputable\s+|private\s+|protected\s+)*(def|structure|abbrev)\s+(\S+)')
ANY = re.compile(r'^(?:noncomputable\s+|private\s+|protected\s+|@\[.*\]\s*)*(def|structure|abbrev|theorem|lemma|instance|example|end|namespace|section|open|variable|#)')
res = collections.defaultdict(list)
for dp, dn, fn in os.walk(root):
    for f in fn:
        if not f.endswith('.lean'): continue
        p = os.path.join(dp, f)
        mod = 'CWFlow.Hairclip.' + os.path.relpath(p, root)[:-5].replace(os.sep, '.')
        if only is not None and mod not in only: continue
        L = open(p, encoding='utf-8').read().split('\n')
        i = 0
        while i < len(L):
            m = DECL.match(L[i])
            if not m: i += 1; continue
            # docstring before
            j = i - 1; doc = []
            while j >= 0 and not ANY.match(L[j]) and L[j].strip() != '':
                doc.append(L[j]); j -= 1
                if L[j+1].lstrip().startswith('/--'): break
            k = i + 1
            while k < len(L) and not ANY.match(L[k]) and not L[k].startswith('/--'): k += 1
            body = '\n'.join(L[i:k]); code = re.sub(r'/-.*?-/', '', body, flags=re.S); code = re.sub(r'--.*', '', code)
            lits = LIT.findall(code)
            if lits and '@cert' not in body and '@cert' not in '\n'.join(doc):
                res[mod].append((m.group(1), m.group(2), len(lits), sorted(set(lits))[:6]))
            i = k
tot = 0
for mod in sorted(res):
    n = sum(x[2] for x in res[mod]); tot += n
    print(f'{mod}: {len(res[mod])} decls, {n} literals')
    for kind, name, c, ex in res[mod][:12]:
        print(f'    {kind} {name}: {c}  e.g. {ex}')
print('TOTAL untagged literals in defs/structures:', tot)
