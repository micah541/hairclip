#!/usr/bin/env python3
"""Cross-check LITERAL_TABLE.md (Lemma U re-tune bhat101) against the Lean tree.
For every old literal of the table: find ALL occurrences in lean/CWFlow (any file), by mantissa-digit
search (so 4.8735e-6, 4.8735·10⁻⁶, 48735/10^10, 0.0000048735 are all caught), and report occurrences
that the table does not list.  Read-only.  Usage: check_literals.py <repo> <LITERAL_TABLE.md>"""
import re, sys, os, json
repo, table = sys.argv[1], sys.argv[2]
root = os.path.join(repo, 'lean', 'CWFlow')
rows = []
for line in open(table, encoding='utf-8'):
    if not line.startswith('|') or line.startswith('| quantity') or line.startswith('|---'):
        continue
    c = [x.strip() for x in line.strip().strip('|').split('|')]
    name, old, new, chg = c[0], c[1].strip('`'), c[2].strip('`'), c[3]
    occ = set()
    for m in re.finditer(r'([A-Za-z0-9_/]+\.lean):(\d+)( \(comment\))?', c[6]):
        occ.add((m.group(1), int(m.group(2))))
    rows.append((name, old, new, chg, occ))
def mant(s):
    s = s.lower()
    m = s.split('e')[0].replace('.', '').lstrip('0')
    return m.rstrip('0') if '.' in s.split('e')[0] else m
files = []
for dp, dn, fn in os.walk(root):
    for f in fn:
        if f.endswith('.lean'):
            files.append(os.path.join(dp, f))
out = []
for name, old, new, chg, occ in rows:
    mo = mant(old)
    if len(mo) < 4:
        pat = re.escape(old)
    else:
        # digits possibly separated by '.' ; not preceded/followed by a digit
        pat = r'(?<![0-9.])0*\.?0*' + r'\.?'.join(mo) + r'(?![0-9])'
    rx = re.compile(pat)
    found = set()
    for f in files:
        rel = os.path.relpath(f, os.path.join(root, 'Hairclip'))
        for i, l in enumerate(open(f, encoding='utf-8', errors='replace'), 1):
            if rx.search(l):
                found.add((rel, i, l.strip()[:150]))
    listed = {(a, b) for a, b in occ}
    extra = sorted(x for x in found if (x[0], x[1]) not in listed)
    missing = sorted(listed - {(a, b) for a, b, _ in found})
    out.append(dict(name=name, old=old, new=new, changes=chg, n_listed=len(listed), n_found=len(found),
                    not_in_table=extra, listed_not_found=missing))
json.dump(out, sys.stdout, indent=1, ensure_ascii=False)
