#!/usr/bin/env python3
"""SAHypT (SAD1/HypT.lean) fields vs SAHyp (SA/Hyp.lean): same names and text except chart, dprof; extra: tip."""
import re
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
def fields(p, start):
    s = open(p).read(); s = s[s.index(start):]; body = s[:s.index('\n\n')].split('\n')[1:]; out = {}; cur = None
    for l in body:
        m = re.match(r'  (\w+) : (.*)', l)
        if m: cur = m.group(1); out[cur] = m.group(2)
        else: out[cur] += '\n' + l
    return out
a = fields(f'{H}/SA/Hyp.lean', 'structure SAHyp '); b = fields(f'{H}/SAD1/HypT.lean', 'structure SAHypT ')
miss = [k for k in a if k not in b]; extra = [k for k in b if k not in a]; diff = [k for k in a if k in b and a[k] != b[k]]
print('missing', miss, 'extra', extra, 'differ', diff, 'order equal', [k for k in a] == [k for k in b if k in a])
for k in diff: print(f'  {k}: SAHyp: {a[k]}\n  {k}: SAHypT: {b[k]}')
assert miss == [] and extra == ['tip'] and diff == ['chart', 'dprof']
