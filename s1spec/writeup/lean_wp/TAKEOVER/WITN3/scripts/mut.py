"""Negative tests on the FILES.   usage: mut.py TABLE OUT [KEY ...]
Without KEY: one printed digit is altered in one instance of every kind of per-cell number ('c.kind', another cell for every kind); with KEY: in these keys.  Decimals: last digit, one unit in the unsafe direction (down; up for the lower bounds in LOW);
dyadic numbers: the 6th digit of the numerator.  The altered keys are printed; the check program must then report a failure in each of these cells."""
import sys, json, re, decimal as d
T, O = sys.argv[1:3]; t = json.load(open(T)); LOW = ('mc', 'm', 'r0', 'xl')
def alt(k, s):
    kind = re.sub(r'^\d+\.', '', k).split('.')[-1] if re.match(r'^\d+\.', k) else k.split('.')[-1]; kind0 = re.sub(r'^\d+\.', '', k).split('.')[0]
    if '/2^' in s:
        n, e = s.split('/2^'); g = n.lstrip('-'); i = min(5, len(g) - 1); g = g[:i] + str((int(g[i]) + 1) % 10) + g[i + 1:]; return ('-' if n[0] == '-' else '') + g + '/2^' + e
    v = d.Decimal(s); u = d.Decimal((0, (1,), v.as_tuple().exponent)); return format(v + u if kind0 in LOW or kind in LOW else v - u, 'e')
keys = sys.argv[3:]
if not keys:
    K = {}
    for k in t:
        m = re.match(r'^(\d+)\.(.*)$', k)
        if m: K.setdefault(m[2], []).append(int(m[1]))
    keys = []
    for i, (kind, cs) in enumerate(K.items()):
        cs = [c for c in sorted(cs) if t['%d.%s' % (c, kind)] not in ('0', '0/2^120', '0/2^130')]; keys.append('%d.%s' % (cs[(len(cs) // 7 + 5 * i) % len(cs)], kind))
for k in keys: t[k] = alt(k, t[k])
json.dump(t, open(O, 'w'), indent=0); print(json.dumps(keys))
