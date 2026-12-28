"""Negative tests for padded tables (pad 1e-3): the numbers KEY are multiplied by 0.998 (dyadic numbers: the numerator).   usage: mut2.py TABLE OUT KEY ..."""
import sys, json, decimal as d
T, O = sys.argv[1:3]; t = json.load(open(T))
def alt(s):
    if '/2^' in s: n, e = s.split('/2^'); return '%d/2^%s' % (int(n) * 998 // 1000, e)
    return format(d.Decimal(s) * d.Decimal('0.998'), 'e')
for k in sys.argv[3:]: t[k] = alt(t[k])
json.dump(t, open(O, 'w'), indent=0)
