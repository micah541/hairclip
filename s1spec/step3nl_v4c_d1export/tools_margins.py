#!/usr/bin/env python3
"""room table: d1_tree_v3 (export literals) vs CONV_FIX2 d1_tree_v2 (exact Fractions from the stored strings; pad 1e-9)."""
import json
from fractions import Fraction as Fr
v3 = json.load(open('/home/claude/s1spec/step3nl_v4c_d1export/out/d1_tree_v3.json'))['targets']
v2 = json.load(open('/home/claude/s1spec/writeup/lean_wp/CONV_FIX2/replay/out/d1_tree_v2.json'))['targets']
print('SAlit targets, levels 0,1: room = margin - 1; pad 1e-9; change = replay_v3/replay_v2 - 1 (replay values as stored, 16 digits)')
for k in v3:
    a, b = v3[k], v2[k]
    if a['margin'] is None: print('%-24s replay %s (lit %s) ok=%s' % (k, a['replay'], a['lit'], a['ok'])); continue
    r3, r2 = Fr(a['margin']) - 1, Fr(b['margin']) - 1; ch = Fr(a['replay']) / Fr(b['replay']) - 1
    print('%-24s %-3s room v3 %.4e  room v2 %.4e  change %+.3e  room/pad %.4f ok=%s' % (k, a['rel'], r3, r2, ch, r3 * 10**9, a['ok']))
