#!/usr/bin/env python3
"""R_WP22: [est, mpmath non-rigorous] true sup of (A+W1+B)^2/Lyap, A=cos t, B=sin t/sqrt(eps), W1=sqrt(A(B+c1 A)), vs the swept
literal qblSup = 102637.09877316579 (Cells/Table.lean).  Shows how much room a Lean proof of (A+W1+B)^2 <= qblSup*Lyap has."""
import json, mpmath as mp
mp.mp.dps = 40
cj = json.load(open('/home/claude/s1spec/step3nl_v4c/v4cert/out/constants_v4.json'))['constants']
c1 = mp.mpf(repr(cj['c1']['value'])) if 'c1' in cj else mp.mpf('0.5804'); print('c1 =', c1, '(from constants_v4.json)' if 'c1' in cj else '(typed)')
eps = mp.mpf('1e-5')
f = lambda t: (mp.cos(t) + mp.sqrt(mp.cos(t) * (mp.sin(t) / mp.sqrt(eps) + c1 * mp.cos(t))) + mp.sin(t) / mp.sqrt(eps)) ** 2
best = max((f(mp.pi / 2 * k / 20000), k) for k in range(20000))
t0 = mp.pi / 2 * best[1] / 20000
ts = mp.findroot(lambda t: mp.diff(f, t), t0)
lit = mp.mpf('102637.09877316579')
print('argmax t/(pi/2) =', ts / (mp.pi / 2), ' true sup [est] =', mp.nstr(f(ts), 20), ' literal =', lit, ' rel. room literal/sup - 1 =', mp.nstr(lit / f(ts) - 1, 5))
