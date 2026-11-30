#!/usr/bin/env python3
"""R_L2S F-1: certified arithmetic (python-flint arb, prec 200, outward) for the c_ss cross term at level 2.
Inputs = Lean literals (SA/Consts.lean: abar, G21, gp2; Asm2Stmt.lean: Gh22).  Writes out/f1_cross.json."""
import json, sys, hashlib, os
from flint import arb, ctx
ctx.prec = 200
A = lambda s: arb(s)
abar = A('2.140390000000001e-7'); G21 = A('118.552128707'); Gh22 = A('8.0183760873046e4'); gp2 = A('0.119546641549'); e28 = 1/arb(28)**4
ln2 = arb(2).log()
out = {}
def up(x): return float(x.upper())
def lo(x): return float(x.lower())
# (b) the naive charge
half = abar/14; out['abar_over_14'] = (lo(half), up(half))
dG = half/e28; out['G21_rise_needed_if_charged_to_coup'] = up(dG); out['rel_to_G21'] = up(dG/G21)
out['gp2_room_abs'] = lo((arb(1)/4 - abar - abar/14) - 4*abar/14 - e28*Gh22 - gp2)
# (a) Hardy route constants
KX2 = 4*abar/19; KX1 = abar*(arb(1)/14 + 15/(19*ln2))
assert (arb(14)*arb(2).sqrt()).lower() >= 19
slack2 = e28*Gh22; slack1 = G21*e28
assert KX2.upper() < slack2.lower() and KX1.upper() < slack1.lower()
out['KX2'] = up(KX2); out['KX1'] = up(KX1); out['e28_Gh22'] = lo(slack2); out['G21_e28'] = lo(slack1)
out['margin_KX2'] = lo(slack2/KX2); out['margin_KX1'] = lo(slack1/KX1)
# core: 2 abar e^{-s} <= abar/14 for s >= ln 28 (equality at 28): exact, 2/28 = 1/14
from fractions import Fraction as Fr
assert Fr(2, 28) == Fr(1, 14)
# zeta' bound: sstep1 <= 15/8, d/ds(2 tin - 1) = 2/ln2
out['zeta_prime_sup'] = up(arb(15)/8*2/ln2)
out['sstep_half'] = '10/8 - 15/16 + 6/32 = 1/2 (exact)'
assert Fr(10, 8) - Fr(15, 16) + Fr(6, 32) == Fr(1, 2)
out['args'] = dict(argv=sys.argv, inputs={__file__: hashlib.sha256(open(__file__, 'rb').read()).hexdigest()})
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/R_L2S/out/f1_cross.json', 'w'), indent=1, sort_keys=True)
for k, v in out.items():
    if k != 'args': print(k, v)
