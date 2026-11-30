#!/usr/bin/env python3
"""Generate Hairclip/SAD1/JetsR.lean from Hairclip/SAD1/Jets.lean (read-only): restate the 24 lemmas with
h : SAHyp S D B tau' N2 for h : SAReg B tau', renamed X -> XR.  usage: gen_jetsR.py OUT  (default: print sha only)"""
import re, sys, hashlib
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1'
src = open(f'{H}/Jets.lean').read()
a = src.index('/-- **(P1) for the variable of (A).** -/'); b = src.index('/-- info:')
body = src[a:b]
names = ['Fv_smooth','Gs_smooth','zeta_continuousOn','zetaT_continuousOn','slice_smooth','sDer_eq_within','zeta_eq',
         'within_continuousOn','zeta_hasDerivAt_s','zeta_hasDerivAt_t','zetaT_eq_pdx_pdt','zetaT_hasDerivAt_s',
         'vA_hasDerivAt_t','EA_eq_zeta','EA_continuousOn','EA_hasDerivAt','EAd_continuousOn','EAd_intervalIntegrable',
         'XA_continuousOn','XA_intervalIntegrable','weighted_intervalIntegrable','EA_datum_split','core_contDiffOn',
         'core_energy_le']
blocks = re.split(r'\n(?=(?:/--|/-!|theorem |def |abbrev ))', body)
keep = []
for bl in blocks:
    m = re.search(r'^(?:theorem|def|abbrev) (\S+)', bl, re.M)
    if bl.startswith('/-!') or m is None: continue
    if m.group(1) in names: keep.append(bl)
out = '\n'.join(keep)
assert out.count("(h : SAHyp S D B τ' N2)") == len(names)
out = out.replace("(h : SAHyp S D B τ' N2)", "(h : SAReg B τ')")
for n in names:
    out = re.sub(r'(?<![\w.])' + re.escape(n) + r"(?![\w'])", n + 'R', out)
cur = open(f'{H}/JetsR.lean').read()
assert out.rstrip() in cur, 'JetsR.lean body differs from generator output'
print('JetsR body matches generator; Jets.lean sha256', hashlib.sha256(src.encode()).hexdigest())
