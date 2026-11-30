#!/usr/bin/env python3
"""Check that Hairclip/SAD1/LevelAtT.lean contains the mechanical transformation of LevelAt.lean (read-only) and of
SA_level_statement (SA/Statement.lean): SAHyp -> SAHypT, names -> ...T, jets lemmas `X hH` -> `XR hH.toReg`."""
import re, hashlib
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
src = open(f'{H}/SAD1/LevelAt.lean').read()
a = src.index('/-- **(D1) at one level `j`**'); b = src.index('theorem SAlit_F2_nonneg'); body = src[a:b]
i = body.index('\ntheorem outerL2_nonneg'); j = body.index('/-- `N̄² ≥ 0` from H-O2′'); body = body[:i] + '\n' + body[j:]
i = body.index('theorem ellCore_pos'); j = body.index('/-- **Theorem A:thm:A (c), core-sup part**'); body = body[:i] + body[j:]
body = body.replace("SAHyp S D B τ' N2", "SAHypT S D B τ' N2")
ren = {'SA_level_at': 'SA_level_atT', 'SA_level_statement_iff': 'SA_level_statementT_iff', 'SA_level_statement': 'SA_level_statementT',
       'SA_level_at_of_D1': 'SA_level_atT_of_D1', 'N2_nonneg': 'N2_nonnegT', 'EA_datum': 'EA_datumT', 'level_bound_at': 'level_bound_atT',
       'SA_theorem_ab_upto': 'SA_theorem_ab_uptoT', 'SA_theorem_core': 'SA_theorem_coreT'}
for k, v in sorted(ren.items(), key=lambda t: -len(t[0])):
    body = re.sub(r'(?<![\w.])' + re.escape(k) + r"(?![\w'])", v, body)
for n in ['EA_hasDerivAt', 'EAd_intervalIntegrable', 'XA_intervalIntegrable', 'EA_continuousOn', 'EA_datum_split', 'core_contDiffOn', 'core_energy_le']:
    body = re.sub(r'(?<![\w.])' + n + r' hH\b', n + 'R hH.toReg', body)
body = body.replace("/-- **(D1) at one level `j`** (the body of `SA_level_statementT`, `SA/Statement.lean`, with `j` fixed). -/",
                    "/-- **(D1) at one level `j`, true reading**: `SA_level_at K j` (`LevelAt.lean`) verbatim with `SAHyp` replaced by\n`SAHypT`. -/")
body = body.replace("/-- `N̄² ≥ 0` from H-O2′ (`SAHyp.outer`). -/", "/-- `N̄² ≥ 0` from H-O2′ (`SAHypT.outer`). -/")
st = open(f'{H}/SA/Statement.lean').read()
stmt = st[st.index('def SA_level_statement (K : SAConsts) : Prop :='):st.index('/-! ### Lemma A:lem:int')].rstrip()
stmt = stmt.replace("SAHyp S D B τ' N2", "SAHypT S D B τ' N2").replace('def SA_level_statement ', 'def SA_level_statementT ')
cur = open(f'{H}/SAD1/LevelAtT.lean').read()
assert stmt in cur and body.rstrip() in cur, 'LevelAtT.lean differs from the transformation'
# the statement: only SAHyp -> SAHypT differs from the original
orig = st[st.index('def SA_level_statement (K : SAConsts) : Prop :='):st.index('/-! ### Lemma A:lem:int')].rstrip()
assert stmt.replace('SAHypT', 'SAHyp').replace('SA_level_statementT', 'SA_level_statement') == orig
print('LevelAtT matches; LevelAt sha', hashlib.sha256(src.encode()).hexdigest()[:16], 'Statement sha', hashlib.sha256(st.encode()).hexdigest()[:16])
