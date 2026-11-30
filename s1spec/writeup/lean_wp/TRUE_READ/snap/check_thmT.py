#!/usr/bin/env python3
"""TRUE_READ: check that the true-reading statements of SAD1/TheoremT.lean are the listed textual transformations
of the (read-only) originals in SA/Hyp.lean and SA/Statement.lean, and nothing else."""
import hashlib
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
st = open(f'{H}/SA/Statement.lean').read()
hy = open(f'{H}/SA/Hyp.lean').read()
new = open(f'{H}/SAD1/TheoremT.lean').read()


def grab(txt, start, stop):
    a = txt.index(start)
    return txt[a:txt.index(stop, a)].rstrip()


def check(orig, reps, name):
    t = orig
    for a, b in reps:
        assert t.count(a) == 1, (name, a, t.count(a))
        t = t.replace(a, b)
    assert t in new, f'{name}: TheoremT text differs from the transformation'
    print(name, 'OK', len(reps), 'replacements')


check(grab(st, 'def SA_theorem_statement (K', '\n\n'), [
    ('def SA_theorem_statement ', 'def SA_theorem_statementT '),
    ("SAHyp S D B τ' N2", "SAHypT S D B τ' N2"),
    ('CoreChart D B τ', 'CoreChartT S D B τ'),
    ('yOf x * |wD2', '(x + S.sigmaTip) * |wD2')], 'SA_theorem_statementT')
check(grab(st, 'def SA_rampBox_statement', '\n\n'), [
    ('def SA_rampBox_statement ', 'def SA_rampBoxT_statement '),
    ('∀ (D : SlowData)', '∀ (S : Shrinker) (D : SlowData)'),
    ('DProfFacts D', 'DProfFactsC (-S.sigmaTip) D'),
    ('RampChart D B τ', 'RampChartC (-S.sigmaTip) D B τ'),
    ('(14 - ws19 + yShift) (28 + ws19 + yShift)', '(14 - ws19 + -S.sigmaTip) (28 + ws19 + -S.sigmaTip)')],
    'SA_rampBoxT_statement')
check(grab(hy, 'def CoreChart (D', '\n\n'), [
    ('def CoreChart (D : SlowData)', 'def CoreChartC (c : ℝ) (D : SlowData)'),
    ('(σ + yShift < XS → ChartIdAt D B τ W σ)',
     '(σ + c < XS → ChartIdC c (B.vA τ) (B.w D τ) (dProfC D (B.alpha τ) c) W σ)'),
    ('    |W.Y σ - σ| ≤ eC ∧', '    |W.Y σ - σ| ≤ eC ∧'),
    (' ∧ |W.χ 0 σ| ≤ chiC0', ' ∧\n      |W.χ 0 σ| ≤ chiC0')], 'CoreChartC')
# the (a), (b), (c)-core conjuncts of SA_theorem_abcT are those of SA_theorem_statement
s = grab(st, 'def SA_theorem_statement (K', '\n\n')
body = s[s.index('    (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ\', EA'):s.index('    (∀ τ ∈ Icc B.τ₁ τ\', CoreChart')].rstrip().rstrip('∧').rstrip()
body2 = '\n'.join('  ' + l for l in body.split('\n'))
assert body2 in new, 'SA_theorem_abcT conclusions differ'
print('SA_theorem_abcT conclusions = (a), (b), (c)-core of SA_theorem_statement')
for p, t in (('SA/Statement.lean', st), ('SA/Hyp.lean', hy), ('SAD1/TheoremT.lean', new)):
    print(p, hashlib.sha256(t.encode()).hexdigest())
