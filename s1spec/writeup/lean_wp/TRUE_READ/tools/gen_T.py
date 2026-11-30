#!/usr/bin/env python3
"""TRUE_READ (REVIEW_CONV2 F-2): generate Hairclip/SAD1/{UEqT,EnergyIdT,LevelBoundT}.lean from the (read-only)
UEq.lean, EnergyId.lean, LevelBound.lean.

Every lemma of the source file whose hypothesis is `h : SAHyp S D B τ' N2` is restated, with the SAME proof text,
for a structure holding only the fields the proofs use:
  UEq, EnergyId : `SAReg B τ'`   (le, smooth, alpha_smooth;  JetsR.lean)
  LevelBound    : `SARegAB B τ'` (SAReg + ab;                 LevelBoundT.lean)
and renamed X -> XR.  Calls of restated lemmas are renamed (calls of lemmas of an earlier file inside LevelBound go
through `h.toSAReg`).  Then for each restated lemma a wrapper `XT (h : SAHypT S D B τ' N2) ... := XR h.<proj> args`
is generated (same binders after `h`, same conclusion), and a `#guard_msgs` axiom guard for every new theorem.

usage: gen_T.py write   -- write the three files
       gen_T.py check   -- check that the files on disk equal the generator output (prints sha256 of the sources)
"""
import re, sys, hashlib
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1'
NS = 'CWFlow.Hairclip.Step3.SA.D1'
HYP = "(h : SAHyp S D B τ' N2)"

JETS = ['Fv_smooth', 'Gs_smooth', 'zeta_continuousOn', 'zetaT_continuousOn', 'slice_smooth', 'sDer_eq_within', 'zeta_eq',
        'within_continuousOn', 'zeta_hasDerivAt_s', 'zeta_hasDerivAt_t', 'zetaT_eq_pdx_pdt', 'zetaT_hasDerivAt_s',
        'vA_hasDerivAt_t', 'EA_eq_zeta', 'EA_continuousOn', 'EA_hasDerivAt', 'EAd_continuousOn', 'EAd_intervalIntegrable',
        'XA_continuousOn', 'XA_intervalIntegrable', 'weighted_intervalIntegrable', 'EA_datum_split', 'core_contDiffOn',
        'core_energy_le']


def chunks(body):
    """Split into declaration chunks; a docstring chunk is merged with the declaration that follows it."""
    parts = re.split(r'\n(?=(?:/--|/-!|theorem |def |variable |set_option |#guard_msgs|local notation ))', body)
    out, doc = [], ''
    for p in parts:
        if p.startswith('/--') and not re.search(r'^(theorem|def) ', p, re.M):
            doc = p + '\n'
            continue
        out.append(doc + p)
        doc = ''
    return out


def name_of(ch):
    m = re.search(r'^(?:theorem|def) (\S+)', ch, re.M)
    return m.group(1) if m else None


def split_sig(ch, hyp):
    """-> (doc, name, binders text after h, type text) of a theorem chunk with the SAHyp binder."""
    i = ch.index('theorem ')
    doc = ch[:i]
    rest = ch[i:]
    name = name_of(rest)
    j = rest.index(hyp) + len(hyp)
    k, depth = j, 0
    while True:                          # walk the binder groups
        c = rest[k]
        if c in '({[⦃':
            depth += 1
        elif c in ')}]⦄':
            depth -= 1
        elif c == ':' and depth == 0:
            break
        k += 1
    binders = rest[j:k].rstrip()
    t0 = k + 1
    m_end = [x for x in (rest.find(' :=', t0), rest.find('\n  |', t0)) if x != -1]
    ty = rest[t0:min(m_end)].strip()
    return doc, name, binders, ty


def explicit_names(binders):
    names, depth, cur = [], 0, ''
    for c in binders:
        if c in '({[⦃':
            if depth == 0:
                cur = ''
                opener = c
            depth += 1
            if depth == 1:
                continue
        if c in ')}]⦄':
            depth -= 1
            if depth == 0:
                if opener == '(':
                    names += cur.split(':', 1)[0].split()
                continue
        if depth >= 1:
            cur += c
    return names


def sub_names(text, ren):
    for k in sorted(ren, key=len, reverse=True):
        text = re.sub(r'(?<![\w.])' + re.escape(k) + r"(?![\w'])", ren[k], text)
    return text


def restate(src_file, local, ext_direct, ext_proj, struct):
    """local: restated here (h : struct); ext_direct: earlier R lemmas taking the same struct (plain rename);
    ext_proj: earlier R lemmas taking SAReg while here h : SARegAB (call `XR h.toSAReg`)."""
    src = open(f'{H}/{src_file}').read()
    a = src.index('\nvariable {S : Shrinker}')
    b = src.index('/-- info:')
    body = src[a:b]
    keep = [c for c in chunks(body) if name_of(c) in local]
    assert sorted(name_of(c) for c in keep) == sorted(local), (src_file, [name_of(c) for c in keep])
    out = []
    for c in keep:
        assert c.count(HYP) == 1, name_of(c)
        c = c.replace(HYP, f"(h : {struct} B τ')")
        for n in ext_proj:
            c = re.sub(r'(?<![\w.])' + re.escape(n) + r" h\b", n + 'R h.toSAReg', c)
        c = sub_names(c, {n: n + 'R' for n in local + ext_direct})
        out.append(c.rstrip())
    return src, out


def wrapper(ch, proj, struct):
    doc, name, binders, ty = split_sig(ch, f"(h : {struct} B τ')")
    assert name.endswith('R'); name = name[:-1]
    args = ' '.join(explicit_names(binders))
    d = f"/-- `{name}` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `{name}R`). -/\n"
    return (d + f"theorem {name}T (h : SAHypT S D B τ' N2){binders} :\n    {ty} :=\n  {name}R h.{proj}"
            + (f" {args}" if args else '')), name + 'T'


def guards(names):
    return '\n'.join(f"/-- info: '{NS}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
                     f"#guard_msgs in #print axioms {n}" for n in names)


HEAD = {
 'UEqT': ('import CWFlow.Hairclip.SAD1.UEq\nimport CWFlow.Hairclip.SAD1.HypT', 'UEq.lean',
          '`Vsl_smooth`, `u_equation`, `calG_decomp`', 'SAReg', 'toReg'),
 'EnergyIdT': ('import CWFlow.Hairclip.SAD1.EnergyId\nimport CWFlow.Hairclip.SAD1.UEqT', 'EnergyId.lean',
               'the 14 lemmas of `EnergyId.lean` with an `SAHyp` hypothesis (up to `energy_id_0`, `energy_id_1`)',
               'SAReg', 'toReg'),
 'LevelBoundT': ('import CWFlow.Hairclip.SAD1.LevelBound\nimport CWFlow.Hairclip.SAD1.EnergyIdT', 'LevelBound.lean',
                 '`EA_eq_zJ`, `level_bound_0`, `level_bound_1`', 'SARegAB', 'toRegAB'),
}
UEQ = ['Vsl_smooth', 'u_equation', 'calG_decomp']
EID = ['Vsl_smooth_Icc', 'dq_smooth', 'A0W_smooth', 'A1W_smooth', 'A2W_smooth', 'AW_smooth', 'jetOn_aJ', 'jetOn_zJ',
       'hasDerivAt_Gj', 'calG_jets', 'zetaT0_eq', 'zetaT1_eq', 'energy_id_0', 'energy_id_1']
LB = ['EA_eq_zJ', 'level_bound_0', 'level_bound_1']

SAREGAB = '''/-- **`SAReg` plus the `(a, b)` bound** (`SAHyp.ab` = `SAHypT.ab`, verbatim): the fields used by
`LevelBound.lean` (`le`, `smooth`, `alpha_smooth`, `ab`; checked: `grep 'h\\.' LevelBound.lean` gives `h.ab` only, the
other uses go through the jets/energy lemmas). REVIEW_CONV2 F-2: `SAReg` lacked `ab`. -/
structure SARegAB (B : BSData) (τ' : ℝ) : Prop extends SAReg B τ' where
  ab : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar ∧ |B.b τ| ≤ abar

set_option pp.parens true in
#print SARegAB

/-- `SAHypT → SARegAB` (true reading). -/
theorem SAHypT.toRegAB {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHypT S D B τ' N2) : SARegAB B τ' := ⟨h.toReg, h.ab⟩

/-- `SAHyp → SARegAB` (Lean reading): the generic lemmas below serve both hypothesis sets. -/
theorem SAHyp.toRegAB {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHyp S D B τ' N2) : SARegAB B τ' := ⟨SAHyp.toReg h, h.ab⟩
'''


def build(tag):
    imp, src_file, what, struct, proj = HEAD[tag]
    if tag == 'UEqT':
        src, out = restate(src_file, UEQ, [], [], 'SAReg')
        opens = 'open LemmaO (coefA coefB coefA1 coefB1)\n'
        nots = ''
        extra = ''
    elif tag == 'EnergyIdT':
        src, out = restate(src_file, EID, JETS + UEQ, [], 'SAReg')
        opens = 'open LemmaO (coefA coefB)\nopen Cut (JetOn XiJ epsF)\n'
        nots = 'local notation "lo" => Real.log 14\nlocal notation "hi" => Real.log 700\n'
        extra = ''
    else:
        src, out = restate(src_file, LB, [], JETS + UEQ + EID, 'SARegAB')
        opens = 'open Cut (JetOn XiJ epsF)\n'
        nots = 'local notation "lo" => Real.log 14\nlocal notation "hi" => Real.log 700\n'
        extra = SAREGAB
    wr = [wrapper(c, proj, struct) for c in out]
    newR = [name_of(c) for c in out]
    newT = [n for _, n in wr]
    sha = hashlib.sha256(src.encode()).hexdigest()
    doc = f'''/-!
# `{src_file}` for the true-reading hypotheses `SAHypT` (REVIEW_CONV2 F-2)

Records `writeup/lean_wp/TRUE_READ/`. `{src_file}` (sha256 `{sha[:16]}…`) is **unchanged**. Its lemmas take
`h : SAHyp S D B τ' N2` (Lean-reading chart) but use only the fields `le`, `smooth`, `alpha_smooth`{', `ab`' if struct == 'SARegAB' else ''}
(`grep 'h\\.'`). Here {what} are restated for `h : {struct} B τ'` with the **same proof text** and renamed `X ↦ XR`
(generated mechanically by `TRUE_READ/tools/gen_T.py`, which also checks the file); then `XT` states each for
`h : SAHypT S D B τ' N2` (`HypT.lean`) with the same binders after `h` and the same conclusion, proved by
`XR h.{proj}`. Definitions and hypothesis-free lemmas are reused from `{src_file}`.
-/'''
    body = [imp, '', doc, '', 'open Set Real MeasureTheory intervalIntegral Filter Topology', 'open scoped ContDiff', '',
            'noncomputable section', '', f'namespace {NS}', '', opens.rstrip(), '']
    if nots:
        body += [nots.rstrip(), '']
    if extra:
        body += [extra.rstrip(), '']
    body += ["variable {B : BSData} {τ' : ℝ}", '']
    body += ['\n\n'.join(out), '', '/-! ### The true-reading forms (`SAHypT`) -/', '',
             'variable {S : Shrinker} {D : SlowData} {N2 : Fin 3 → ℝ}', '', '\n\n'.join(w for w, _ in wr), '']
    body += [f'set_option pp.parens true in\n#check @{n}' for n in newT if n.startswith(('energy_id', 'level_bound', 'u_equation', 'calG_decomp'))]
    body += ['', guards(newR + newT + (['SAHypT.toRegAB', 'SAHyp.toRegAB'] if extra else [])), '', f'end {NS}', '']
    return '\n'.join(body), sha


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'check'
    for tag in ('UEqT', 'EnergyIdT', 'LevelBoundT'):
        txt, sha = build(tag)
        p = f'{H}/{tag}.lean'
        if mode == 'write':
            open(p, 'w').write(txt)
            print('wrote', p, hashlib.sha256(txt.encode()).hexdigest())
        else:
            cur = open(p).read()
            assert cur == txt, f'{tag}.lean differs from generator output'
            print(tag, 'matches generator; source sha256', sha)
