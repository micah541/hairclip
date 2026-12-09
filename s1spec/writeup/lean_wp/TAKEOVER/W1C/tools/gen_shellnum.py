#!/usr/bin/env python3
"""W1C: generate lean/CWFlow/Hairclip/Flux3/ShellNum.lean (FluxShellNum literals + structure) from flux2_coef.json,
and check K0Arith / K2Arith at the ConstsR literals in exact rational arithmetic (non-vacuity of the statements).
Literals = the certificate's outward 'up' doubles, printed with repr (exact decimal of a double is not needed: the
printed shortest repr is >= the arb upper bound because 'up' is the double above hi; numerics_table checks lit >= hi)."""
import json, sys, hashlib, os
from fractions import Fraction as F
REPO = '/mnt/c/Users/micahw/hairclip'
CJ = 's1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json'
d = json.load(open(os.path.join(REPO, CJ)))
r = d['res']
OUT = os.path.join(REPO, 'lean/CWFlow/Hairclip/Flux3/ShellNum.lean')

lits = []  # (name, value(float), key, doc)
def add(name, key, doc):
    v = r
    for k in key.split('.')[1:] if key.startswith('res.') else key.split('.'):
        v = v[k] if isinstance(v, dict) else v[int(k)]
    up = v['up']
    # the checker reads the printed arb string; if its printed endpoint m + r exceeds the double 'up'
    # (arb prints the radius rounded up), take the next double above the printed endpoint (safe side).
    import re, math
    m = re.match(r'^\[(?:(\S+) )?\+/- (\S+)\]$', v['arb'])
    if m:
        hi = (F(m.group(1)) if m.group(1) else F(0)) + F(m.group(2))
        if hi > F(repr(up)):
            up = float(hi)
            while F(repr(up)) < hi: up = math.nextafter(up, math.inf)
    from decimal import Decimal, Context, ROUND_CEILING
    ctxc = Context(prec=17, rounding=ROUND_CEILING)
    dec = ctxc.plus(Decimal(up))                     # >= exact binary value of the double
    if m:
        dhi = ctxc.divide(Decimal(hi.numerator), Decimal(hi.denominator))
        if dhi > dec: dec = dhi
    txt = format(dec, 'e').replace('e+0', '').replace('e+', 'e').replace('E', 'e')
    if txt.endswith('e0'): txt = txt[:-2]
    assert F(txt) >= F(up) and (not m or F(txt) >= hi)
    lits.append((name, txt, key, doc))
for nm in ['c', 'c_a', 'c_b', 'd010', 'd010_a', 'd010_b', 'd100', 'd100_a', 'd100_b', 'd200', 'd200_a', 'd200_b',
           'd110', 'd110_a', 'd110_b', 'd300', 'd300_a', 'd300_b', 'A0', 'A1', 'B0', 'B1', 'EA1', 'kU']:
    add('t_' + nm, 'res.coef_OR.' + nm, 'stage C2 table `%s`, sub-zone [57,60] of ZB (`c2_t3d.json tables/0.00025/ZB/sub/[57,60]`, +1 ulp)' % nm)
for i in range(1, 5):
    add('z%d' % i, 'res.z.%d' % i, '`z_%d = sup_OR |ζ^(%d)|`' % (i, i))
for i in range(4):
    add('fa%d' % i, 'res.frak_a.%d' % i, '`𝔞_%d = sup_OR |coefficient of g^(%d) in D₂v|`' % (i, i))
add('kap2', 'res.KAP2', '`ϰ₂ = sup_OR |2ζζ′ − ψ′ζ²|`')
for k in ['0,0', '1,0', '2,0', '2,1']:
    a, b = k.split(',')
    add('G%s%s' % (a, b), 'res.Gamma0.' + k, '`Γ⁽⁰⁾_%s%s` (%s)' % (a, b, 'one-sided sup of c_aa/W' if a == b else 'sup |c_ab|/W'))
add('X0lin', 'res.X0lin', '`sup_OR (j̄|ζ⁗| + |C_eff ζ′|)`')
add('k2', 'res.sup_k2', '`sup_OR k²`')
add('c0p', 'res.sup_c0p', '`sup_OR |c₀′|`, `c₀′ = −(5/2)mp + k²q`')
add('omW2', 'res.omega_W2', '`ω_W² ≥ ∫_OR W`')
add('omW', 'res.omega_W', '`ω_W` (with `ω_W2 ≤ ω_W²`, checked in `K0Arith`)')
L = {n: F(v) for n, v, _, _ in lits}

# ---------------- exact-rational K0Arith / K2Arith at ConstsR
FCR = dict(N0bar=F('1.9925e-11'), N1bar=F('3.25747e-12'), N2bar=F('1.46185e-12'), K0bar=F('3.40982e-21'),
           Dpt=F('2.54225e-10'), Xpt=F('2.73029e-10'), x3=F('2.93117'), d110=F('0.411424'), a3=F('4.43318'))
s1 = F('0.6') / F('54.75'); wbar = F(1, 2); abar = F('1e-6')
kap = [L['G00'] + L['G10'] / (2 * F(3, 4)) + L['G20'] / (2 * F(3, 4)),
       L['G10'] * F(3, 4) / 2 + L['G21'] / (2 * F(1, 2)),
       L['G20'] * F(3, 4) / 2 + L['G21'] * F(1, 2) / 2]
N = [FCR['N0bar'], FCR['N1bar'], FCR['N2bar']]
K0lin = sum(kap[l] * N[l] ** 2 for l in range(3))
K0nl = (N[1] + L['kap2'] * N[0]) * ((L['t_d010'] + L['t_d110'] * s1) * N[2] + (L['t_d100'] + L['t_d200'] * s1 + L['t_d300'] * s1 ** 2) * N[1]
                                     + L['t_A1'] * N[0] + L['t_A0'] * wbar * L['omW'])
K0w = N[0] * wbar * L['omW'] * (L['c0p'] + 2 * abar * L['t_EA1'])
K0 = K0lin + K0nl + K0w
jb = 1 + L['t_c']
c1 = L['t_c_a'] + L['t_c_b'] * s1
XN2 = jb * 6 * L['z2'] + c1 * 3 * L['z1'] + (L['t_d010_a'] + L['t_d010_b'] * s1 + L['t_d100']) + 2 * L['t_d200'] * s1 \
    + (L['t_d110_a'] + L['t_d110_b'] * s1) * s1 + 3 * L['t_d300'] * s1 ** 2
XN1 = jb * 4 * L['z3'] + c1 * 3 * L['z2'] + L['k2'] * 2 * L['z1'] + (L['t_d100_a'] + L['t_d100_b'] * s1) \
    + (L['t_d200_a'] + L['t_d200_b'] * s1) * s1 + (L['t_d300_a'] + L['t_d300_b'] * s1) * s1 ** 2 + L['t_A1']
XN0 = L['X0lin'] + c1 * L['z3'] + L['k2'] * L['z2'] + L['t_B1']
Xw = L['t_B0'] + L['c0p'] + 2 * abar * L['t_EA1']
Xpt = XN2 * N[2] + XN1 * N[1] + XN0 * N[0] + Xw * wbar * L['omW']
Dpt = L['fa2'] * N[2] + L['fa1'] * N[1] + L['fa0'] * N[0]
x3 = 4 * L['z1'] * jb + L['t_d010'] + L['t_d110'] * s1
chk = {
  'omW2 <= omW^2': L['omW2'] <= L['omW'] ** 2,
  'K0form <= K0bar(R)': K0 <= FCR['K0bar'],
  'Dpt_form <= Dpt(R)': Dpt <= FCR['Dpt'],
  'Xpt_form <= Xpt(R)': Xpt <= FCR['Xpt'],
  'x3_form <= x3': x3 <= FCR['x3'],
  'fa3 <= a3': L['fa3'] <= FCR['a3'],
  't_d110 <= d110': L['t_d110'] <= FCR['d110'],
}
rooms = {'K0': float(1 - K0 / FCR['K0bar']), 'Dpt': float(1 - Dpt / FCR['Dpt']), 'Xpt': float(1 - Xpt / FCR['Xpt']),
         'x3': float(1 - x3 / FCR['x3']), 'a3': float(1 - L['fa3'] / FCR['a3']), 'd110': float(1 - L['t_d110'] / FCR['d110']),
         'K0_parts': [float(K0lin), float(K0nl), float(K0w)]}
for k, v in chk.items(): print('%-28s %s' % (k, v))
print('rooms', rooms)
assert all(chk.values())

# ---------------- Lean
sha = hashlib.sha256(open(os.path.join(REPO, CJ), 'rb').read()).hexdigest()
o = []
o.append('''import CWFlow.Hairclip.Flux3.Defs

/-!
# W1C (TAKEOVER wave 1): `FluxShellNum`, the certified coefficient sups of flux lemma v2 on `OR = [57, 60]`

GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/W1C/tools/gen_shellnum.py` from
`%s` (sha256 `%s…`, stage X2 `flux2_coef.py`, pinned in `FINAL_manifest_v39.json`). Do not edit by hand.

Every literal is a 17-digit decimal rounded UP from the certificate's outward double `up` (so literal ≥ exact `up`\ndouble ≥ the arb enclosure; review R_W1BC S-1). The fields are the facts the certificate encloses
(`flux2_coef.py` #1, #2, #4, #5, #6; DESIGN1 §4.3 unit F2), stated for the Lean objects:
* `t_*`: the C2 table on the sub-zone `[57, 60]` of ZB, boxes `BoxF` (`|α| ≤ 2.5·10⁻⁴`, `|ω₀| ≤ ½`, `|ω₁| ≤ 0.02`);
  same shapes as `EIS.NumEIT.ZB_*` (`B₀`, `B₁` off the breakpoint set `B`);
* cutoff and weight sups: `zj i`, `coefD2 i`, `kap2` (`ψ′ = dpsi`, `W″/W = psi2W`; on `x ≥ 38.25`, `blendW = 1`);
* the four reduced level-0 pair coefficients `pc_ab = c_ab/W` (sympy-identical to `flux2_forms.pkl`, `W1C/tools/check_pairs.py`)
  over `J ∈ [1 − c, 1 + c]` (`c = t_c`), `J′ ∈ [−c₁, c₁]` with `c₁ := t_c_a + t_c_b s₁` (inside the certificate's\n  ball `C1_OR`; review S-2), `C_eff ∈ C ± ā(|q| + 1)/(1 − kU)` (`ā = 10⁻⁶`); `(0,0)` one-sided;
* `∫_OR W ≤ ω_W²`.
At the cutoff's `C³` points `57`, `60` the value `iteratedDeriv 4 zeta` is junk (`0`); every field is true there too.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

namespace FSL
''' % (CJ, sha[:16]))
for n, v, key, doc in lits:
    o.append('/-- %s.\n  @cert file=%s key=%s raw=%s lit=%s dir=up kind=c -/\ndef %s : ℝ := %s\n' % (doc, CJ, key, v, v, n, v))
o.append('''end FSL

/-- `c₁ = c_a + c_b s₁`, the range of `J′ = −c′` (`|c′| ≤ c_a + c_b|w″|`, `|w″| ≤ s₁`). -/
def c1F : ℝ := FSL.t_c_a + FSL.t_c_b * s1F

/-- The modulation part of `C_eff`: `|aQ_u + bC_u| ≤ ā(|q| + 1)/(1 − kU)` (`flux2_coef.py` #6, `mT`). -/
def mTb (S : Shrinker) (x : ℝ) : ℝ := 1e-6 * (|S.q x| + 1) / (1 - FSL.t_kU)

/-- **Certified coefficient sups of flux lemma v2 on `OR`** (`flux2_coef.json`). -/
structure FluxShellNum (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
''')
tab = {'c': 'atB S D cC', 'c_a': 'atBa S D cC', 'c_b': 'atBb S D cC'}
for base in ['d010', 'd100', 'd200', 'd110', 'd300']:
    tab[base] = 'atB S D %sC' % base; tab[base + '_a'] = 'atBa S D %sC' % base; tab[base + '_b'] = 'atBb S D %sC' % base
tab['A0'] = 'atB S D A0C'; tab['A1'] = 'atB S D A1C'
def fld(name, doc, body):
    o.append('  /-- %s -/\n  %s : %s\n' % (doc, name, body))
for nm in ['c', 'c_a', 'c_b', 'd010', 'd010_a', 'd010_b', 'd100', 'd100_a', 'd100_b', 'd200', 'd200_a', 'd200_b',
           'd110', 'd110_a', 'd110_b', 'd300', 'd300_a', 'd300_b', 'A0', 'A1']:
    fld('t_' + nm, 'table `%s`' % nm, '∀ x ∈ Icc xOR0 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |%s α x ω0 ω1| ≤ FSL.t_%s' % (tab[nm], nm))
fld('t_B0', 'table `B0`', '∀ x ∈ Icc xOR0 xOR1, x ∉ B → ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atB0 S D α x ω0 ω1| ≤ FSL.t_B0')
fld('t_B1', 'table `B1`', '∀ x ∈ Icc xOR0 xOR1, x ∉ B → ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atB1 S D α x ω0 ω1| ≤ FSL.t_B1')
fld('t_EA1', 'table `EA1 = sup |(E_A′, E_B′)|₂`', '∀ x ∈ Icc xOR0 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → atEA1 S D α x ω0 ω1 ≤ FSL.t_EA1')
fld('t_kU', 'table `kU`', '∀ x ∈ Icc xOR0 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → atKU S D α x ω0 ≤ FSL.t_kU')
for i in range(1, 5):
    fld('z%d' % i, '`|ζ^(%d)| ≤ z_%d`' % (i, i), '∀ x ∈ Icc xOR0 xOR1, |zj %d x| ≤ FSL.z%d' % (i, i))
for i in range(4):
    fld('fa%d' % i, '`|coefficient of g^(%d) in D₂v| ≤ 𝔞_%d`' % (i, i), '∀ x ∈ Icc xOR0 xOR1, |coefD2 %d x| ≤ FSL.fa%d' % (i, i))
fld('kap2', '`|2ζζ′ − ψ′ζ²| ≤ ϰ₂`', '∀ x ∈ Icc xOR0 xOR1, |kap2 x| ≤ FSL.kap2')
JJ = '∀ J J\' : ℝ, |J - 1| ≤ FSL.t_c → |J\'| ≤ c1F → '
fld('G20', 'pair `(2,0)`', '∀ x ∈ Icc xOR0 xOR1, ' + JJ + '|pc20 x J J\'| ≤ FSL.G20')
fld('G21', 'pair `(2,1)`', '∀ x ∈ Icc xOR0 xOR1, ∀ J : ℝ, |J - 1| ≤ FSL.t_c → |pc21 x J| ≤ FSL.G21')
fld('G10', 'pair `(1,0)`', '∀ x ∈ Icc xOR0 xOR1, ' + JJ + '|pc10 S x J J\'| ≤ FSL.G10')
fld('G00', 'pair `(0,0)`, one-sided', '∀ x ∈ Icc xOR0 xOR1, ' + JJ + '∀ mt : ℝ, |mt| ≤ mTb S x →\n      pc00 S x J J\' (ccH S x - mt) ≤ FSL.G00')
fld('X0lin', '`j̄|ζ⁗| + |C_eff ζ′| ≤ X0lin`', '∀ x ∈ Icc xOR0 xOR1, ∀ mt : ℝ, |mt| ≤ mTb S x →\n      (1 + FSL.t_c) * |zj 4 x| + |(ccH S x - mt) * zj 1 x| ≤ FSL.X0lin')
fld('k2', '`k² ≤ sup k²`', '∀ x ∈ Icc xOR0 xOR1, S.k x ^ 2 ≤ FSL.k2')
fld('c0p', '`|c₀′| ≤ sup |c₀′|`', '∀ x ∈ Icc xOR0 xOR1, |c0p (S.k x) (S.m x) (S.p x) (S.q x)| ≤ FSL.c0p')
fld('omW2', '`∫_OR W ≤ ω_W²`', '∫ x in xOR0..xOR1, wW x ≤ FSL.omW2')
o.append('\nend CWFlow.Hairclip.Flux3\n')
open(OUT, 'w', newline='\n').write(''.join(o))
json.dump(dict(rooms=rooms, checks={k: bool(v) for k, v in chk.items()}, src=CJ, src_sha256=sha,
               lits={n: repr(v) for n, v, _, _ in lits}), open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/W1C/tools/gen_shellnum.json', 'w'), indent=1)
print('wrote', OUT, len(lits), 'literals')
