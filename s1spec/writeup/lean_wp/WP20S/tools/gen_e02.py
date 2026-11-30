#!/usr/bin/env python3
"""gen_e02.py -- WP-20-S: generate CWFlow/Hairclip/E02S/Const.lean (structure E02C with @cert tags, literals e02C)
and records/e02_fields.json (field <-> file/key/raw/lit/dir/kind), with an EXACT-RATIONAL safe-side check of every
literal against the certificate value read from the JSON (the exact binary double, or the exact decimal/rational text
for string entries).  Exit 1 on any failure.
usage: nice -n 19 python3 gen_e02.py OUT.lean OUT_fields.json
"""
import json, sys, hashlib, os
from fractions import Fraction as F

R = '/home/claude/s1spec/'
V4C = R + 'step3nl_v4c/'
FILES = dict(
    c4=V4C + 'v4cert/out/constants_v4.json',
    e0b=V4C + 'v4bcert/out/e0v4b_constants.json',
    e2b=V4C + 'v4bcert/out/e2v4b_constants.json',
    sc=V4C + 'v4bcert/out/strip_cubic_v4c.json',
    lc=V4C + 'v4bcert/out/e0_lemma_consts.json',
    bud=V4C + 'v4bcert/out/e0_A2_budget_v4c.json',
    cf=V4C + 'cubic_E0fine_0.001_0.01_0.01.json',
    th=R + 'step3/certificate_step3_theta_T1.json',
    gc=V4C + 'garding_cert.json',
    mf=V4C + 'agent_mod/mod_forms.json',
    e2c=V4C + 'v4bcert/out/e2_consts.json',
    sd=V4C + 'v4bcert/out/e0_strip_drift.json',
)
RUNF = V4C + 'verifier/run_v4c.sh'
J = {k: json.load(open(v), parse_float=lambda s: s, parse_int=lambda s: s) for k, v in FILES.items()}
FILES['run'] = RUNF


def exact(txt):
    """exact rational of a JSON number text (the double it denotes) or of a rational/decimal string"""
    if isinstance(txt, dict):
        txt = txt['raw']
    if txt.strip().startswith('['):  # arb string: upper endpoint
        mid, rad = txt.strip('[] ').split('+/-')
        return F(mid.strip()) + F(rad.strip())
    if '/' in txt:
        return F(txt)
    return F(float(txt))


def get(fk, key):
    o = J[fk]
    if fk in ('c4', 'e0b', 'e2b', 'sc') and 'constants' in o and key in o['constants']:
        return o['constants'][key], 'constants/' + key
    parts, cur, path = key.split('|'), o, []
    for p in parts:
        cur = cur[p]
    return cur, '/'.join(parts)


FIELDS = []   # (name, fk, key, lit, dir, kind, doc)


def add(name, fk, key, lit, d, kind, doc):
    FIELDS.append((name, fk, key, lit, d, kind, doc))


def val_lit(fk, key):
    """the verifier's outward value (JSON 'value'), shortest repr"""
    o, _ = get(fk, key)
    return repr(float(o['value']))


# --- theta-form coercivity (SP-1)
add('thOmega', 'th', 'omega', '0.03125', 'down', 'c', 'θ-form decay `ω = 1/32` (`Re⟨Lv,v⟩ + θ‖v″‖² ≤ −ω‖v‖²`)')
add('thFM', 'th', 'form_mult', '1.125', 'exact', 'c', 'θ-form multiplier `1/(1 − θ) = 9/8`, i.e. `θ = 1 − 1/thFM = 1/9`')
# --- coded E0 constants (E0 lemma: the coded values cover the certified needs)
add('PI3', 'lc', 'Pi3|treatments|T3_sym_lemmaG33_eps1', '0.01607', 'up', 'lemma',
    'coded `Π₃` (E0 lemma: `Π₃^true + (N(α_E) − M_α)α_E ≤ Π₃`; raw = `Π₃^true`)')
add('MODA', 'run', 're:MODA=(\\d+)', '25', 'exact', 'a',
    'coded `M_α = 25` (`run_v4c.sh` env `MODA`); its validity is `E02Arith` (the excess `(N(α_E) − M_α)α_E` goes into `Π₃`, E0 lemma (iv))')
add('f572', 'lc', 'v4b_forcing_budget|total', '5.72', 'up', 'lemma', 'coded E0 forcing factor `f = 5.72` (raw: certified need 5.343946)')
add('b752', 'lc', 'n3_proj|n3_123_lemmaG33', '7.52', 'up', 'lemma', 'typed `7.52` in `q_β·7.52·Q·A` (valid since `7.52 ≥ n₃,₁₂₃`)')
add('PI3T', 'lc', 'Pi3|treatments|T3_sym_lemmaG33_eps1', None, 'up', 'c', '`Π₃^true` (E0 lemma (ii))')
add('NEEDE', 'bud', 'cases|2.5e-4|need_total', None, 'up', 'c', '`N(α_E)`, the `|α|A²` need at `α_E = 2.5·10⁻⁴` (E0 lemma (iv))')
add('FNEED', 'lc', 'v4b_forcing_budget|total', None, 'up', 'c', 'E0 forcing need `5.34395` (E0 lemma (iii))')
# --- spectral facts
add('N3P', 'e0b', 'N3P', None, 'up', 'c', '`n₃,₁₂₃ = ‖Π^⊥_{f₁,f₂,f₃} χψ̂₃‖_ρ`')
add('N3E2', 'e2b', 'N3E2', None, 'up', 'c', '`n₃ = ‖χψ̂₃‖_ρ`')
add('EPS1', 'lc', 'beta_lead_split|eps1', '6.6452e-5', 'up', 'c', '`ε₁ ≥ ‖u₃‖_ρ`, `u₃ = (L* − λ̃)f₃`')
add('XU3', 'lc', 'Pi3|X_direct_cert', '1.02385e-5', 'up', 'c', '`X ≥ |⟨u₃, g₀⟩_ρ|`')
add('NF12', 'e2b', 'NF12', None, 'up', 'c', '`λ_max(Gram(f₁,f₂))^{1/2}`')
add('MODE2', 'mf', 'L2max_upper', '43.33', 'up', 'c', 'coded `43.33` ≥ sup of the E2 lead quadratic form `Q₂` on `{f₁,f₂}^⊥` (43.3271)')
add('R143', 'e2b', 'R143', None, 'up', 'c', 'Gårding level 2: `sup(−μ₂)`')
add('R163', 'gc', 'sup|*|e1', '16.3', 'up', 'c', 'Gårding: typed `16.3 ≥ sup|e₁|`')
add('R107', 'gc', 'sup|*|e0', '10.7', 'up', 'c', 'Gårding: typed `10.7 ≥ sup|e₀|`')
# --- strip commutator, Sobolev
for n in ('SB', 'SA', 'IA', 'K2', 'DS0', 'DS1', 'DS2', 'DS3'):
    add(n, 'c4', n, None, 'up', 'c', '`constants_v4.json` ' + n)
add('t22', 'e2c', 'b_Drho|sup_2phi1', '2.2', 'up', 'c', 'typed `2.2 ≥ sup 2|φ′|` on `[0, 34.25]`')
add('t12', 'e2c', 'b_Drho|sup_abs_phi1sq_minus_phi2', '1.2', 'up', 'c', 'typed `1.2 ≥ sup|φ′² − φ″|` on `[0, 34.25]`')
# --- E0 alpha-linear form, strip drift, modulation pieces (e0v4b_constants.json)
for n in ('ALIN_sq', 'ALIN_AB', 'ALIN_W1B', 'ALIN_BB', 'M_STRIP_00', 'M_STRIP_01', 'M_STRIP_02', 'M_STRIP_11', 'M_STRIP_12',
          'M_STRIP_22', 'IR', 'IRW', 'RW', 'CD0', 'CD1', 'CA0', 'CA1', 'CB0', 'CB1', 'XW_COEF', 'GABN', 'LOOPC', 'RA2', 'RB2',
          'HOB', 'H12AB', 'H12B'):
    add(n, 'e0b', n, None, 'up', 'c', '`e0v4b_constants.json` ' + n + ' (' + J['e0b']['constants'][n]['source'][:70].replace('`', "'") + ')')
# --- E2 fix constants
for n in ('DAB', 'NH2R', 'SRW', 'ND1', 'ND2', 'ND3', 'ND4', 'ND5', 'ND6', 'ND7', 'ND8',
          'NF1', 'NF2', 'NF3', 'NF4', 'NF5', 'NF6', 'NF7'):
    add(n, 'e2b', n, None, 'up', 'c', '`e2v4b_constants.json` ' + n + ' (' + J['e2b']['constants'][n]['source'][:60].replace('`', "'") + ')')
# --- S2 additions (REVIEW_WP20S §5, F-2, F-3)
add('C_DR_CORE', 'e0b', 'C_DR_CORE', None, 'up', 'c', '`C_dr ≥ sup_core |c_dr|/|α|` (drift α-form, `e0_strip_drift.py`)')
add('AG_MIN', 'sd', 'AG_MIN', None, 'down', 'c', '`inf(1 − |k|(|u₀| + 0.02))` over `[0, 34.25]`, `|α| ≤ 2.5·10⁻⁴` (`e0_strip_drift.py`)')
add('LAMTabs', 'e2c', 're:lamt_residual_repr\\W+-(0\\.\\d+)', '0.2561532224577463', 'exact', 'c',
    '`−λ̃` of the certificates (`f₃`, `u₃` are built for `λ̃ = −0.2561532224577463`; `e2_consts.json` `a_LAMT`)')
add('H33', 'lc', 'beta_lead_split|lemma|H33', None, 'up', 'c', '`|H₃₃| ≤ 32.1486` (E0 lemma (ii); Gram of the modulation system)')
add('OFFD', 'lc', 'beta_lead_split|lemma|offdiag', None, 'up', 'c', '`|β₁₂| ≤ OFFD·A` (`H₃₁, H₃₂` part of the `β` lead; E0 lemma (ii))')
# --- strip cubic H8
for n in ('C3S_012', 'C3S_021', 'C3S_030', 'C3S_102', 'C3S_111', 'C3S_120', 'C3S_201', 'C3S_210', 'C3S_300'):
    add(n, 'sc', n, None, 'up', 'c', 'strip cubic `' + n + '` (`strip_cubic_v4c.json`)')
# --- cubic_E0fine tables
REG = ['0<x<=1', '1<x<=2', '2<x<=4', '4<x<=8', '8<x<=12', '12<x<=16.25', '16.25<x<=31.25']
MONOS = sorted(J['cf']['sup'][REG[0]].keys())
for i, r in enumerate(REG):
    assert sorted(J['cf']['sup'][r].keys()) == MONOS
    for mk in MONOS:
        a, b, c = eval(mk)
        add('CF%d_%d%d%d' % (i, a, b, c), 'cf', 'sup|%s|%s' % (r, mk), None, 'up', 'c',
            'cubic_E0fine region `%s`, monomial `|w|^%d|w′|^%d|w″|^%d`' % (r, a, b, c))

rows, bad = [], []
for (name, fk, key, lit, d, kind, doc) in FIELDS:
    if key.startswith('re:'):
        import re as _re
        txt = open(FILES[fk]).read(); m = _re.search(key[3:], txt)
        rows.append(dict(name=name, file=FILES[fk], key=key, raw=m.group(1), lit=lit, dir=d, kind=kind, doc=doc, ok=F(lit) == F(m.group(1)),
                         sha256=hashlib.sha256(open(FILES[fk], 'rb').read()).hexdigest()))
        if not rows[-1]['ok']: bad.append((name, lit, m.group(1), d))
        continue
    if fk == 'run':
        import re as _re
        txt = open(FILES['run']).read(); m = _re.search(key[3:], txt)
        rows.append(dict(name=name, file=FILES[fk], key=key, raw=m.group(1), lit=lit, dir=d, kind=kind, doc=doc, ok=F(lit) == F(m.group(1)),
                         sha256=hashlib.sha256(open(FILES[fk], 'rb').read()).hexdigest()))
        continue
    o, kp = (None, None) if fk == 'gc' else get(fk, key)
    if fk == 'gc':      # sup over regions
        sub = key.split('|')[-1]
        o = {'raw': max((J['gc']['sup'][g][('|' + sub + '|') if sub != '-mu2' else '-mu2'] for g in J['gc']['sup']), key=lambda t: F(float(t)))}
        kp = 'sup/*/|%s|' % sub
    if fk == 'sc':
        rawtxt = o['raw_upper']; kp = kp + '/raw_upper'
        rawv = max(exact(o['raw']), F(float(o['raw_upper'])))
    elif isinstance(o, dict):
        rawtxt = o['raw']; rawv = exact(o)
    else:
        rawtxt = o; rawv = exact(o)
    if lit is None:
        import math
        if isinstance(o, dict) and 'value' in o and d != 'exact':
            lit = repr(float(o['value']))
        elif d == 'up':      # shortest decimal of the next double up: > the exact double raw (as the verifier's 1-ulp widening)
            lit = repr(math.nextafter(float(rawv), math.inf))
        else:
            lit = rawtxt
    L = F(lit)
    ok = (L >= rawv) if d == 'up' else (L <= rawv) if d == 'down' else (L == rawv)
    if not ok:
        bad.append((name, lit, rawtxt, d))
    rows.append(dict(name=name, file=FILES[fk], key=kp, raw=rawtxt, lit=lit, dir=d, kind=kind, doc=doc, ok=ok,
                     sha256=hashlib.sha256(open(FILES[fk], 'rb').read()).hexdigest()))

for b in bad:
    print('FAIL', b)


def keytxt(k):
    k = k.replace('-', '%2D') if '/-' in k or k.startswith('-') else k
    k = k.replace('/-', '/%2D')
    return '"%s"' % k if (' ' in k or ',' in k) else k


def rawfmt(t):
    return t if '/' not in t else repr(float(F(t)))


L = []
L.append('''import CWFlow.Hairclip.EIS.Const

/-!
# WP-20-S: the constants of the E0 and E2 blocks (`E02C`, `e02C`)

GENERATED by `writeup/lean_wp/WP20S/tools/gen_e02.py` from the certificate files named in each tag. Do not edit by
hand; rerun the generator. Every literal is on the safe side of the certified value, checked by the generator in
exact rational arithmetic (the certificate's binary double, or the upper endpoint of its arb string), and again by
`lean_plan/tools/numerics_table.py`.

* `dir=up`: the statements use the literal as an upper bound; `dir=down`: as a lower bound; `dir=exact`.
* `kind=c`: certified profile constant (arb); `kind=lemma`: a coded value whose validity is a budget inequality of the
  E0 lemma (`E0_LEMMA_v4c_v44.tex`), closed-arithmetic `E02Arith`; `kind=a`: exact.
* Literals of the verifier's `E0B` / `constants_v4` entries are the JSON `value` (raw rounded outward one ulp), as the
  verifier reads them (`constants.py:91–157`). Coded literals (`PI3`, `MODA`, `f572`, `7.52`, `2.2`, `1.2`, `16.3`,
  `10.7`, `43.33`) are those of `rhs_iv.py:39–43` and `run_v4c.sh` (`MODA=25`).
* The `CFr_abc` entries are `cubic_E0fine_0.001_0.01_0.01.json` `sup` (region `r` of `constants.py:17`, monomial
  `|w|^a|w′|^b|w″|^c`); the verifier uses `½·C` per monomial (`rhs_iv.py:35–37`), so does `Expr.lean`.
* The E_I constants that E0/E2 share with the `E_I` block (`QB, BETA1, QAB, MAB, CAB0_dlead, PHIAB, BETAF, FN*,
  KREG*, K12, PHX, S0V, S1V, SF_*`) are taken from `EIS.eiC`, not repeated here.
-/

noncomputable section

namespace CWFlow.Hairclip.E02S

/-- The constants of the E0 and E2 blocks (each field carries its certificate tag). -/
structure E02C where''')
for r in rows:
    tag = '@cert file=%s key=%s raw=%s lit=%s dir=%s kind=%s' % (
        r['file'].replace('/home/claude/', '/home/claude/'), keytxt(r['key']), rawfmt(r['raw']), r['lit'], r['dir'], r['kind'])
    L.append('  /-- %s\n    %s -/\n  %s : ℝ' % (r['doc'], tag, r['name']))
L.append('''
/-- **The verifier's values** (`fin13v4c` production, `run_v4c.sh`). -/
def e02C : E02C where''')
for r in rows:
    L.append('  %s := %s  -- %s %s' % (r['name'], r['lit'], r['name'], r['dir']))
L.append('''
end CWFlow.Hairclip.E02S
''')
open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(L))
json.dump(dict(fields=rows, files={k: dict(path=v, sha256=hashlib.sha256(open(v, 'rb').read()).hexdigest()) for k, v in FILES.items()}),
          open(sys.argv[2], 'w'), indent=1)
print('%d fields, %d fail' % (len(rows), len(bad)))
sys.exit(1 if bad else 0)
