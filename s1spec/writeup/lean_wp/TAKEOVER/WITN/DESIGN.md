# WITN: the witness functions of `P2A.BaseCert` removed (Dec 26, 2026)

## Problem
`P2A.BaseCert` quantifies over functions (`ks, U` at every time; `U, dg, r, δ, η, d0, d1, e, wc, we, M, MR` at the hand-off) and asks for regularity of them
(`Zone0.hc`, `iU`, `iU2`, `iq`, `iE`, `iI`, `iM`, `r_cont`, `r_odd`, and in `FrameNum` `id0, id1, ie, iwc, iwe`). The programs only give numbers on cells.

## Solution: no free function is left
**During the energy argument** (every time `τ`) both witnesses are explicit formulas in the base, the weight and the numbers `J` of the slab:
- `Uc J r a x = sqrt( CU_a / (w sg^a sqrt sg) )`, `CU_a = κ_a A_a² + 2 A_a A_{a+1}`  (equality in `SupCert.c1, c2, c3`);
- `ksE W th l m x = max_{|t| ≤ 1} |th_{m+1}(2l - x + 2Wl t)| + slk m / l^{m+1}`, `slk = (.0011, 2.5, 7000)`;
  continuous in `x` because a maximum over a compact set of a jointly continuous function is continuous (`IsCompact.continuous_sSup`);
- `UE a = Uc a` for `x < 1.02 l` or `a = 3`; for `a = 1, 2`, `x ≥ 1.02 l`: `max (Uc a x) (Uc a (2l - x) + hhOf(ksE)_a(x) Λb)`  (so `z1, z2` hold by definition).
What remains as premise: the inequalities for these explicit functions. A cell table with values `≥` the function is interval arithmetic, as for every other clause.
`SupCertN` replaces `U0 c1 c2 c3 z1 z2 hks` by one new clause
  `slack : ∀ m ≤ 2, ∀ y ∈ [l/10 - 2Wl, .98 l + 2Wl], Uc (m+1) y ≤ slk m / l^{m+1}`   (tested by c4l as `slack`).
All other clauses are those of `BaseCert` with `ks, U` replaced by `ksE, UE`.

**At the hand-off** the witnesses are finite tables (`structure FinTab`, knots and values are numbers):
- `pw t f n`: piece `f i` on `[t i, t (i+1))`, last piece to the right; `stp` = constant pieces (`δ, η, e, we, M, MR, U`), `pol8` = polynomials of degree 7 around cell centres (`d0, d1, wc`);
- `rodd rn N`: odd continuous piecewise linear function with nodes `j/16`;
- `dgF x = n0 (int_0^x 1/w)^{1/2}` (equality in `NormNum.pos`); c6err.py bounds it from above, all clauses are monotone in it.
Integrability, continuity and oddness are proved for all tables.

## Statement
`P2W.BaseCertN : Prop := ∃ D X, CertForN D X`; `CertForN` = `CertFor` with `slab` and `fin` in the form above, all other fields textually the same.
`baseCert_of_N : BaseCertN → P2A.BaseCert`; `hairclip_blowup_finiteN` (P2W/Main.lean).

## What the programs must test in addition to c4l.py
1. c4l uses in the zone the value `|k_a| + U_{a+1}` where `ksE` has `|k_a| + slk_a/l^{a+1}`, which is larger. New: `slk` in place of `U_{a+1}`, and the max with `Uc a x`.
2. c1.py computes `H0, H1, H2, e2` with `l` = upper end of its ball; `J.κm = 18.9/l1` with `l1` = printed upper end (up to 1e-8 larger). New: factor `1 + 1e-8` on H and e2, `l1/l ≤ 1 + 1e-8` tested.
3. `the`: c4l adds the rate and the jumps of the joints (hand step). New: `|π + the(s)| ≤ nde` evaluated for all `s` of every slab, no jump argument.
4. Constants are read from `BaseCert.lean`.
