# G_ELL: the ellipse-sup rows at SA.peak (gate GA1 + the `.b1c` ellipse row of GA2)

Dec 9 2026. Python only. No Lean or pinned file was touched. Tools: `tools/ell_witness.py`, which writes `out/g_ell.json`;
`tools/sanity_sample.py` is a float sanity check; `tools/watch.sh` runs a job at nice 19 and kills it above 800 MB RSS.
The run took 3 s at about 60 MB. A second run is byte-identical: `g_ell.json` sha256 8071f7c4…, `ell_witness.py`
6fc5cb20…, `sanity_sample.py` 545d01a4…. The sha256 of each Lean source read is recorded in the JSON.

## Verdict: all four rows PASS. Every side condition is an exact `Fraction` inequality [cert].

| row | Lean target | witness bound [cert] | room (target / bound) | joint sup [est] | box form [est] |
|---|---|---|---|---|---|
| (a,b): `modBoundsR2_2` RHS ≤ `SA.abar` | 2.140390000000001e-7 | 2.028476e-7 | **×1.0552** | 2.028461e-7 | 2.1908e-7 (FAIL) |
| β: `modBoundsR2_2` RHS ≤ `SA.betabar` | 2.354880000000001e-9 | 1.894877e-9 | **×1.2428** | 1.894869e-9 | 2.5901e-9 (FAIL) |
| `.b1c` [10.25,16.25], `sset1` (K ≤ 30300) ≤ 0.9e-3 | 9e-4 | 7.48536e-4 (ratio **0.7485**) | ×1.2023 | 7.48520e-4 | — |
| `.b1c` [10.25,16.25], `sset0` (K ≤ 30300) ≤ 0.9e-3 | 9e-4 | 4.2466e-5 | ×21.2 | 4.2465e-5 | — |

Each witness bound is within 1 + 3e-5 of the true joint sup, so the rounding of the witnesses costs almost nothing.
Sanity check: on 2·10⁵ random feasible states (including |α| < α₁), the largest value of row value / witness bound
was 0.9983, 0.9895, 0.9978 and 0.9956 for the four rows.

## Region and formulas (taken verbatim from the Lean sources; `assert`s in the script check them)
- Region: `A, W₁, B ≥ 0`, `W₁² ≤ AB + c₁A²` with `c₁ = 0.5804000000000001` (`EI.interp_statement`), and
  `A² + εB² ≤ peak²` with `ε = epsE = 1/100000` and `peak = 5.3085e-8` (`energyE ≤ Lam ≤ peak²`;
  `SAHypT.lam_peak` holds at every τ).
- `|α| ≤ alpha1 = 3/20000`. Every term is monotone in |α|, so each row is evaluated at α₁.
- (a,b) RHS: `(CAB0+CAB0_dlead+MAB·al)A + QAB·(A+W₁+B)² + PHIAB·Fn(al) + stripABR2`.
- β RHS: `(BETA0+BETA0_dlead+BETA1·al)A + QB·(A+W₁+B)² + BETAF·Fn(al) + stripBR2`.
  Here `Fn = FN0·al + FN1·al² + C3·al³`, and all literals come from `eiC` and `modC`.
- `.b1c` row: the `ir` row of `qB1c` comes from `S0r`/`S1r = max(sset_j K12, sset_j KR16)`, with `K12 = 992.4` and
  `KR16 ≤ 30300` (`tipNum_KR16_le`). The row is normalised by 1e-3, and `c' = 0.9` (`bsC'`).

## Lean-shaped witnesses (exact rationals)
**Rows (a,b) and β** use two AM-GM steps and one Lagrange multiplier (`quad_le_lam` from `TipRay/RampSupNum.lean`):
1. `2(A+B)W₁ ≤ s(A+B)² + W₁²/s`, which gives `(A+W₁+B)² ≤ (1+s)(A+B)² + (1+1/s)(AB + c₁A²)`.
2. `L·A ≤ (L/(2u))A² + Lu/2`, where `L = c0 + c_al·α₁`.
3. Apply `quad_le_lam` with
   `a = Q((1+s) + (1+1/s)c₁) + L/(2u)`, `b = Q(2(1+s) + (1+1/s))`, `d = Q(1+s)`.
   This needs `a < λ` and `b² ≤ 4(λ−a)(λε−d)`.

The resulting bound is `λ·peak² + Lu/2 + Fcoef·Fn(α₁) + strip ≤ target`.

| row | s | u | λ |
|---|---|---|---|
| (a,b) | 3429/5000 | 1327/25000000000 | 35811000 |
| β | 2901/100000 | 1367/100000000000 | 577410 |

**`.b1c`, the `sset1` row.** This is `RampSupNum.row_v` with `x=A, y=B, z=W₁, K=30300, Ψ=PHX=1.0830000000000002,
c=c₁, eps=1/100000`. The witnesses are `t = 1167/50`, `λ = 198830000`, and `T = 9e-4`.

**`.b1c`, the `sset0` row.** This is `row_u` with the same constants. The witnesses are `t = 236/3125`, `λ = 639930`,
and `T = 9e-4`.

The existing `sset0_num`/`sset1_num` (T = 1e-4 and 1e-3) are of exactly this shape, so only the numerals change.
The (a,b) and β rows need a small new lemma of the same kind (steps 1–3 above), about 40–80 lines.

## Task (2): other consumers of ā and β̄
- `SAHypT.ab` (`|a|,|b| ≤ SA.abar`) and `SAHypT.alpha_mod` (`|α′ − lt·α| ≤ SA.betabar`) use the same literals,
  `SA.abar` and `SA.betabar`. So do `LemmaU.modAB_input` and `alphaMod_input` (in `UInputs`).
  The (a,b) row covers |a| and |b| through `√(a²+b²)`. For `alpha_mod`, the β row applies once the modulation law
  `α′ = λ̃α + β` is used with `lt = λ̃`. That link is consumer glue and was not checked here.
- `.f2` (`|a|,|b| ≤ 0.5·10⁻⁶`) does not need the ellipse. The box form 2.19e-7 already passes, and the ellipse row
  gives a ratio of 0.2028.
- At the hand-off point, `Λ(τ₁) ≤ 2.5e-15 < peak² = 2.818e-15`. The same witnesses hold there, because every bound
  is monotone in the radius R².

## Caveats and what the Lean consumer must supply
- The Lean premises the consumer must supply are `A² + εB² ≤ peak²` (`shapeRhoSq` and `epsE` against `Lam`, which
  needs `σ_tip ≤ 32`), the `interp` bound with `NumEIW`, `EIReg` and the `σ_tip` box, and `|α| ≤ α₁` from B1(a)
  with H-3.
- The joint-sup and box-form columns are mpmath estimates [est] (a dense θ-grid plus a ternary search on the
  ellipse boundary). They are diagnostics only. The certified statements are the exact witness inequalities.
- The (a,b) row has only 5.5% room. That is enough, but nothing in that row can be loosened.
