# S1FINE: a sharp enclosure of S1 inside Lean (replaces chain.py)

**Verdict: GO, and done.** Lean files `CWFlow/Hairclip/S1Fine/` (8 files, 1200 lines, 53 KB of data) compile (rc=0), axioms
`[propext, Classical.choice, Quot.sound]`. No existing file is changed. Reviewed (R_S1FINE: sound with fixes, applied in section 5a), not in an aggregator, no lake build.

## 1. Idea (the proposed Sx about 40 / degree 45 data are not needed)
The polynomials `PM`, `PP` of `S1Ex` (runs at the two ends `em`, `ep`) are already accurate. The radius 1e-13 of
`S1Facts.tube` comes only from the unknown position `δ = (ε − em)/(ep − em)` in `[0,1]`.
1. `prof S1 = (1 − δ) P⁻ + δ P⁺ + e`. The defect of the mix is at most the larger of the two defects plus the quadratic term
   `δ(1−δ)(ΔkΔq, ΔkΔp)`. One new integer error recursion (four sub-steps per piece, a priori bound `2^−60` instead of
   `2^−10`) bounds `e` for all `δ` at once. The start error at `Sx` comes from `S1Facts.mem` (the TailSet enclosure).
2. The two tip equations `m = q = 0` (`S1Facts.m0, q0`), linearised at `τ₀ = T0/2^80`, give `δ` and the tip (Cramer's rule).

## 2. Statements (file `Final.lean`, `Tip.lean`)
`structure Fine (S : Shrinker) : Prop`
* `sig  : |S.sigmaTip − (Sx − (229 + T0/2^80)/8)| ≤ DT/2^103` (2.8e-19)
* `tube : PM[n]? = some x → PP[n]? = some y → Rad[n]? = some Q → ∀ σ ≥ σ_tip in piece n, ∀ j,
  |prof S σ j − (Pv x τ j + Pv y τ j)/2| ≤ vR Q j`, `τ = 8(Sx − σ) − (2n+1)`
* `tail : ∃ ε, |ε − (em+ep)/2| ≤ DD/2^40·(ep − em) ∧ ∀ σ ≥ Sx, (ε, σ, prof S σ) ∈ TailSet` (`DD/2^40` = 1.79e-4)

`fine_of_facts : S1Facts TailSet S → Fine S`, `S1_fine : Fine S1`,
`S1_tip : |S1.k 0 − sk/(2B)| ≤ 4.0e-19 ∧ |S1.p 0 − sp/(2B)| ≤ 1.1e-18`.

Radii (k, m, p, q): at most 4.0e-19, 1.8e-19, 1.1e-18, 2.2e-18 (near the tip); relative to `|k|` about 3e-19 everywhere, also in
the tail.

## 3. Files
| file | content | compile |
|---|---|---|
| Check.lean | integer tests (no Mathlib) | 35 s |
| Data.lean | generated: Wf, Rad, T0, DD, DT, tip values | 5 s |
| Cert.lean, Cert2.lean | the tests, `decide +kernel` | 190 s, 186 s |
| Sound.lean | soundness (`mix_sound`, `runF_sound`, `rad_sound`) | 30 s |
| Final.lean, Tip.lean, All.lean | the theorems | 30 s each |

Generators: `scripts/gen_lean.py` (exact integers; replays the Lean tests; negative tests: W reduced by 2 per cent, start error
doubled, both rejected; second run byte-identical), `scripts/gen_cert2.py`. `scripts/leancheck.py` compares every number used by
the Python side with the Lean text.

## 4. Use for the external rows
`scripts/proffine.py` turns `S1_fine` into the profile file (values at the nodes = ball evaluation of the Lean polynomials with the
Lean radii; for `σ ≥ Sx` the TailSet formula), `scripts/f3fine.py` integrates the Lean adjoint of `F3 S1`. chain.py (the interval
Newton step) is not used. Changes in the row programs (none in a row's statement):
* `f3fine.py`: W is integrated in `σ` from `σ = 32` exactly; in `x` the error of σ_tip was amplified by e^46;
* `base.py`: `θ(x) − θ_∞` and `q − σ` are summed from the far end (no cancellation);
* self-tests (code checks with difference quotients or exact zeros): tolerances raised from 1e-20 / 1e-40 to 1e-8 / 1e-12,
  `nl0.py` runs its self-test on ball midpoints.

## 5. Row results [cert] (one code version, one profile file; `out/COMPARE.txt`)
1036 rows rerun with the profile from `S1_fine`: 1035 PASS, 1 HAND (`QLinkL.int_W_integrable`, proved in CertRed), 0 FAIL,
0 UNDECIDED; same rows and same Lean literals as S1LINK. Not rerun in this first run: the 25 `cells.py` rows (they do not read the profile; see 5a) and
the 2 comparison rows with the old CAPD f3. No literal and no padding has to change.

The rooms are unchanged except in the sixth digit; the largest relative loss of room is 3.4e-4 (`NumNl0.mc2.M3`).
Thinnest rows that depend on the profile (relative room): `NumE0T.drift CA1` 1.7e-13, `TipEncl` 1.8e-10 (now also a consequence
of the Lean theorem), `NumMod.m00` 3.4e-9, `NumEIT.IR_d300` 1.1e-8. The profile's relative radius 3e-19 is far below
all of them, so a radius of 1e-25 is not needed.

Negative tests: T0 changed by 2^-50 is rejected by `proffine.py`; a changed tube coefficient is seen by `tubecheck.py`.
`tubecheck.py` ends rc=0. Its tail test no longer subtracts two balls of radius 3e-19: `q − σ = −∫_σ^∞ k p` is integrated from the
profile and compared with `vr en²` for x = 29..79 (largest ratio 0.97814; the ball used by the row programs contains the value).
The compile logs are tied to the sources in `log/lean/SOURCES_SHA256.txt` (`scripts/leanhash.py`).

## 5a. Fix round after the review (R_S1FINE/REVIEW.md, F-2 to F-4)
* A non-finite cell in `sup1` (chk.py) or `bsup` (bx.py) and two disjoint enclosures in `_tf` (base.py) now raise `EnclosureError`.
  In `bsup` a non-finite bound for only one of the two signs was also dropped, at every level of the subdivision; repaired too.
  `scripts/negnan.py`: the four defects are errors now; the old code (`negnan.py old`) accepts all four silently.
* `f3fine.py`: for x < 4/16 the last four steps run on the x pieces, every step inside its own piece (asserted for all i).
  `scripts/cmpadj.py`: pieces 4..547 identical, 0..3 overlap, largest difference 1.0e-32.
* `base.py`, `chk.py`, `f3.py` default to `prof_A.pkl`, `adj_A.pkl`; `compare.py` writes `out5/SUMMARY.json`, which names the source.
  The S1LINK records are left as they are (history); for S1 and f3 this directory replaces them.
* Results of the rerun: `out5/` (one code version 626f2baca6b4; `out/COMPARE5.txt`, `out/cmp45.txt`): 1036 rows, 1035 PASS, 1 HAND, 0 FAIL; no new error raised. All 1064 file rows have
  the status they had in `out4/`; 48 values and 31 rooms changed, rooms by at most 1.8e-9 relative (`NumNl0.lin2`), all before/after
  intervals overlap. The 25 `cells.py` rows were rerun too: 25 PASS, identical to S1LINK.

## 6. What stays outside Lean
The Taylor steps (ball arithmetic) from the node values of `S1_fine`, the integration of the linear adjoint equation, and the
row programs themselves. The nonlinear existence/uniqueness step (interval Newton in chain.py) is gone for the Cert1-3 rows; P2CERT C6 still reads the chain.py profile (F-1, WITN3).

## 7. Open
Aggregator + lake build; pins; C6 of P2CERT on the new profile (review F-1, WITN3).
