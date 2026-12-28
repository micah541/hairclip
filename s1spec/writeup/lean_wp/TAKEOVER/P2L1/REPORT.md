# P2L1 report (Dec 23): first Lean units of the new proof of Theorem P2

Lean: `lean/CWFlow/Hairclip/P2/`, 8 files, each compiled alone with lq_hc.sh, rc=0 (raw/*.log). No lake build, no commit. Not reviewed.
No forbidden token. Axioms of the guarded theorems: propext, Classical.choice, Quot.sound.

| file | content |
|---|---|
| Defs | KC1 `errEq`. Hyps: both angles `Jet 4` on [0,X], equal at 0, base θb''(0)=0; residual ρ = θb_τ - RHS(θb) by definition |
| Energy | KC2 `level0_identity`, `static_form`, `residual_pairing`, `nonlin_pairing`, `feedback_pairing` (single time; W, W1 vanish at X; W1 has only a right derivative; u(0)=u''(0)=0) |
| Coer | KC4 `coer_of_tables` for v with 2 derivatives, v(0)=v(X)=v'(X)=0, from `RicCert`; cut-off `form_cut_point`, `moving_nonpos`, `feedback_split` |
| Level0 | `level0_ineq` = KC2 + cut-off + KC4 for v = ζu. Cut-off hypothesis `hD` is equivalent to l'/l <= c - Q(x)/x where ζζ' is not 0 |
| Pair | `pair_primitive`, `nonlin_bound`, `R_bound`, `S_bound`, `feedback_defect` |
| Close | KC6 `closing`: slabs, jumps, finitely many side members |
| Angle | `flow_T`: for `IsCDF I γ`, `SymAbout I γ p`, t' = λ⁴, λ' = -cλ the angle in scaled arclength from the tip satisfies (T); θ(0)=θ''(0)=0. `ang_tangent`, `ang_odd`, `symAbout_pi`, `ang_smooth` |

Kill check: KC2 = Defs + Energy + Level0 + cut-off part of Coer: about 550 lines (< 1500).

## Checked outside Lean
sympy: static identity, square completion with the 4x4 matrix, cut-off commutator: residual 0 (`scripts/id.py`, `scripts/coer.py`; the commutator as written in `Com` was checked inline, no script kept).

## Not covered
- `level0_ineq` is at one time. d/dτ under the integral = KC3, not started.
- Not bounded in Lean: the integral of `Com`, the term ½K'g∫(xW)'u², and norms on the cut-off zone (reflection, KC9). `Pair` therefore leaves ‖u'‖, ‖u''‖ without cut-off on the right.
- `RicCert` and all numeric bounds are hypotheses. No data is imported, no instance is proved non-empty here.
- The link θ -> step-4 base and gauge (foot point, position) is KC10/transfer, not started.
- KC3, KC5, level 4, KC7-KC9: not started.

## Remarks on the hand proof
1. PROOF.md §4(b) (version 1) lists a ζζ'u'u'' commutator term. It is absent. P2NEW/STATEMENT_CHANGES.md confirms this.
2. W'(0)=0 is not needed. In KC4 v''(0)=0 is not needed.
3. The end condition of KC4 concerns only the (V,G) block of M, since v(X)=v'(X)=0.
4. The Gauge* theorems are tied to the clip's initial data and the α coordinate, so `Angle` is a new derivation from the `Curve` evolution formulas. Only the parity lemmas of GaugeGeom are used.
