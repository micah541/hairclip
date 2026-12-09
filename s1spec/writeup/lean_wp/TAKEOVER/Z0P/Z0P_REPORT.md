# Z0P report: `frameChange_statement` (A1) PROVED

`CWFlow.Hairclip.Zone3V2.frameChange_holds : frameChange_statement` (v2b form, Statements.lean:87, unchanged, sha 3a0ccfcb = ZV2B POST).
Axioms: [propext, Classical.choice, Quot.sound] (#guard_msgs). Per-file compiles via lq_hc.sh, rc=0, no warnings.

New files (repo `lean/CWFlow/Hairclip/Zone3V2/`, uncommitted, not in any aggregator):
- `FrameChangeCore.lean` (Mathlib only, ~150 lines): `frame_jets` — with X(y)=A+λ(cy−sG), g(X y)=B+λ(sy+cG), c²+s²=1, D=c+s g'(X):
  X'=λ(c−sG'), G'D=cg'−s, (c−sG')D=1, G''D³=λg''(X), G'''D⁵=λ²(g'''(X)D−3s g''(X)²) (within Icc for G, two-sided for g).
- `FrameChangeL2.lean` (Mathlib only, ~250 lines): `angle_facts`, `slope_bound` (D>0, |cu−s|/D ≤ tan(arctan s_m+β)), `curv_id`,
  `g3_bound` (|G'''| ≤ (1+s_c²)²(λ²|g'''(X)|+3(s_c+s_m)k_c²)), `l2_add_const` (Cauchy–Schwarz by discriminant + Minkowski with a constant),
  `cov_bound` (integral_comp_mul_deriv'', 1 ≤ (√(1+s_m²)/λ)X').
- `FrameChange.lean` (imports Statements + L2): `FC.frame_change_core` (real-variable form) and `frameChange_holds`
  (reads X, g∘X off the cpt equation via e_M ē_M = 1; piece unfolds with len/L_C = q−p).

Notes: every hypothesis of the statement is used except none superfluous beyond F-A3 (StrictMonoOn used only for x_m(p) ≤ x_m(q));
0 ≤ n is used (Na ≥ 0). D ≤ √(1+s_m²) from Cauchy–Schwarz (c+su)² ≤ (c²+s²)(1+u²). No statement defects found.
Owed: aggregator entry / lake build / commit (main session); a Fable glance optional (statement unchanged, proof only).
Records: LOG.md, snap/ (3 files), SOURCES_SHA256.txt, final_FrameChange.log.
