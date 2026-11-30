# WP-21-S report

**Status: statement layer compiled; ready for RC1. No WP-21 proof started.**
Repo `CWFlow/Hairclip/EIS/` (11 new files, 2,055 lines, ≈1,200 generated): all compile (run F), `heavy=[]` (≤ 2,890 MB),
int_lint 0, no sorry/axiom/native_decide/maxHeartbeats. Snapshot `snap/SHA256SUMS`. Design (for RC1): `WP21S_DESIGN.md`;
field table `logs/FIELD_TABLE.md` (163 entries: field ↔ file/key/raw/lit/dir/kind).

Delivered: `EI_level0_statement`, `EI_level2_statement`, `EI_statement`, `EI_hair_statement` (pairing form at one time;
d/dτ form = composition with `k5_join_v2_statement` / WP-21c); `I₀, L₀, I₂, L₂, Σ_Z, R₅, R_Q, AB, BT` (`Expr.lean`);
`K₀^OR, K₂^OR` (`Defs.lean`); `Num.EI` = `NumEIW` (43 fields) + `NumEIT` (85 fields) at `eiC`; interfaces `ModBounds`,
`SupHyp`, `EIReg`; boxes (B-a)–(B-f), (E0), (E2), (H8), (I3′); derived-sup formulas `supsV` and the WP-21d targets
`derivedSups_statement`, `interp_statement`.

Checks: [float] `tools/fidelity_eval.py`: Lean expressions vs the verifier's own `_ei_v4`/`L_list` (production env),
300 states with `eiC` + 300 with all constants randomised: worst rel diff 6e-15. [exact] `tools/check_tags.py`: 300 tags,
raw re-read at key, literal safe side, literal = `eiC`, sources pinned (constants_v4 args.inputs / manifest_v38): PASS.
[sym] `tools/check_sym.py`: Gårding level-2 closed forms residual 0.

For RC1 (design §5): V-1 sliver note on IR/Gårding fields; forcing fields are composites (λ̃ identity [hand]);
Hardy fields as `∃ f`; `EIReg` on `(−1, 61)` vs chart `[−60, 60]`; `KUBox` stated as hypothesis; `c^a` via generic
`Dtot` (K6 used hand partials); modulation constants kind=lemma (no Num field); σ_tip enclosure as a hypothesis.
About 1.7 agent-hours.
