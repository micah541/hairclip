# U12 report: Lemma U units U1 (NumUHair) and U2 (launch_statement)

Dec 10, 2026. Repo `/mnt/c/Users/micahw/hairclip` (HEAD 8043db9). Nothing was committed. `Spec.lean` was not edited.
All compiles went through `hc_tools/lq_hc.sh` (1 thread, autoImplicit=false); free commit never fell below 10 GB.
There is no sorry, admit, axiom, native_decide, implemented_by or maxHeartbeats in the 7 new files.

## Verdict
- **U1 is done.** The 4 generated files are installed and compile. numerics_table --strict reads all 144 tags as OK.
- **U2 is done.** `launch_statement` is proved at `NumU := NumUHair Q` for every record `Q` with `LaunchLink Q`, for every `B`, and for every `K` with `K.Bh ≥ B̂`.
  - The bsCanon form is also proved, i.e. the antecedent of `endgame_handOff''''` at `Cells.bsConsts A15 τ₁ hairK`.
  - The `#guard_msgs` checks give [propext, Classical.choice, Quot.sound].
- **Nothing false was found.** Two generator defects are fixed in a patched copy (below).

## New files (`lean/CWFlow/Hairclip/LemmaU/`, untracked; hashes in `SOURCES_SHA256.txt`)

| file | lines | content |
|---|---|---|
| NumUHairBasis / Comps / Sweeps / NumUHair | 45 / 76 / 2382 / 662 | generated (compile 25–35 s each) |
| LaunchDefs | 160 | `c2True`, `c3True` (exactly the paper's c₂, c₃ per y_c-cell, as `sSup` of compact continuous images), `LaunchLink Q` (36 conjuncts `true ≤ Q.field`, generated) |
| Launch | 413 | `launch_cell` (Lemma launch (a) on one cell), 18 `num_i` (the (K2) arithmetic), **`launch_holds`** |
| LaunchHair | 40 | `launch_hairK`, **`launch_bsCanon_hair`** |

## U1 details
- **Defect 1.** The export's generated `NumUHair.lean` did not compile: "unterminated comment".
  - Lean comments nest, and the `+/-` in the arb-ball text of the 24 derived-literal docstrings opens a nested comment.
- **Defect 2.** The tags would not pass numerics_table --strict:
  - `ell1_lo` used `dir=lo`, but the tool only accepts up, down or exact;
  - the 4 sweep-list tags had no raw/lit, so the tool reported them as legacy and UNREADABLE.
- **Fix.** `U12/tools/gen_numu_u12.py` is a copy of the export's `gen_numu.py`; the original is untouched. It changes three things:
  - `esc` also escapes `/-`;
  - `dir=lo` becomes `dir=down`;
  - the list tags become full-tuple tags on the `SWlist_k` defs: `key=sweeps/raw_upper/k raw=(2817 values) lit=(2817 values) dir=up`.
- **Effect.** Only docstrings changed, no Lean term. Basis and Comps are byte-identical to the export's output. The double generation is byte-identical.
- **numerics_table.**
  - On the 4 files: 144 rows, 144 OK, 0 FAIL, 0 UNREADABLE, 0 legacy (unpinned, as expected).
  - On the full tree: the 144 NumUHair rows are OK. There are 3 FAIL + 3 UNREADABLE, all **pre-existing and not mine**, in `TipRay/RampBoxDefs.lean:15/19/23` (wR0, wR1, wR2).
    - The decimal literals there sit below the exact certified double by less than 1 ulp, e.g. `7.475057733935293e-4 < 0.00074750577339352931947`.
    - Their second clauses are unreadable.
- **The NumU instantiation is open.** `UHairTrue` is an abstract record. Only the 36 launch fields have a defined meaning (`LaunchLink`).
  - The other 100 meaning fields (Θ/Γ, A-sups, Kraw/Kz B&B with comps, forcing, K3, outer) have no true-quantity defs yet.
  - So `NumU := NumUHair QHair` with a canonical `QHair` is not built yet. When it is, `LaunchLink QHair` holds by `le_refl`.

## U2 details
- **Proof** (LU:150):
  - At τ₁ the range s ∈ [ln 28, ln 379.5] is covered by [28, 60] plus the five (H3) windows [y_k, 1.5y_k], y_k = 50·1.5^k.
  - Ψ ≤ W·D·φ, and Ψ·z² = (Ψ·y/28)·(ω·z²).
  - (H2) enters through shellE 28 60 ≤ shellE 14 60; (H3) is used at y_w = y_k.
  - Integrability comes only from `smooth_input B τ₁`: the integrand agrees with a continuous one on the open interval.
- **(K2) at launch:** the minimum room is ×1.026 at level 0, cell [168.67, 185] (exact arithmetic, `norm_num`).
- **Float sanity check of the definitions against the literals** (dense grid, not a certificate): the maximum ratio is 0.999999986 for c₂ and 0.999999919 for c₃. The defs match what the export certified.
- **Spec patch:** none of its literals (zone-III pad, Z1R, GhatU, rampN2) enter `launch_statement`. Nothing was needed from it.
- **Ĝ / K / sweeps:** the launch does not use them.

## Records (`TAKEOVER/U12/`)
- `LOG.md`
- `tools/gen_numu_u12.py`, `tools/gen_launch.py`, `tools/float_check_launch.py`
- `gen1/` = `gen2/` (generator output), `genL/`
- `numerics_table_numu.txt`, `numerics_table_full.txt`, `float_check_launch.txt`
- `compile_seq_final.log`, `SOURCES_SHA256.txt`

## Open / for the main session
1. Build the canonical `QHair`: true-quantity defs for the remaining 100 fields. This is fidelity-critical, especially the Kraw/Kz B&B with comps, Θ and rem_m. Then set `NumU := NumUHair QHair`.
2. Pin `u_export.json` (manifest v40), and put the generator fix back into the export stage, or keep the U12 copy as the generator of record.
3. Pre-existing numerics_table FAILs in `TipRay/RampBoxDefs.lean` (wR0–wR2): sub-ulp literals below the certified doubles.
4. Aggregator and lake build: the 7 files are not in any All*.lean yet.
