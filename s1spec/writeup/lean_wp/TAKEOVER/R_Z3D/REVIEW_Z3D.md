# R_Z3D: Scripted audit of `Z3D` (`D5A`), `All13`, `Main/Statement`, and `HairclipMain`

Date: 2026-12-16 (UTC)
Note: Automated consistency, token, axiom-guard, `.olean` freshness, and signature-diff audit run after `lake.exe build CWFlow.HairclipMain` (`EXIT_CODE=0`, `11139` jobs). An independent read-only review by a separate reviewer/model remains open.

## 1. Files audited, hashes, freshness, and axiom guards

| file | sha256 (prefix) | `.olean` fresh | `#guard_msgs` (`[propext, Classical.choice, Quot.sound]`) |
|---|---|---|---|
| `lean/CWFlow/Hairclip/Z3D/Arith.lean` | `0302245e9f34` | True | 7 |
| `lean/CWFlow/Hairclip/Z3D/Member.lean` | `ff82cd6e2172` | True | 6 |
| `lean/CWFlow/Hairclip/Z3D/T1Slope.lean` | `7714a56b544f` | True | 6 |
| `lean/CWFlow/Hairclip/Z3D/Point.lean` | `2fa0083889ce` | True | 3 |
| `lean/CWFlow/Hairclip/Z3D/L2Piece.lean` | `e24df0532e95` | True | 6 |
| `lean/CWFlow/Hairclip/Z3D/IntIII.lean` | `03893f8272b5` | True | 6 |
| `lean/CWFlow/Hairclip/Z3D/LemmaR.lean` | `a88a8f21be09` | True | 4 |
| `lean/CWFlow/Hairclip/Z3D/Ramp.lean` | `18c08938a822` | True | 2 |
| `lean/CWFlow/Hairclip/Z3D/Core.lean` | `077534b0b864` | True | 3 |
| `lean/CWFlow/Hairclip/All13.lean` | `3e00d26ce259` | True | 0 |
| `lean/CWFlow/Hairclip/Main/Statement.lean` | `8223e45adbc2` | True | 1 |
| `lean/CWFlow/HairclipMain.lean` | `88af27bd5ef0` | True | 2 |

Totals across the 12 audited files (`forb=0`, `non_std=0`, `stale=0`, `MAIN_WARN_ERR=0`):
- Comment- and string-stripped forbidden token scan (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `sorryAx`, `unsafe`, `opaque`, `@[extern`): **0 hits**.
- Axiom guards (`#guard_msgs in #print axioms`): **46/46** expect and pass `[propext, Classical.choice, Quot.sound]`.
- Build logs: `TAKEOVER/HK13/all13_build.log` (`lake.exe build CWFlow.Hairclip.All13`, `4328` jobs, `EXIT_CODE=0`) and `TAKEOVER/R_Z3D/hairclip_main_build.log` (`lake.exe build CWFlow.HairclipMain`, `11139` jobs, `EXIT_CODE=0`, `161s`).

## 2. Signature diff: `Glue.endgame_handOff₇` → `Glue.endgame_handOff₈`

Scripted diff between `CWFlow/Hairclip/Z3D/Reduce.lean` (`endgame_handOff₇`) and `CWFlow/Hairclip/Z3D/Core.lean` (`endgame_handOff₈`):
- **`CONCL_EQ: True`** — conclusions match token for token.
- **`PARAMS_EQ_MINUS_HZC: True`** — the ONLY parameter removed from `endgame_handOff₇` is `hZc : ∀ τm P, ModPath … → … → Z3D.ZoneIIICore (bsCanon …) σ`. Zero new premises added; zero analysis premises remain.

## 3. Top-level premise audit: `Main.Certs`, `Main.ClosureSigns`, `Main.Step4HandOff`

`CWFlow/Hairclip/Main/Statement.lean` (`Main.Certs S D Bf`) contains exactly **21** fixed-number certificate fields matching `endgame_handOff₈`:
`hN`, `hA`, `hR`, `hCore`, `hDP`, `hDPC`, `hC`, `hNE`, `hMod`, `hE02`, `hMH`, `hGC`, `hGP`, `hTE`, `hCN`, `hSP`, `hSW`, `hHJW`, `hND1`, `hND2`, `hNum`.
- Zero trajectory, flow, or analysis fields (`ModPath`, `BS`, `ZoneIIICore`, `ZoneIIIData`, `UFineObl`, `launch_statement`, `late_open_statement`) appear in `Main.Certs`.
- `Main.ClosureSigns` states the IVT endpoint sign condition for `C1.closureInt` on `[b2_lo_q, b2_hi_q]`.
- `Main.Step4HandOff` names the step-4 hand-off slice (`0 < P₁.t`, `ofReal P₁.t < Tstar`, `P₁.lam ≤ 6.75e-5`, `Zone3V2.HandOffFar ϑ θend`, `H6 → HandOffWith`). Inside `HairclipMain.hairclip_blowup`, `H6` is discharged unconditionally by `HairclipGlue.H6_at_time_of_maximal`.

## 4. What remains outside the Lean proof
- Independent adversarial second-model review of `Z3D/{Arith..Core}`, `Main/Statement.lean`, and `HairclipMain.lean`.
- Independent verifiers for the unverified fixed-number scripts (`ArmEnd`/`ArmRamp`/`ArmCore`, `GS2Cells`, `GS2Sups` `k` rows, independent `CellsCert` evaluator), pin manifest completion, and the `TipRay/RampBoxDefs` / `TipRay/ChartNum` / `LemmaU/Spec` `@cert` tag fixes in `LEAN_TAG_FIXES_v40.md`.
- Hand link C-1 (identifying the step-4 validated numerical Galerkin curve at `t₁` with the Lean maximal flow slice `Φ(t₁)`).
