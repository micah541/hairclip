# WP-19-S report: statements of (P2′) and Theorem U-1, `SlowData5`, the `Jet4` link

25 Nov 2026, 07:38–08:03. Writer: Opus. Statements only (no proofs of the package's statements); proofs (WP-19) wait
for review RC3. New files only, `CWFlow/Hairclip/U1/` in `/mnt/c/Users/micahw/agents/lean/CWFlow`; no existing file
edited; no commit. Design (text ↔ Lean table, hypotheses ↔ where the paper proves them, C4 items, findings):
`WP19S_DESIGN.md`. **Not reviewed** (RC3 owed).

## Files (all compile, rc=0, `lq.sh … 4000`, one at a time; lint `heavy=[]`, ≤ 2,880 MB; `int_lint` 0 hits)

| File | Lines | sha256 (16) | Log |
|---|---|---|---|
| `U1/Defs.lean` | 93 | bf161b0b0dfa5dcb | `logs/raw_U1_Defs_1.log` |
| `U1/GraphStatement.lean` | 62 | 5eeb746ad25ec232 | `logs/raw_U1_GraphStatement_1.log` |
| `U1/ModStatement.lean` | 185 | 7cc7c7f48b22874b | `logs/raw_U1_ModStatement_2.log` |
| `U1/U1Statement.lean` | 208 | 61ee86191efae1d3 | `logs/raw_U1_U1Statement_1.log` |
| `U1/Check.lean` | 67 | f5b8b74973642489 | `logs/raw_U1_Check_1.log` |

615 lines. Snapshot `snap/` with `SHA256SUMS` (source hash at start = at end = snapshot, in each final log). Each
statement file ends with `set_option pp.parens true in #print …`; the printed statements are in the logs. Token scan:
no `sorry/axiom/native_decide/implemented_by/maxHeartbeats/admit/unsafe`. `Check.lean`: two `#guard_msgs` axiom
guards (`[propext, Classical.choice, Quot.sound]`) and a `SlowData5` instance (non-vacuity).

## Statements

- `SlowData5` (extends WP-8 `SlowData`): `ψ̂₃, ĥ₂` agree on each closed piece of `c4fun.py` with a function `C^∞` on an
  open neighbourhood; pieces from `slowBreaksPos` = `[0, ½, …, 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 23, 26, 28]` and
  `[28, ∞)`. **Fidelity: `tools/check_breaks.py` → OK** (both `psi3fun`, `h2fun`: 20 contiguous exact pieces, `XC = 28`,
  equal to the Lean list; `logs/check_breaks.log`).
- `BU1 S` = the text's `B` (U1:162): `±slowBreaksPos ∪ ±{10.25, 16.25, 57, 60} ∪ ±{29 − σ_tip, 32 − σ_tip}`.
- `graphLemma_statement` (U:lem:graph (GS°) part + GS:lem:open): `𝒪_GS` open; `𝒰` `C^∞` on an open `V ⊇ 𝒪_GS × [−60, 60]`,
  equal to every (GS°) tip chart (the lift; no `Ψ⁻¹`), even. `gsGap_open_statement` (GS with a gap is open).
- `modulation_a/b/c_statement` ((P2′)): explicit `c_j`, `m`, `r`, `𝒜 = −(mᵀ)⁻¹r`, `𝒪 = {det m ≠ 0}`; (a) smoothness and
  `(c_j∘P)′ = 0`; (b) unique maximal solution from `τ₁` (one-sided) with `c_j ≡ 0`, `τ_mod ∈ (τ₁, ∞]`; (c) generic
  continuation under `ContSet` (Neumann `𝔅 ⊆ 𝒪` and `|𝒜| ≤ c̄` are WP-20 inputs), `T_end : EReal`.
  `BmodSet`, `Bmod_closed_statement` for the text's `𝔅_mod`.
- `U1_statement` (Theorem U-1 (a), (b)): from `IsCDF`, symmetry, `SlowData5`, `C^∞` modulation functions on an open set,
  the ODE on the closed `[τ₁, τ′]`, (GS°) along the path: an open `W ⊇ [τ₁, τ′] × [−60, 60]` and `uC` `C^∞` on `W` with
  path and `𝒜∘P` `C^∞`; `w`-jets (`k ≤ 4` with `∂_τ` commuting, `∂ₓ⁵w` off `B`, Lipschitz `∂ₓ⁴w`, all jets on `(28, 60]`);
  the `w`-equation (`M` at `b_graph = −b_frame`) and its `x`-derivative; **`v = ζw′ ∈ K6.Jet4 10.25 60 (BU1 S)`**,
  `v^{(j)} = 0` at both ends (`j ≤ 3`), `v⁗` bounded; (b) `A², B², V₀², V₂², Λ` `C¹` with the U1:169 derivatives
  (`D₂v = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″`), level-0 integration by parts.

## K5 C4 items

All five are carried by the Lean statements (lift; `P ∈ C^∞`; `τ₁` one-sided + open `W`; uniform `ε′` via open `V`/`W`;
`b_graph = −b_frame`). Proposed text sentences: design §5 (not applied).

## Findings (design §6)

- **N-1** openness of `𝒪_GS` needs the flow's symmetry (tip condition `θ(0) = θ_tip` at nearby `P`); hypothesis
  `SymAbout`; text sentence owed (U1:133, GS:110). Same point as WP-15b's "not claimed".
- **N-2** `𝔅_mod` (bootstrap:44) contains the `τ`-dependent B1(b); (P2′)(c) needs only `Λ ≤ Λ̄` constant. Lean uses that.
- **N-3** (c)'s compactness inputs made explicit (`|α|` bound, `|𝒜| ≤ c̄`, Neumann).
- **N-4** U-1's regularity is on a neighbourhood (open `W`), not only on the closed rectangle.
- **N-5** Lean `χ` is not even (harmless, half-line use only).
- **N-6** WP-8 `SlowData` has no regularity for `f₃`; (P2′) statements assume `Continuous D.f3`; suggest a field.

## Not in WP-19-S (owners)

MOD_IBP integrations by parts (WP-20); U-1 (c) beyond regularity (WP-24-S); U-1 (d) and the (G) half of U:lem:graph
(WP-23-S); T1–T12 split (WP-21). Coordination: WP-15b's compiled `Lift/PathSmooth` (`frameField`) and
`K5JoinV2Statement` (`framePt4`) are imported; its uncompiled `Lift/JointChart`, `K5JoinV2` are not; nothing of it is
restated.

## Hours

About 0.4 agent-hours (07:38–08:03, reading included), 615 lines; every file compiled at the first attempt (ModStatement recompiled
once after adding `Continuous D.f3`).
