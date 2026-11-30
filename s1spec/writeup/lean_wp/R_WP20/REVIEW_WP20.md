# R_WP20: independent review of the WP-20 proof rounds (E0/E2 inner energy blocks)

29 Nov 2026. Reviewer: Fable. Read-only outside this directory; no Lean compiled; Python at nice 19, `ulimit -v 800000`.
Target: `CWFlow/Hairclip/E02S/` (45 live files, 8566 lines, uncommitted) + `Cells/E02SLink.lean`; records
`lean_wp/WP20{S,S2,P,Q,R}/`. Labels: [cert] exact (Fraction / sympy, my own scripts in `tools/`), [meas] measured,
[read] read in the source. Nothing here says step 3 is closed.

## Verdict: OK WITH FIXES (no blocking item)

The ten theorems (`E0_split`, `E2_split`, `E0_comm`, `E2_comm`, `garding2`, `E2_lin`, `E0_lin`, `E0_nl`, `E2_nl`,
`E0_nl_hair`) prove the reviewed statements; the only statement changes against `WP20S2/snap` are the four recorded
ones, each justified. The fixes are records, naming and wording. Still open in the package (not defects):
`E0_mod`, `E2_mod` (unit M), hence `E0_block`, `E2_block`, `E02_hair`.

## 1. Statements against `WP20S2/snap`  [meas + read]

Seven of the 17 S2 files differ: `All`, `Const`, `Gard`, `Hyp`, `NumE0T`, `ProofsA`, `Statement`. Full diff read.
No other change: `Defs`, `Expr`, `Drho`, `E0TDefs`, `LopDeriv`, `Spectral`, `ProofsSpec`, `ProofsSups`, `Sanity`,
`B1c16` are byte-identical to S2. No tracked Hairclip file is modified (git diff ignoring CR: empty). The new files
define 97 helper names, all inside `E02S`, `E02S.NlJ`, `E02S.E2N`, `GA`; none shadows a name used by a statement.

| change | what | justified? |
|---|---|---|
| F-1 | `NumE0T.drift`, `NumGard.gard` on `Icc 0 S.xChi1`; `NumE02T.far` on `Icc 12 S.xChi1` (were `34.25`) | Yes. The scripts loop `σ < 32` (`garding_cert.py:61`, `e2_nlin_regions.py:93`, `e0_strip_drift.py`), i.e. `x ≤ 32 − σ_tip = x_χ₁` (`DefsCutoff.lean:158`). A hypothesis got weaker (smaller domain), so every theorem using it got stronger. The hair instance is certified exactly on this set; the old `34.25` left a sliver of about 9e-4 uncovered. |
| F-2(a) | `NumEIW S CE` added to `E0_comm`, `E0_block`; `NumEIW S eiC` to `E02_hair` | Yes. `stripE0` uses `CE.PHX`, which had no meaning hypothesis. The consumer already holds `NumEIW S eiC` (the E_I lemma needs it). |
| F-2(b) | `E02Signs C` (149 conjuncts), `2.2 ≤ C.t22`, `1.2 ≤ C.t12` in `E02Arith` | Yes. I counted 149 distinct conjuncts, each of the form `0 ≤ C.CFr_abc` (140) or `0 ≤ C.C3S_abc` (9), nothing else. Hair instance [cert]: all 149 literals > 0 (smallest 4.02e-37); `t22 = 2.2`, `t12 = 1.2` (equality). |
| F-3 | `LAMTabs` = the exact double `576805778605229·2⁻⁵¹` | Yes [cert]: the literal equals `Fraction(float("0.2561532224577463"))` of `e2_consts.json`; `Cells.AEq.lamtRes` is the same rational, so `lamtRes = −LAMTabs` exactly. The old 16-digit decimal was not the certificate value. |
| IRW | `0 ≤ C.IRW` in `E02Arith` | Yes. `NumE0T.strip` only bounds `IRW²`; the right side is linear in `IRW`. Hair: `2.127e-8 > 0`. |

`E02Arith eiC e02C` rechecked conjunct by conjunct in exact rationals (`tools/arith_exact.py`): ALL PASS. Tight ones:
`1/AG_MIN ≤ CB1` room 4.7e-16 rel, `(35/48)² IR ≤ XW_COEF²` room 8.6e-17 rel; both hold exactly.

`E0_nl_hair` is `E0_nl_statement` at `(eiC, e02C)` with the same hypothesis list [read].

## 2. `garding2`, half-line route  [cert + read]

- `hRa`/`hRb` are stated with `EI2.QT1` itself (imported from `EI2/T1.lean:27`), the same flux `W·QT1` as
  `EI2.T1L2_identity`; `T1L2_identity_flux` re-proves the derivative of that flux inside Lean.
- My sympy (`tools/sympy_recheck.py` C1): `W·D2f·Lv − (right integrand) = (W·QT1)′` with generic `W, a₂, a₁, a₀, v`. PASS.
- At 0 (C2): `QT1 = 0` given `P₁ = P₃ = a₁ = a₀′ = v₁ = v₃ = 0`; each of the four point facts is individually needed.
  In Lean they come from `dphi_zero`, `P3_zero` (`φ″` even), `m_zero` (`S.k_neg`), `q_zero` (`S.sym`, `tip_tangent`),
  and `v₁ = v₃ = 0` from `SpecClass.even`. C4/C5: the coefficient derivatives `a₁′, a₁″, a₀′` of `Gard2.lean` are
  right under the profile ODE and vanish as claimed when `m(0) = q(0) = 0`.
- At `x_χ₁` (C3): `QT1 = 0` given `v₂ = v₃ = 0`; Lean gets these from `SpecClass.supp` and `C³` on an open
  neighbourhood (`iteratedDeriv_zero_of_zero_right`).
- `garding2 : garding2_statement`, statement unchanged apart from F-1 in `NumGard`.

## 3. `E0_comm` flux and the `E0_nl` identity  [cert, own sympy]

`tools/sympy_recheck.py`, log `logs/sympy_recheck.log`, ALL PASS:
- A1: `[L, χ]f = −Σ comCoefⱼ fⱼ` (Lean `comCoef0..3` parsed, against my own Leibniz expansion of
  `L = −∂⁴ − k²∂² − (5km + q/4)∂ + c₀`).
- A2–A5: `e0G` has 12 monomials; `e0DG = D(e0G)`; `(Σ coefⱼfⱼ)c₀f₀ = A f₀² + B f₁² + Dw(G)`; `G = 0` when
  `c₁ = c₂ = c₃ = 0` (both strip ends); `G` has no `c₄, P₃, f₃`.
- A6–A7: Lean `comA`, `comB` = the `AB_poly(5)` formula of `coup_common.py:74–81` (re-implemented, not imported).
- B1: Lean `GraphOp.Fcore` (seven coefficients parsed, `Ji = 1/J`, `al = 1 − ku₀`) `= −al⁻¹(κ_x/J)_x` modulo
  `J² = al² + u₁²`, with `κ` derived here from the frame equations `T′ = kN`, `N′ = −kT`. The other three sign
  conventions fail, so the check is not vacuous.
- B2: `NlJ.kap` is that `κ`. B3: `κ_x = 0` at the tip for even data. B4: the two-IBP structure
  `F(K′/J)′ = (FK′/J − HK)′ + H′K`.

## 4. `E2_nl`  [read, against the verifier]

- `d000_mvt`: MVT on `s ↦ Fgr(u₀ + sw₀, a₁ + sw₁, a₂, a₃, a₄) − s c₀w₀ + s l₁w₁`, derivative
  `A0C·w₀ + A1C·w₁` at the segment point. `A0C = ∂_{U₀}F − c₀`, `A1C = ∂_{U₁}F + l₁` (`Defs.lean:91–95`) are
  `dU0`, `dU1` of `e2_nlin_regions.py:38–39`. `1 − k(u₀ + t w) ≠ 0` on the segment comes from `NumE0T.drift` + `E0Box`.
- The tables are applied at the segment points `(t w, t w′)`, which lie in the `etaE2` box (`seg_box`).
- Boxes: `[0,8]` from `E2Box` (1e-4), `(8,16.25]` from `JetBox16` (1e-3), beyond from `E0Box` + `EIBox.Bc` (0.02).
  These are the certified regions R1, R2a, R2b, R3 of `nl_regions_a2.5e-4.json`; `ND = max(R1, R2a)`,
  `NF = max(R2b, R3)`, `NF7 = max` of A0, A1 (`e2_v4b_constants.py:25–29`).
- Zones: `[0,12]` with ND and `w2tip`; `[12, x_χ₀]` with NF and `supw2f`; strip with NF, `SRW`, `V₀…V₃`, `wstrip`.
  `Expr.ND`, `Expr.E2NS` agree term by term with `rhs_iv.py:291–293, 218`.
- Table signs are taken from the table fields themselves (`|·| ≤ C.NDi`), not assumed.

## 5. Evenness  [read + meas]

- `DefsEnergy.lean:71–79`: `SlowData` has `psi3_even`, `h2_even` (all `x`) next to `ContDiff ℝ 4`. `SlowData5`
  (`U1/Defs.lean:44`) and `SlowData6` (`U1P/Misc.lean:27`) extend it. Used in `NlHair.lean:96`.
- `c4fun.py` has **no reflection code**. It builds ψ̃₃, h̃₂ on `x ≥ 0` (first piece starts at 0) and sets the Hermite
  correction at 0 to `[0, −j₁, 0, −j₃, 0]` (`c4fun.py:71`). I evaluated the jets at 0: `u′(0)` and `u‴(0)` are
  exactly `0` (radius 0) for both functions (`logs/c4fun_tip.txt`). So the even extension `u(|x|)` is `C⁴` on ℝ and
  the two fields are jointly satisfiable. Evenness itself is a definition (the instance must be `x ↦ ψ̃₃(|x|)`), not
  something a script certifies. See item W-1.

## 6. Literals  [cert + meas]

- `numerics_table --strict` on `E02S/`: **227 cert rows, 227 OK, 0 FAIL, 0 UNREADABLE, rc=0**
  (`logs/numerics_table_E02S.txt`). With `--require-pin`: rc=1, 159 not pinned (known R-1).
- Independent of `numerics_table` (`tools/lit_recheck.py`): all 227 tags: instance literal = tag `lit`; tag `raw` =
  certificate value; direction holds in exact rationals against the certificate double. bad 0, unresolved 0.
  Zero-room rows are the four intended ones (`LAMTabs`, `MODA`, `thFM` exact; `thOmega = 1/32`). Tightest others are
  one-ulp roundings (`AG_MIN` down 2.3e-17 rel, `CF2_300` up 6.6e-17, …), all on the safe side.
- The agents' four exact prechecks rerun: ALL PASS (`logs/agent_prechecks_rerun.txt`).

## 7. Hygiene  [meas]

| check | result |
|---|---|
| axiom guards | 55 `#guard_msgs in #print axioms` (52 E02S + 3 E02SLink), all `[propext, Classical.choice, Quot.sound]`; none unguarded; all ten targets guarded |
| `int_lint` | 0 hits / 46 files |
| `int_plus_lint` | 0 hits / 46 files |
| forbidden tokens | no `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `unsafe`, `opaque`, `extern`. `set_option`: 8, all linter or `pp` options (`LopDeriv` 3, `E0CommDefs` 1, `Statement` 4) |
| snapshot = live | 45/45 E02S files + `Cells/E02SLink.lean` equal their latest snapshot (R > Q > P > S2) |
| compile logs | every live hash has an rc=0 record with no `error`/`sorry` line (runs P-Z, Q-Z, R-Z/Y/X); no file was last compiled before one of its E02S imports took its current hash |
| `Cells/E02SLink.lean` | imports `Cells.Table`, `E02S.Const`, `E02S.LamtLink`; all three unchanged since its compile (Q-Z); hash = `WP20Q/snap` |

## Items

Fixes (none blocking):
- **R-1 (records).** All compiles are per-file raw compiles. Owed: aggregator + `lake build`, then commit.
  `E02S/LamtLink.lean` imports the untracked `Cells/Table.lean`, so E02S can only be committed together with it.
- **R-2 (records).** `ModM/{FFields, FFDerive, Statement, Pieces, FromHyp}` import `E2Comm`, `E0Comm`, `Statement`,
  `Split`, `ProofsSpec`, `B1c16`, all downstream of `Hyp.lean` (changed in run Y, 01:44). Their owner must recompile.
  No positional use of `E02Arith` there (grep).
- **R-3 (records).** 159 certificate rows and the new generators/logs (`gen_e0comm.py`, `e0comm_flux.py`,
  `gen_cubc.py`, `lin_flux.py`, prechecks) are unpinned; put them in the next manifest stage.
- **N-1 (naming).** `E0_nl`, `E0_nl_of_IRW`, `E0_nl_hair` are `E02S.NlJ.*` and `E2_nl` is `E02S.E2N.E2_nl`; the other
  six are `E02S.*`. Add aliases in `E02S` before the block assembly.
- **N-2 (robustness, optional).** `E02Arith` is a 14-fold `∧` read by position (`hC.arith.2.2.2.2.2.2.1`,
  `E02Arith.t12`, `.irw`); it was re-indexed twice already. A structure would stop that.
- **W-1 (wording).** `WP20R_REPORT.md` §0 and `LOG.md` say c4fun "reflects". It does not; see §5. Reword, and put one
  sentence in the text round: ψ̂₃, ĥ₂ are the even extensions, `C⁴` because `u′(0) = u‴(0) = 0` exactly.
- **W-2 (docstrings).** `Statement.lean:87` still says "`1 − ku ≥ AG_MIN > 0` on `[0, 34.25]`" (now `[0, x_χ₁]`);
  the JSON region labels `12<x<=34.25`, `xhi: 34.25` are labels only (F-1).

Status, not defects: `E0_mod`, `E2_mod` are interface hypotheses; the two block statements and `E02_hair` are not
proved. The review of the proofs' internals rests on the Lean kernel (recorded rc=0), not on a compile by me.

## Files

`tools/`: `snap_vs_live.py`, `compile_records.py`, `guards.py`, `arith_exact.py`, `lit_recheck.py`, `sympy_recheck.py`.
`logs/`: their outputs, `numerics_table_E02S.{txt,md}`, `numerics_table_E02S_pin.txt`, `int_lint.txt`,
`int_plus_lint.txt`, `forbidden.txt`, `c4fun_tip.txt`, `agent_prechecks_rerun.txt`.
