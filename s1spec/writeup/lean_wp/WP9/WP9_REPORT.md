# WP-9 (Definitions II): report

24 Nov 2026. Statement layer only; no step-3 theorem is proved, and step 3 is not closed.
Not reviewed by anyone but the author (review R3 owed). Design record: `DEFS2_DESIGN.md`.

## Files (new, `CWFlow/Hairclip/`; no existing file edited; no commit)
| file | lines | content | compile (lq.sh 4000) |
|---|---|---|---|
| `Defs2Far.lean` | 268 | `U`, `U₁`, `d`, `∂_s^j`, shell/window energy `shellE`, `η_A`, `E^A`, Lemma U weight `Ψ_ρ`, `𝔈^ρ`, `Launched` | rc=0, `logs/raw_Defs2Far_3.log` |
| `Defs2Families.lean` | 223 | fixed-`L` cone family, far family, member cylinders, (H5) data, B4, Lemma O clause of G, `K₄`, H7 arithmetic | rc=0, `logs/raw_Defs2Families_2.log` |
| `HandOff.lean` | 231 | `IsCharts`, thresholds, `H6`, `HandOffWith`, `HandOff` | rc=0, `logs/raw_HandOff_1.log` |
| `BSMembers.lean` | 330 | `BSData`, `BSConsts`, `FrameLaw`, members GS, B1(a,b,c), BF, B2′, B3U, B4, G, `BS`, `𝔅_mod`, U-fine | rc=0, `logs/raw_BSMembers_2.log` |
| `Defs2Check.lean` | 40 | `#guard_msgs in #print axioms` for 7 lemmas: `[propext, Classical.choice, Quot.sound]` | rc=0, `logs/raw_Defs2Check_1.log` |

Lint: `heavy=[]`, 2,877–2,879 MB for every file. No `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`.
Snapshot `snap/`, hashes `SHA256SUMS`. Earlier failed attempts are kept in `logs/` (`raw_Defs2Far_1/2`, `raw_BSMembers_1`).

## What was decided (details and alternatives in DEFS2_DESIGN.md §3)
- Hand-off and BS are stated with explicit chart witnesses (`u, θ, h, ϑ`), tied to one arc by `IsCharts`.
- (H4) is taken on `y ∈ [14, 700]`, not the theorem's `[48, 700]` (B1): (H2) and G at `τ₁` need it.
- Far family: lift parameters from `ϑ₁(490)` to the far fixed point `θ₀ ± π` of the reflection (B4). The texts give no upper end.
- `K₄ ≤ 0.06` of (H3): the one cylinder step 4 certifies (centre `200λ₁`); the v44 wording differs and I found no consumer (B5).
- B1(a,b) barriers, `Ê`, `B̂`, `C0`, `C1`, `2C′`, and `a, b` are parameters (§4).
- Sign of `b` (coordinator note, WP-16): `BSData.b` is the frame `b` (`ξ′ = −λb`), fixed by `FrameLaw`; graph equation uses `−b`. The hand-off contains no `b`.
- WP-8's `OMembers` parameter of `G` is now supplied (`OMembersAt`; `MemG.gat`).

## Findings in the texts
B1, B4, B5 above; B7 (in the tail of B1(a) "`a*λ`" is the tail scaling variable, not the frame scale); B2 (x-boxes and ray-y boxes are related by the chart lemma, not by `y = x − 2.249…`); B14 (charts are `C¹` in the definitions; smoothness under (H6) is not proved in Lean).

## Not done
Non-vacuity example; instance of WP-10's `BootstrapData` (WP-12); `Numerics.lean` fields for (H2)/(H2f) on `shellE` (WP-13); independent review.
