# HJWN: split of the H-J-W certificate (SCOPE_CERTA §1) — REPORT (2026-12-17)

**Result.** `CWFlow.Hairclip.HJWN.hjwCert_of_N : HJWCertN → HJW.HJWCert` is proved in Lean. Axioms are
[propext, Classical.choice, Quot.sound] (`#guard_msgs`). No sorry, admit, axiom, native_decide, implemented_by or
maxHeartbeats. Each file was compiled on its own with lq_hc.sh (all rc=0). No tracked file was edited and nothing
was committed.

## Files (lean/CWFlow/Hairclip/HJWN/, sha256)
- Deg.lean (ee97c374…): the XU/RL degree combinators and the `xu`/`rl` tactics.
- Defs.lean (f60b4dc9…): defines `rad2`, `radSmul`, `hH`, `HJWCellQ` and `Q2 = q*²·hi`, and the two fixed-number
  predicates `HJWBoxBound` (`hPart ≤ max(r1,0)·hi` on `Lyap = hi`, `rad2 ≤ Q2`, `0 ≤ α ≤ aup`) and
  `HJWRadialTest` (`hH ≤ ½(1−δ)(1−θ)Q2` on `Lyap = hi`, `rad2 = Q2`). It also defines `HJWCertN`
  {marchBox, marchRad, anchorBox, anchorRad}, and `cellUQ`/`cellTQ` (= `HJW.cellU`/`cellT` plus `q*`).
- XScale.lean (8c4d991c…): `hPart_xsmul`, the x-only scaling at fixed α.
- Radial.lean (ba8cdb9a…): the radial lemma `hH_rad`, `ν⁸·H(y) ≤ H(radSmul ν⁴ y)`.
- Assemble.lean (31d1467e…): the shell with radial descent, the region below the shell, `Lyap = 0` by perturbation,
  `hjwCellBound_of` (generic over cells), and `hjwCert_of_N`.
- All.lean (b04446f4…): the aggregator.

## Certified numbers
Only one new number is used: q* = 256 for both cells. It is tagged @cert, from hjw_export.json `optionU.qstar` and
`tail.qstar`, dir=exact. Running `numerics_table.py --lean-dir …/HJWN` gives 2 OK, 0 FAIL, both pinned. The values
aup, hi and r1 are reused from HJW/Defs.lean.

## Caveats (provenance; the Lean statements themselves are exact)
1. `bb.py` evaluated at s_hi = nextafter(√Ly_hi) ≥ √hi. The fields are stated at Lyap = hi. Going from one to the
   other uses the x-scaling monotonicity, which XScale proves in Lean, but the B&B rerun at Lyap = hi itself was
   not done.
2. `bb.qcut` trims q inside the B&B using the radial lemma, which is now proved in Lean. The optional python rerun
   with qcut disabled was **not run**, as instructed.
3. The radial test is certified with factor 0.999·(1−10⁻¹²). The Lean field uses the weaker factor 1.
4. hjw_stage.py, tail_cert.py and its log are still unpinned (as before).
5. Lint warnings remain (unused simp arguments in Radial.lean). They are cosmetic.

## Plug-in
`StatementL` can replace the premise `HJWCert` with `HJWCertN` via `hjwCert_of_N`.
