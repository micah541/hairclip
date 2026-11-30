# d1_export_L2b: report (tag v4c_d1export_L2b, 28 Nov 2026)

Stage for review R_L2S fix R-2 (side-b S33 weight on [250, 350]). Certified python-flint arb (prec 200 for fields, outward; alloc_arb).
Not pinned in any manifest. Labels: [cert] arb, outward.

## Result
- **F3 `F3/zone_250_350/2/Ycoef_sup` = 5663.1530503167** (512 cells) vs `Ytilde_O` 8036.3070959966: **room x1.4191** [cert].
  Was 5170.2821039294 (side-b weight jumping at 350; invalid, point term). Review chain-mode value 5663.153079 (7 digits agree).
- Definition: side a unchanged; side b = w-independent quadratic form in (sqrt chi_b, q) + K_g g(t)^2, g = (5 sqrt chi_b + q) w_b + sqrt chi_b w_b',
  w_b = w_S for t <= 4/5, linear in s to w_O at t = 1, w_b' = 5 (w_O - w_S)/log(7/5) on the rise. comps rows a, b `[side, A, Af, B, Bf, C, Cf]`,
  row g `[g, Kg, wS, dW]` = [0.093380108272694, 8.0014218296859, 6.8055271469067] (each >= exact value).
- **Other 66 fields byte-identical** to d1_export_L2.json (asserted; cert_tag file path normalised). Targets/nodes/parts identical.
- Zone [250,350] one-cell B_c re-picked: 641731/500000 (avail 1.28346; was 1.38295), z4 half 0.006691 a_s (review 0.00669), rate ratio 0.0261.
- Replay v5 with the new export: all level-2 targets PASS, values identical to replay v4. Double runs byte-identical (export: apart from
  one timing string in `log`).

## Files
- `out/d1_export_L2b.json` (sha256 eba872f0b2ab9af05db68124ec001bb3ee900fe4c1d9626151b89a5633939c77; args block with 43 input sha256)
- `out/d1_tree_L2b_v5.json` (4479792a...), `out/u0/u0_d9.json`, `out/run1/`, `logs/`, `SHA256SUMS`, `LOG.md`
- `tools/l2tree.py` (61217325...), backup `tools/l2tree_pre_L2b.py`
Run: `cd /home/claude/s1spec/step3nl_v4c_d1export_L2b && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/l2tree.py --mode export|replay|u0)`

## Limits
- Inputs as d1_export_L2 (17 pinned, 26 unpinned incl. this stage); the export is unpinned (R-5).
- The w-independent side-b B, C literals are exact zeros up to arb cancellation (1.57e-9, 1.25e-12 kept, safe side).
- The Lean link "true side-b coefficient <= Yz2" (incl. WsS <= wS, WsO - WsS <= dW) is owed by fork C2/unit M.
