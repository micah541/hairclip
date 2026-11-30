# WP23b_R2: review R_L2S fix R-2 (side-b S33 weight on [250, 350]) + R-4 LOG wording

28 Nov 2026. Spec: `lean_wp/R_L2S/REVIEW_L2S.md` §2 F-2, §3 R-2, R-4. Labels: [cert] arb outward, [float] sanity check.
Nothing here says (D1), Lemma S(A) or step 3 is closed.

## 1. Export (new dir `s1spec/step3nl_v4c_d1export_L2b/`, see its LOG.md, D1EXPORT_L2b_REPORT.md)
- F3 redefined (side a as before; side b = w-independent quadratic form + K_g g(t)^2, g = (5 sqrt chi_b + q) w_b + sqrt chi_b w_b',
  w_b = w_S for t <= 4/5, linear in s to w_O at 350). **F3 = 5663.1530503167 (512 cells) vs Ytilde_O 8036.307, room x1.4191** [cert]
  (review chain-mode 5663.153079). Zone B_c re-picked 641731/500000 (avail 1.28346), z4 half 0.00669 a_s.
- **Other 66 fields identical** to d1_export_L2.json (asserted, cert_tag path normalised); targets/nodes/parts identical; replay v5 all PASS.
- `d1_export_L2b.json` sha256 eba872f0b2ab9af05db68124ec001bb3ee900fe4c1d9626151b89a5633939c77. Double runs identical (export apart from one
  timing string in its `log`; replay byte-identical).

## 2. Lean (uncommitted WP23b_S files, regenerated/edited in place; old copies in `old_gen/` with SHA256SUMS)
- `tools/gen_numd1L2_L2b.py` = copy of WP23b_S gen_numd1L2.py: export L2b (sha prefix asserted), F3 rows a, b, g; new defs in
  `NumD1L2.lean`: `wBz`, `wB1z`, `gZ2` (literals wS, dW from row g), `Yz2 = … + Kg * gZ2 t ^ 2`; cert tags `file=s1spec/step3nl_v4c_d1export_L2b/…`;
  new banner (accepts the WP23b_S banner when overwriting). NumD1L2Basis/Comps differ from the old only in banner + header lines.
  Second run byte-identical (`logs/gen_run1.sha`).
- `PW2Spec.lean` (hand edit): new `wB s := if PW1.tz s ≤ 4/5 then WsS else WsS + (WsO − WsS)(5·PW1.tz s − 4)`,
  `wB1 s := if PW1.tz s ≤ 4/5 then 0 else 5(WsO − WsS)/PW1.l75`; `halfY3` (H3) with `g = (5√χ₂ + qB)·wB + √χ₂·wB1`; `halfU = dlF·χ₂·wB²`;
  docstrings (side-b weight; S33Spec majorant note, statement unchanged); `#print wB`, `#print wB1`. Nothing else changed (diff vs old_gen).
- PW2Cross* (other agent) not touched; it does not import these files (PW2CrossCore imports Cutoff, SA.Consts, Mathlib only).

## 3. Checks
- `tools/fc_l2_L2b.py` (adapted copy of WP23b_S fc_l2.py) → `out/fc_l2_L2b.json`, `logs/fc_l2_L2b_run1.log`: **285 checks, 0 fail**
  (FC-A/B/C/D/E as before; FC-C F3 max at 2001 points 5591.549 ≤ lit, ratio 0.987; FC-F halves incl. H3/H4 at 3 (w_b, w_b′) points + PW2Spec
  text fragments; FC-G F3 literals verbatim in Lean Yz2; FC-H wS ≥ WsS, dW ≥ WsO − WsS [float, vs arb balls]).
- `numerics_table.py --strict --lean-dir …/SAD1` (`logs/numtab_1.log`): **148 rows, 148 OK, 0 FAIL, 0 UNREADABLE** (Ycoef_250_350_lvl2 5663.153).

## 4. Compiles
`tools/pass.sh F` (`logs/pass_F.log`, raw logs `logs/raw_<file>_F.log`; lq.sh 4000, 1 thread, autoImplicit false, lints int_lint/int_plus_lint/
token scan 0, import closure heavy=[] 2887 MB), dependency order: NumD1L2Basis, NumD1L2Comps, NumD1L2, NumD1L2Link, Asm2Stmt, PW2Spec,
Asm2Main: **7/7 rc=0, 0 errors, 0 warnings**; all `#guard_msgs` axiom guards (Asm2Stmt 2, Asm2Main 3, NumD1L2Link 4) pass = [propext,
Classical.choice, Quot.sound]. Source sha256 equal at start/end of each compile. `#print`s of PW2Spec: `logs/prints_PW2Spec.txt`.
Snapshot `snap/` (+SHA256SUMS). No lean.exe left, no lock; no lake build, no commit; no tracked (committed) file modified (git status).
DivAlg2, PW2Q, PW2W unchanged and not dependents (not recompiled).

## 5. R-4: correction note to WP23b_S/LOG.md "six halves" (that file is not edited)
- (i) `X₂` in WP23b_S/LOG.md l.64 is the **weighted L⁴ quantity** `X₂ := ‖√χ₂ z₂²‖_Θ` (from the L⁴ identity on P₂ with the outer foot),
  not a sup `sup_{P₂} √φ₂|z₂|`; the bound `X₂ ≤ ‖M₁(3√χ₂z₃ + (κ√χ₂+q)z₂)‖_Θ + Z₁‖h_f z₂‖` is as stated.
- (ii) The parenthetical remark at l.69–71 ("if the Cauchy–Schwarz is taken over the support of h_f only — O — the half on [250, 350] is not
  needed") is **not justified**: `X₂` restricted to side b has no identity of its own. Keep the halves (H1)–(H4) on [250, 350].
- With R-2, (H3) uses the full `g = (κ√χ₂ + q)w_b + √χ₂w_b′` and (H3), (H4) the weight `w_b` (l.73–79 there say `WsS`).

## 6. Final report
1. Export L2b (new dir `s1spec/step3nl_v4c_d1export_L2b/`): F3 = 5663.1530503167 (512 cells) vs Ytilde_O 8036.307, room x1.4191 [cert];
   the other 66 fields are identical (asserted); the replay passes all level-2 targets (unchanged values). sha eba872f0.
2. Lean: NumD1L2* regenerated (Yz2 + Kg·gZ2², with wBz/wB1z/gZ2); PW2Spec gets wB/wB1, and halfY3/halfU use them. 7 files compile rc=0, axioms std.
   fc_l2_L2b 285/0; numerics_table --strict 148 OK / 0 FAIL.
3. Owed (not done here): the link "true side-b coefficient ≤ Yz2" (needs WsS ≤ 8.0014218296859, WsO − WsS ≤ 6.8055271469067; FC-H float
   check only) in fork C2/unit M; pin the export; text R-3; R-1 CrossSpec2 (other agent).
