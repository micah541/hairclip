# Archive Index (Milestone M5a)

Archived on 2026-12-01 from `C:\agy\hairclip-main\` into `C:\agy\hairclip-main\archive\` preserving original relative paths.

## Selection & Safety Criteria
Every archived item was verified **unpinned and unreferenced** before moving:
- **0** `@cert` tag targets in `lean/` (checked 59 unique target files across 1,044 tags / 1,057 rows).
- **0** references in `certificates/MANIFEST_addendum.json`, `FINAL_manifest_v39.json`, `FINAL_manifest_v38.json`, `FINAL_manifest_v33.json`, `out/FINAL_manifest.json`, or `constants_v4.json` (`step3nl_v4` and `step3nl_v4c`).
- **0** references in `certificates/**/*.py`.
- All 31 pinned/`@cert`/script-imported directories, all authoritative active directories (`fix27_texts_v44/`, `fix8_flux2_impl/`, `step4_proof_v3/`, `main/`, `review_pack/`, `lean_plan/`, `lean_bridge/`, `lean_m1*`, `lean_wp/`), the 3 `s1spec/kit_*.zip` archives, `lean/`, `certificates/`, and all root files remain untouched in place.

### Note on `s1spec/writeup/lemmaO/`
- `s1spec/writeup/lemmaO/` was **NOT** archived because pre-move manifest verification found that `s1spec/step4/p2/out/FINAL_manifest.json` (stage `"Lemma O H6 (t9_h6.py)"`) SHA-256-pins `../writeup/lemmaO/lemmaO_v3_consts.json` (`b00318e23070730898bbfe6634c45e6bfff16d5c1d1e1fd10207ffe9a392e6dc`) and `s1spec/step4/p2/t9_h6.py` reads it directly.

---

## Summary Totals
- **Directories moved**: 55
- **Root files moved** (under `s1spec/writeup/`): 54
- **Total files inside `archive/`** (excluding this index): 4,864 files (107.97 MiB)

---

## Archived Items

### 1. Pre-CAPD / Superseded Top-Level & `s1spec/` Directories (3 dirs, 669 files)
| Original Path | Reason Superseded | Files |
|---|---|---:|
| `s1/` | Pre-CAPD prototype superseded by `s1_cap/` and `s1_tight/` | 17 |
| `s1spec/apr/` | Superseded a-priori scripts | 17 |
| `s1spec/step3nl_v4b/` | Superseded by `s1spec/step3nl_v4c/` | 635 |

### 2. Kit Run & Build Directories (`s1spec/kit*` — all 23 directories, 120 files)
*(Note: the 3 source archives `s1spec/kit_step3_v5.zip`, `s1spec/kit_step4a_v3.zip`, `s1spec/kit_step4b_v5.zip` remain at `s1spec/`.)*
- `s1spec/kit3v3_run_wsl1/` (2), `s1spec/kit3v4_run_win1/` (6), `s1spec/kit3v4_run_wsl1/` (1), `s1spec/kit3v4_run_wsl2/` (3), `s1spec/kit3v4_run_wsl3/` (3), `s1spec/kit3v4_run_wsl4/` (4), `s1spec/kit3v4_run_wsl5/` (4), `s1spec/kit3v5_run_win1/` (3), `s1spec/kit3v5_run_wsl1/` (5)
- `s1spec/kit4b_run_wsl1/` (3), `s1spec/kit4b_v3_run/` (3), `s1spec/kit4bv4_run_win1/` (8), `s1spec/kit4bv4_run_wsl1/` (3), `s1spec/kit4bv5_test_wsl1/` (5)
- `s1spec/kit_common_v4/` (1), `s1spec/kit_step3_v3_build/` (6), `s1spec/kit_step3_v4_build/` (6), `s1spec/kit_step3_v5_build/` (4), `s1spec/kit_step4b_build/` (11), `s1spec/kit_step4b_v3_build/` (13), `s1spec/kit_step4b_v4_build/` (24), `s1spec/kit_step4b_v5_build/` (4), `s1spec/kit_v5_build/` (5)

### 3. Superseded `s1spec/writeup/` Draft Directories (8 dirs, 675 files)
- `s1spec/writeup/lemmaS_v32/` (38) — superseded by `lemmaS/` and `fix27_texts_v44/lemmaS_A_v44.tex`
- `s1spec/writeup/paper_v1/` (13) — early draft superseded by `v44` texts and `paper/`
- `s1spec/writeup/step3_amend_v32/` (12), `s1spec/writeup/step3_gap_v32/` (582), `s1spec/writeup/step3_proof/` (4), `s1spec/writeup/step3_proof_v32/` (3) — superseded by `v44` Step 3 texts
- `s1spec/writeup/step4_proof/` (9), `s1spec/writeup/step4_proof_v2/` (14) — superseded by `s1spec/writeup/step4_proof_v3/`

### 4. Superseded `s1spec/writeup/` Root Logs, Page Renders, and `step3_*` Drafts (54 files)
- Build logs (11): `b1.log`, `b2.log`, `b7.log`, `bff.log`, `build.log`, `build4.log`, `build4a.log`, `build5.log`, `build5a.log`, `build6.log`, `build6a.log`
- Page preview PNGs (25): `pg-1.png`–`pg-6.png`, `pg4-1.png`–`pg4-6.png`, `pg5-5.png`–`pg5-7.png`, `pg6-1.png`–`pg6-5.png`, `pg7-1.png`–`pg7-4.png`, `pg8-7.png`
- Early Step 3 `.tex`/`.pdf`/`.log` drafts (18): `step3_blueprint.{log,pdf,tex}`, `step3_farfield.{log,pdf,tex}`, `step3_linear_certificate.{log,pdf,tex}`, `step3_nonlinear_plan.{log,pdf,tex}`, `step3_slowmanifold2.{log,pdf,tex}`, `step3_slowmode_cert.{log,pdf,tex}`
*(Note: `step2_proof.*` and `step3_*.out` / `spectrum_region.png` were left untouched.)*

### 5. Unpinned Superseded `s1spec/writeup/lemmaU/bulk/` Directories (21 dirs, 3,346 files)
- `fix4_r3/` (716), `fix5/` (123), `fix6_v36/` (1017), `fix9_review/` (6), `fix11_review/` (18)
- `fix16_texts_v38/` (47), `fix17_texts_v39/` (55), `fix18_final_review/` (2), `fix19_texts_v40/` (58), `fix20_delta_check/` (1)
- `fix21_texts_v41/` (59), `fix22_texts_v42/` (65), `fix23_delta_check/` (1), `fix24_texts_v43/` (61), `fix25_check_v43/` (1), `fix26_latex_v43/` (36)
- `t2_A/` (485), `t2_A_v33/` (548), `t3_proof/` (5), `t7_assembly/` (31), `t8_review/` (4)
*(All 12 pinned/referenced `bulk/` directories plus `fix27_texts_v44/` and `fix8_flux2_impl/` remain in place.)*
