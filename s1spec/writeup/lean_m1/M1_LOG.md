# M1 log (resumable)

Repo: /mnt/c/Users/micahw/agents/lean/CWFlow, new files only: CWFlow/Curve/{EndgameScale,EndgameTurn,Endgame,EndgameAll}.lean.
Compile: /home/claude/s1spec/writeup/lean_bridge/tools/raw.sh CWFlow/Curve/X.lean (order: EndgameScale, EndgameTurn, Endgame, EndgameAll).

## 2026-11-24
- 14:35 read CLAUDE.md, SCOPE2 (M1 row, 3.14), author_items Thm 9, continuation_v44 §5, main_v3 Main Thm, Curve/ API.
- Design decisions (vs SCOPE2 M1 row):
  - (i) taken in integrated form (weaker hypothesis); the paper's derivative form is `FrameLaw`, proved to imply it.
  - (iv) taken as `‖p t − p s‖ ≤ C_p (λ s − λ t)`; derivative form `‖p'‖ ≤ C_b λ⁻³` implies it with C_p = C_b/(¼−ā) (`FrameLaw.centre`).
  - (ii) as "∀ δ>0 ∃K, energy ≤ K where λ ≥ δ" (= G bounded on compacts of (0, λ₁]).
  - (v) gets "+ K_far" (Lemma O members have |κ| ≤ 0.3/(50λ₁), not ≤ C/r); r = distance from p(t).
  - added `axis` ((p t).im = 0) to get p⋆ on the axis; added tip-arc location (ρtip) to get "unbounded near p⋆".
  - `0 < t₁` assumed (absolute time, flow from Γ0 at time 0): T5 (IsCDF.curv_sq_le) works on open (0,b); paper t₁ ≈ 4.6.
  - sup|κ| stated existentially (∃θ), not with ⨆ (junk value for unbounded sets).
- Found while checking Thm 9(b): statement says length ≤ 20.6 λ and sup|κ| ≥ 0.33/λ, but 6.782/20.6 = 0.3292 < 0.33; the proof's 20.53 is needed. Lean uses ℓ = 20.53.
- 14:50 wrote M1_STATEMENT.md and the 4 files (uncompiled). Kit run still going (no check.log): waiting to compile.
- 14:52 free commit 6.6 GB > 4 GB: compiled the two Mathlib-level files with tools/rawsafe.sh (= raw.sh with watchdog at 2500 MB):
  EndgameScale.lean rc=0 (3rd try; fixes: `fun_pow`, `congr_deriv` instead of `convert` (instance goal), `lam x ≠ 0` for field_simp), 25 s, lowest commit 3.26 GB.
  EndgameTurn.lean rc=0 (1st try), 30 s.
- Endgame.lean imports MaxShift (IsFlow closure, ~10 GB): waiting for the kit run (check.log) before compiling.
- 15:07 kit run finished (check.log exists). 15:08 first compile of Endgame.lean killed by my watchdog (commit < 1500 MB, lowest 499 MB): at the same time Micah's own `lake build CWFlow.AK.FibW CWFlow.AK.SprayCoef` (started 15:04, two lean.exe ~3 GB each) was running in the repo. Not competing: waiting until no lean/lake process for 2 min, then compile.
- 15:17 rawsafe at 1500 MB killed again after 10 s with no other Lean process (the import closure alone exceeds the ~6 GB free commit). Switching to the authorized lean_bridge/tools/raw.sh (watchdog 60 MB), as used for all Curve/ files on Nov 23.
- 15:20 Endgame.lean try 3 (raw.sh): one real error (add_le_add_right argument order) + the 4 expected guard failures (sorryAx from the error). Try 4: rc=0, all 8 #guard_msgs axiom checks pass ([propext, Classical.choice, Quot.sound]), 45 s, lowest commit 334 MB.
- EndgameAll.lean rc=0 (40 s). Final logs raw_{EndgameScale,EndgameTurn,Endgame,EndgameAll}.log; failed attempts in attempts/.
- Snapshot snap_1/ (SHA256SUMS). Text search: no sorry/axiom/native_decide/implemented_by/maxHeartbeats in Endgame*.lean. Files untracked in git (not committed).
- M1 DONE. Report: M1_REPORT.md.

## 2026-11-24, round 2 (review fixes, `lean_m1_review/REVIEW_M1.md`)
- 16:40 read review; live files = snap_1 hashes (checked). Kit kit4bv5_win1 finished (check.log 16:41:56, "all stages finished", 159/0/1, no python process).
- Edits (only Endgame{Scale,Turn,,All}.lean; EndgameAll unchanged): F-1 frame time `Tf` (frame on `frameDom t₁ Tf`, `Tf_le : Tf ≤ Tmax`, `frame_end : Tf = Tmax ∨ λ not bounded below`), `T_f = Tmax` proved (new `curv_bdd_of_isFlow` + tip arc); new `scale_upper_of_small`; F-2 `b − a ≤ 2π` in `tip`, new `integral_le_bendingEnergy`, `tip_energy` now also bounds `bendingEnergy`, new conclusion `energy_tendsto`; F-4 `ā ≤ 1e-6`; F-5 `endgame_hairclip` fixes `ρtip = 13.2` and concludes `2.24/λ`.
- 16:41-16:50 waited: Micah's concurrent lake builds (lean/lake running, free commit ~1.0 GB). Compiled only after 2 idle checks with free commit 5.7 GB.
- EndgameScale: try1 killed by my 2500 MB watchdog (lowest 2427 MB, no error), try2 (watchdog 1500 MB) rc=0, 25 s. EndgameTurn rc=0 first try. Endgame (raw.sh): try1 one parse error (stray `}` closing the conclusion record early; all else elaborated), try2 rc=0, 50 s, lowest commit 523 MB, all 12 #guard_msgs pass. EndgameAll rc=0. F-3: every log in attempts_v2/ and raw_*_v2.log ends with the sha256 of the source compiled.
- Snapshot snap_2/ (SHA256SUMS). Text search: no sorry/axiom/native_decide/implemented_by/maxHeartbeats/unsafe/opaque/admit. Not committed. `git status` also shows modified CWFlow/AK/* files: not mine (Micah's concurrent work; I touched only Endgame*.lean).
- M1_STATEMENT.md regenerated verbatim from snap_2 (v1 kept as M1_STATEMENT_v1.md). Report: M1_REPORT_v2.md.
