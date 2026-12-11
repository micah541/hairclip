# SPECP report (Dec 10): u_export Spec patch applied to LemmaU/Spec.lean

## Edit
- File: lean/CWFlow/Hairclip/LemmaU/Spec.lean (hairclip repo, uncommitted; HEAD 8043db9).
- pre sha256 92b1d7c393a0d7f2936c82460df3b7ff94b15efb37136ebe142baa36dfa5231c (= HEAD blob 11f7fdb0; copy Spec_pre_specp.lean)
- post sha256 aeded4f60d1cf777aeb4dea42ce145c6e4b2a5a0e4efea771c6dbb18ee2f0823 (Spec_applied.diff)
- The patch was applied verbatim with git apply: rampN2 = (8.289e-5, 0.1016, 1.35806, 25350); new def Z1R = 0.508289; new def GhatU; zoneIIIBox_input |fD| <= 0.42016, |v| <= 0.014306 (|f| <= 0.10032 unchanged). The values match u_export.json zone3_pad exactly.

## Consumer analysis
- zoneIIIBox_input / rampNorms_input: only passed through by name as premises (Glue/A3Improve, A4Wire, EndgameCanon5 ZoneIIIData, Zone3V2/LOB3, LOMain). No proof unfolds them and nothing produces them (D5a open). The larger pad makes these premises weaker, i.e. easier to discharge. The open targets uCrude/uFine that take UInputs become correspondingly stronger, which is the intended design (U_GATE/u_export closes at the padded values).
- rampN2: no use outside Spec.
- Z1R, GhatU: new names with no code users, so no clash. Elsewhere they appear only in comments and @cert tags. QOuterDelta OuterPad and NumUOuter.outerPad already carry the padded values.
- Lemma N (LemmaNCanon nIIIneed) uses SA.N2supR2, not Spec.rampN2, so it is unaffected. Closure, B3bcStrict and A3Seg contain no old box or rampN2 literal.
- The old literals 0.41974, 0.014291 and 0.50787 survive only in QOuterConsumer.z1_abs_le_head, a standalone lemma with explicit hypotheses that is still true. The other grep hits are unrelated digits in EIS and NumUHairSweeps.

## Compile
- 138 modules (Spec plus all transitive dependants, tracked and untracked, topological order: order.txt, tools/topo_deps.py). Each was compiled with lq_hc.sh one at a time.
- Result: 138/138 rc=0, none killed. The output contains no errors and no sorry; only linter warnings. #guard_msgs failures would have been errors, and there were none (469 guard lines across these files).
