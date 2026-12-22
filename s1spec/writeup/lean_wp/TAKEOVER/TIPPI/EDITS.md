# TIPPI text correction (Dec 21, 2026): edits

Text only. No Lean edits, no commits. Pre-edit copy of the paper: scratchpad `hairclip_before.tex`; use `git diff` for exact diffs.

## STATUS_TAKEOVER.md
- Before: title line, then "Current status ... `hairclip_blowup` ... proves".
- After: dated correction block under the title (tip 0 vs pi, `hairclip_blowupPi` and its exact premises, per-file compiled only, C^3/C^4
  recertification in progress, PREMISE_AUDIT superseded for Cert4); "proves" line marked superseded for the clip; one parenthetical in the
  HairclipMain section pointing to Cert1L-3L / Cert4Pi.
- Not changed: the long historical sections (§1-§8), which still say `hairclip_blowup`; the top block says to read them as `hairclip_blowupPi`.

## paper/hairclip.tex (compiled 20 pp, 3 passes, MiKTeX; 0 errors, 0 undefined refs/cites)
- Abstract and proof summary: theorem `hairclip_blowupPi`, records `Cert1L/Cert2L/Cert3L/Cert4Pi`, S, f3, TipEncl, IsF3Def. Old sentence "some fields are
  analytic, not yet proved (HJWCert, W57, F3Reg, 24 fields)" -> they are proved and replaced by HJWCertN, FluxShellNum, IsF3Def, NumUCanonOL; added "the
  certificate set is not complete" (C^3 literals being recertified for C^4).
- Section 1: main result now `hairclip_blowupPi` (`HairclipMainPi.lean`, `StatementL/StatementPi.lean`); new paragraph "Correction (Dec 21, 2026)" (tip 0 vs pi,
  old theorems say nothing about the clip, Pi version per-file compiled, unreviewed).
- Theorem 1.1: hypotheses now S, f3, TipEncl, IsF3Def, D := slowData6F S slowLAMT f3, Cert1L, Cert2L, Cert3L, Cert4_Step4HandoffPi; states tip parameter pi and theta
  decreasing on the x>0 arm (theta_end = 0). Conclusion unchanged (token-identical in Lean).
- Remark: no `_exists` form for Pi; existence of S, f3 is a hypothesis.
- Figure, C-1 subsection, "(Lean parts)" sentences, deductive-spine item, audit-table rows: renamed to Pi versions; H6 transported 0 -> pi by `H6.zero_to_pi`.
- Trust list: Cert1L (IsF3Def replaces F3Reg, f3Reg proved from it; remaining hand step: CAPD profile C^4 near [0,32-sigma_tip]); Cert2L (HJWCertN: four fixed-number shell
  facts, q*=256; `hjwCert_of_N` proved; the wrong "Sturm comparison / psi'" content line removed, qcut-off trusted in Python); Cert3L (FluxShellNum with W57 proved;
  NumUCanonOL with the 24 [L] fields proved); Cert4Pi (tip pi).
- New paragraphs: "Certificate set not complete" (73/210 literals below the C^4 rerun bounds, ~600-value sampling is not proof) and "Added checks and what is owed" (C1_AUDIT F-2 and F-3
  certified; F-4 clam.py rerun on widened P_hull owed; F-5 P2 Steps 2-6 hand estimates not independently re-derived; Cert4Pi on the real curve is a hand argument plus a float test).
- Left as is: line about the reachability audit (was run on hairclip_blowup; now says so), the historical C^3-vs-C^4 numbers elsewhere.

## TAKEOVER/PREMISE_AUDIT/AUDIT.md
- Dated correction note added at the top; rest untouched.
