# WP-2 log (Lemma O level 1: E1_statement) — resumable
Repo /mnt/c/Users/micahw/agents/lean/CWFlow, new files only in CWFlow/Hairclip/LemmaO/. No commits.
Compile: tools/c.sh <Stem> (lint + lq.sh 4000, log logs/compile_<Stem>.log with sha256).

## 2026-11-24
- Read PLAN (R1-R6, M2, WP-2), WP1_REPORT, Defs/OStatement/Coef/Smoothstep/OneD, lemmaO.tex l.82-104.
- Plan of files: CutoffEnergy.lean (reusable d/dt of ∫φ u², FIRST), Partials.lean (fderivWithin partials on a
  closed rectangle: smoothness, iteratedDerivWithin = iterate, mixed partials commute), Annulus.lean (CS on the
  cutoff annulus), E1.lean (proof of E1_statement).
- CutoffEnergy.lean compiled rc=0, axioms clean (sha 2c7e17eb...): cutoffEnergy_continuousOn, cutoffEnergy_hasDerivAt,
  cutoffEnergy_le. STATEMENTS FROZEN (WP-3 may import). Hypotheses: a ≤ b, φ ContinuousOn [a,b], u v ContinuousOn
  [0,t₁]×[a,b], ∀ s ∈ (0,t₁), ∀ x ∈ [a,b], HasDerivAt (u(·,x)) (v(s,x)) s.
- Partials.lean compiled rc=0 (pdx/pdt, smoothness, iteratedDerivWithin = iterate, pdt_pdx commute). Reusable by WP-3.
- Annulus.lean compiled rc=0.
- E1Core.lean compiled rc=0 after splitting (monolithic v1 hit 200k heartbeats; backup tools/E1Core_v1_monolithic.lean.txt).
- E1.lean compiled rc=0: E1_holds : E1_statement, axioms [propext, Classical.choice, Quot.sound] (#guard_msgs).
- Final sequential compile of all 5 files rc=0 (logs/compile_*.log with sha256). OStatement/Defs hashes = WP-1 snapshot.
- Snapshot snapshot/ + SHA256SUMS; WP2_REPORT.md written. DONE. Nothing committed.
