# R_CERTLH: adversarial review of CERTL and HJWN (Dec 17, 2026, Opus, read-only)

Scope: repo HEAD 1089a00 plus the untracked files named below. The review edited no file. It compiled one scratch file,
`Main/RCertPrint.lean`, once (rc=0, log `rcert.log`) and then deleted its source, `.olean` and `.ilean`.
Python rechecks are `leaf.py` and `w57.py` (mpmath, 40–50 digits), both in this directory.

## Verdict: SOUND WITH FIXES (none blocking)

No proved statement is weaker than the field it replaces, nothing is false, and there is no circularity. The fixes
are records and build hygiene only.

## (a) The replaced fields are matched exactly
- **QLinkC leaves.** The 25 removed fields are listed at `PUQLinkC.lean:39-47, 171-219`. Each `qleaf_*` statement in
  `PUQLinkLeaf.lean:54-206` is token-identical to its field at `Q := QHair`. Fa_0_* uses `QHLink.lean:688,691`, which
  is committed. Lean checks this exactly: `QLinkL.toQLinkC` (`PUQLinkL.lean:180-262`) is a structure instance at
  type `QLinkC QHair`. Count: 23 new theorems plus 2 pre-existing = 25.
- **W57.** The field is `FluxShellNumW.W57 : ∀ x ∈ Icc xOR0 xOR1, wW x ≤ FWL.W57` (`Window.lean:71`).
  `W57.wW_le_W57` (`W57Final.lean:110`) proves `57 ≤ x → wW x ≤ 1.3403048e-18`, which is stronger since it holds for
  every x ≥ 57. `wW_le_FWL_W57` (`W57Ctor.lean:20`) matches the field. The proof route is ψ on [0,30.25] from
  `wW_eq`, then a lower bound on [30.25,38.25], then monotonicity of ψ−φ on [38.25,57], then `Real.exp_bound`. There
  is no sampling.
- **HJW.** `hjwCert_of_N : HJWCertN → HJW.HJWCert` (`Assemble.lean:236`) targets the committed `HJWCert`
  (`HJW/Defs.lean:138`) unchanged. `cellUQ.toHJWCell = cellU` and `cellTQ.toHJWCell = cellT` hold by `rfl`, as
  re-checked in the scratch file.

## (b) QLinkL and NumUCanonOL
A script-parsed field diff gives QLinkC 98 fields and QLinkL 73. Exactly the 25 fields are removed, no field is
added, and every kept field has an identical type. `NumUCanonOL` (`PUQLinkL.lean:265`) has the same shape as
`NumUCanonOC` (`PUQLinkC.lean:325`). `numUCanonOC_of_L` is genuine, and all other fields pass through as `h.*`.

## (c) hairclip_blowupL
The conclusion text is identical to `hairclip_blowup` (`HairclipMain.lean:61-74`; the only diff is `:= by` versus
`:=`). The hypotheses are `Cert1_ShrinkerS1` and `Cert4_Step4Handoff`, which are unchanged, plus `Cert2L` and
`Cert3L`.
- `Cert2L` is Cert2 with `hHJW : HJWCertN`. The other four fields are identical (`Statement.lean:58-68` against
  `StatementL.lean:32-38`).
- `Cert3L` is Cert3 with `hSW : FluxShellNum` and `hNumU : NumUCanonOL`. The other eight fields are identical
  (`Statement.lean:72-92`).

So the certificate content is a strict subset. Both `toCert*` conversions are genuine.

## (d) HJWCertN against the certified computation (`bb.py`, `hjw_stage.py`, `hjw_export.json`)
- **The fields are fixed numbers.** The four fields are statements about the fixed functions `hPart` and `hH`
  (identical to HJWCert's own, `hPart_eq` is `rfl`). They quantify over a compact set: 0≤α≤aup, Lyap=hi,
  rad2≤q*²hi, x≥0. No trajectory is involved.
- **The shell matches.** `bb.py` parametrises the shell by A=s cw ct, B=s cw st/√ε, V0=s sw cI/√μ,
  V2=s sw sI/√(μεI), giving Lyap=s², which matches `Cells/Defs.lean:64`. It sets D4=s q cu/√ε and V4=s q su/√(μεI),
  giving rad2=s²q². The angles in [0,1] cover the nonnegative orthant, which is `x.Nonneg`. The α interval is
  [fd(0), fu(aup)], and both Lean literals are ≤ their doubles.
- **The s_hi direction is right.** `_s_pts` gives s_hi = fu(√Ly_hi(double)) ≥ √hi(Lean literal). In drop-L mode the
  rate bound uses only H/s_hi² and NEG/s_hi². Lean's `hPart_xsmul` (l≤1: hPart(l x) ≤ l²·hPart(x)) and
  `hH_xsmul` transfer the bound from s_hi down to √hi. Both the box bound and the radial test therefore follow from
  what bb certifies at s_hi. The tail cell is a Ly range [L*, 1.01 L*]; LT = 1.01 L* uses the same s_hi.
- **The radial test matches `find_qstar`.** `find_qstar` evaluates the whole box [0,1]⁴×{q*} at the cell's α
  interval with POS = H (L·0 in DROPL, `rhs_iv.py:308,362`). Its factor is 0.999·(1−δ)(1−θ)(1−1e-12)/2. The Lean
  field uses (1−δ)(1−θ)/2, which is weaker, so it is safe.
- **q*=256 is what the certificate used.** It is `rowU['qstar']` for the march cell and `tr['qstar']` for the tail,
  with δ_t=0.2 as the first grid value. `hjw_stage.py:80` asserts a single tail call. The tail call also ran with
  θ=0.05 and DROPL (`closure.py:221,233`).
- **qcut and the Lean radial lemma: same lemma, no circle.** `bb.qcut` uses "POS(r)/r² nonincreasing and
  POS(r_cut) ≤ rf·r_cut²/2 ⟹ tot(r) ≤ tot(r_cut)" per box. This is exactly `hH_rad` (ν⁸H(y) ≤ H(radSmul ν⁴ y),
  ν≤1) together with the NEG radial increment `negTh_radSmul`. The D4 coefficient is ε/2 and the V4 coefficient is
  μεI(1−θ)/2, so it is ≥ rf/2. `hH_rad` is proved without HJWCertN. The python certificate of `HJWBoxBound` relies on
  this lemma inside the B&B, which is a matter of trusting the python, not a logical circle. `hPart_shell` repeats
  the same argument in Lean for q > q*, using the box bound at q* and the radial test.

## (e) Numerical rechecks (mpmath)
- **W(57).** The true value is 1.34030479762775e-18, which gives room 1.770e-9 relative. The Lean certificate chain
  gives W30·Bu³² = 1.3403047984e-18, a final slack of 1.169e-9 relative. This confirms the report's 1.17e-9.
  exp(−ΔL/32) = 0.42324850299784171 ≤ Bu = 0.42324850299784218.
- **[L] fields.** Rooms are relative unless marked absolute.

  | Field | Room |
  |---|---|
  | D28phi28 | 2.37e-6 |
  | phi28 | 8.5e-8 |
  | exp_0p6 | 5.3e-9 |
  | deltaU_0, deltaU_1, deltaU_2 (with c_δU = 1.4634273777e-8) | 4.5e-6, 4.8e-6, 4.0e-6 |
  | U1_84 | 1.38e-9 |
  | U1_c56_60 | 2.8e-9 |
  | U1_c76_84 | 2.6e-9 |
  | U1_c150_159 | 5.6e-10 |
  | U1_c159_16867o100 | 9.7e-10 |
  | pU1_3795 | 3.5e-10 |
  | ell1_lo (lower bound) | 8.1e-9 absolute |

  All hold. The thin rooms are expected for 9-digit literals, and Lean proves each one.

## (f) Hygiene
- The new files contain no sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats or maxRecDepth. The
  only `set_option` is `pp.parens` around `#print` (`HJWN/Defs.lean:98-102`).
- `xu`/`rl` in `Deg.lean:170-184` are plain `macro_rules`.
- Axiom guards are standard in every file that has them. The scratch `#print axioms` gives the standard three for
  toCert2, toCert3, hjwCert_of_N, toQLinkC, numUCanonOC_of_L, fluxShellNumW_of and wW_le_W57.

## Findings
- **F-1 (build, must fix before aggregation).** The oleans for `Main/StatementL.lean` (olean 20:13, source 21:30) and
  `CWFlow/HairclipMainL.lean` (olean 20:16, source 21:30) are stale. The current StatementL adds the HJWN import and
  `Cert2_LinearCoercivityL`, and neither file has been compiled in its current form. The review compiled a verbatim
  copy of the current StatementL body in another namespace, which passed (rc=0). HairclipMainL (heavy) was not
  compiled. Recompile both, preferably via the lake build of the next aggregator.
- **F-2 (records).** HJWN caveat 2 should state precisely that `bb.qcut`'s per-box argument is
  `hH_rad` + `negTh_radSmul` + the box bound at the cut. That makes `HJWBoxBound` certified by python *modulo* a lemma
  Lean proves. The optional qcut-off rerun would remove even that dependence. The same applies to caveat 1:
  `hPart_xsmul` is exactly the transfer from s_hi.
- **F-3 (records).** CERTL's `B_data.pkl`, `tools_gen*.py` and `tools_pre.py`, plus `hjw_stage.py`, `tail_cert.py`
  and its log, are not pinned. This is not needed for soundness, because the Lean proofs and HJWCertN's literals are
  self-contained, but it should be done in the next pin stage.
- **F-4 (wording).** The CERTL REPORT says "relative room is 1.77e-9". That is the true room; the Lean chain's slack
  is 1.17e-9. Both are correct but should be labelled.
- **N-1.** The `#print` commands without `#guard_msgs` in `HJWN/Defs.lean:98-103` produce info messages during the
  build. This is cosmetic and follows the committed `HJW/Defs` pattern.
- **N-2.** The untracked `LemmaU/M2Print.lean`, `LemmaU/WJ/Print.lean` and `Zone3V2/Print.lean` are print-only files.
  Keep them out of the aggregator.
- **N-3.** `Cert1_ShrinkerS1L` (an `abbrev`) is unused, which is harmless.
