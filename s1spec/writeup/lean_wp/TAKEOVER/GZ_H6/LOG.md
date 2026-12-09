# GZ-H6 log (Dec 9, 2026)

- Read Z0_REVIEW.md (sha in out/gz_h6.json args), z0_h6_replay.py / z0_h6_proposal.py (copied to scratch, run there, not modified).
- Lean read-only (repo /mnt/c/Users/micahw/hairclip, HEAD 2e66bc2 + uncommitted re-tune): Defs2Families, H6/{Defs,Arc,Numbers,EndFace},
  HandOff, Defs2Far, LemmaU/{Closure,Weight,WindowSob,Spec}, Glue/{Zone3CoverLate,RegOpenZone3}. 35 literal strings asserted by regex,
  per-file sha256 recorded (out/gz_h6.json args.lean).
- Pinned inputs asserted against FINAL_manifest_v39 (72bf1de5): zone3_interface, h3_arb, h2f_result_arb, t9_cone_v33, t9_far_v32,
  t9_lemmaO_far, h4far_v38, notes_v38, constants_b1, audit_h4/h4_true. Re-tune cert (unpinned) checked against its own SHA256SUMS.
- Wrote ri.py (exact outward rational intervals, Lean-shaped transcendental bounds) and gz_h6.py (two backends, same formulas).
- Run 1 failed on an internal assertion (own-region half-width of far F assumed >= 112; true 110.4 at A(637)) -> fixed by using the
  computed half-width. Then YSTAR 637 -> 640 (lower-side margin was only 0.14 lambda_1; now 3.13, far-490 piece 117.5 <= 120).
- Literal rule: arb value may be above a literal only by 1e-15 rel (binary representation of decimal literals); RI is the binding
  exact check. cone_slope = sS literal by definition: no @cert tag.
- argv[1] (outdir) moved to out/runN/args_run.json so that two runs are byte-identical.
- Final: out/run1, out/run2 -> gz_h6.json and stdout byte-identical (cmp). 78 checks, all ok. maxrss 40 MB, 4.4 s, nice 19.
- mk_table.py: out/LITERAL_TABLE.{json,md}; all 24 @cert tags read back with numerics_table.read_raw and compared exactly.
- Nothing outside GZ_H6/ written (Z0 scripts were run from a scratch copy).
