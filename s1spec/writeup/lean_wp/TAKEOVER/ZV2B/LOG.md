# ZV2B log: Zone III statement round v2b + unit Z4a

- 2026-12-09 10:13:28 start. Pre copies of all 7 Zone3V2 files in pre/, hashes PRE_SHA256.txt.
- z4a_pre.py (exact Fractions): all 6 end-point checks pass (AX300 room 3.0e-5 rel, AXcone via increment 3.9e-5, AX490 1.9e-4, AX640 4.7e-4, AX700 4.0e-4). q certs n(T) for T=300,380,490,640,700 at k=7; AM-GM lambda 3483/1000.
- Statements.lean: frameChange (F-A1 `0 ≤ n`, F-A2 ContDiffOn + derivWithin/iteratedDerivWithin on gc; StrictMonoOn kept), Z5 split into h6GeomCone_v2_statement / h6GeomFar_v2_statement (G-2: no Horizon/abar; far part has `(hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)`), b4Open_v2 per G-3 (PathData at σ, λ>0/FrameLaw/MemReg on [σ,ρ]) without abar lines, with hfar. Compiled rc=0.
- Assemble.lean: memB4_closure_v2 takes hZ5c, hZ5f; ha/habar removed; hfar added (to far part only). horizon_of_frameLaw' kept (unused). rc=0.
- New AxisAngle.lean (Z4a). First compile: 2 errors (add_le_add_left argument order; le_or_lt renamed le_or_gt) -> fixed. rc=0.
- Print.lean: new statement names, AxisAngle checks. Final in-order rebuild of all 8 files rc=0 (final_*.log). POST_SHA256.txt, post/ copies.
