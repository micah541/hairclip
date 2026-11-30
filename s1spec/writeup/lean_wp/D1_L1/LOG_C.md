# LOG_C (fork C: localised L4)
2026-11-27T10:23:18-08:00 start
## Compiles (all via tools/compile.sh, lq.sh 4000; last runs rc=0, sha start = end = current)
- SAD1/PW1L4Gen.lean  runs C1-C3 rc=1 (deriv congr Pi-forms, CS equalities); C4 rc=0 sha fc9c5282 (ii_sm, cs_ii, l4_gen, alloc3)
- SAD1/PW1L4Defs.lean runs C1-C2 rc=1 (abs/pi rewrite, set-before-unfold, nlinarith timeout -> linarith); C3 rc=0 sha 3e18c2c7
- SAD1/PW1L4.lean     runs C1-C3 rc=1 (names abs_add_le/le_or_gt, Pi-forms); C4 rc=0 sha 5ceec5c6 (pieces, foot1, foot2)
- SAD1/PW1L4Main.lean runs C1 rc=1 (import ExponentialBounds, field_simp); C2 rc=0; C3 rc=0 sha 26279771 (int_lint fix)
Checks: int_lint 0, int_plus_lint 0 (4 files), token scan 0, heavy=[] (2947 MB), numerics_table --strict SAD1 81 OK/0 FAIL
(no @cert tags added: literals are NumD1/Asm1 literals, the parent's muo double, HF field literal). No lean.exe left.
## Finding C-1 (chain): weights_t2.py adds the outer-foot base half Z1/2·μo·W² only on O; it is needed on all of P2,
incl. [250,350] (weight χ2). With O data there the coefficient would reach ≈941.6 > Ỹ_O; Lean uses SEGMENT data on
side b of [250,350] (box_seg) + the half, dominated termwise by the NumZone field (rooms ×1.8..×2.65).
## Exact values (tools/c_check.py, out/c_check.json; d9 ln2 for 1/ln2 parts)
L4YC - chain = 0 (17.390221144431862; total with dC.YC2 87.3364846419557 vs Ya room 3.0e-13), L4YS = chain
(total 107.89867354502 vs Y1 room 1.5e-12), L4YO 665.1587970 (chain 665.1589833: Lean muo = given double; lower),
footw: cf·WC1/2 = 1.94065655526992 ≤ footw1 room 2.0e-13; ofoot1 = 1.290515730239e-12; mix ha room 3.0e-13, hb ×2.8.
## DONE (fork C)
