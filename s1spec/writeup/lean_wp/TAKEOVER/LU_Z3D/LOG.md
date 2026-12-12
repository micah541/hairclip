# LU_Z3D: producer of `Glue.ZoneIIIData` (Dec 12 2026) — log

## 0. Unit plan (sizes = Lean lines, estimates)
Fields of `ZoneIIIData (bsCanon …) σ` (`Glue/EndgameCanon5.lean:60`): seg3, box_out, boxIII, ramp, intIII.

| unit | content | size | status |
|---|---|---|---|
| Z3D-0 | gate G1: exact (Fraction) Lean-shaped arithmetic of the reductions below; gate G2: route check of the open fields at the CURRENT repo literals (padded Spec box/rampN2, devC/devF = D5A R1, nIIIneed from N2supR2) from the D5A arb outputs | py ~150 | this session |
| Z3D-1 `Z3D/Z1Ident.lean` | `|sDer 1 (vA τ) (log y)| ≤ |fD τ y| + p|U(α,y)|` for `y ∈ [14, Ymax τ]`, **no smoothness premise** (case split on differentiability; non-differentiable ⇒ deriv = 0) | 60–100 | this session |
| Z3D-2 `Z3D/Seg.lean` | `seg3` from `boxIII` (+ Lemma dU inputs, λ ≤ λ₁): zone-III part of `box_seg` | 80–120 | this session |
| Z3D-3 `Z3D/BoxOut.lean` | `box_out` from member B3U(b,c) (λy < 253λ₁) + a **new smaller open premise** `boxOutIII`: `|f| ≤ 2/5, |fD| ≤ 9/10` on `y ∈ [350,700]`, `λy ≥ 253λ₁` (700-box b0 0.2276, b1 0.5423 gives ×1.76/×1.66) | 80–140 | this session |
| Z3D-4 `Z3D/Reduce.lean` | `ZoneIIICore` (boxIII, boxOutIII, ramp, intIII) and `zoneIIIData_bsCanon_of_core` (hZ-shaped: ∀ τm P, ModPath → … → ZoneIIIData) | 100–200 | this session |
| U2 member selection (4 members incl. far 650.25 centre) | D5A U2 | 400–800 | open |
| U3 deviations at members (memberDev_cone'/far') | D5A U3 | 150–300 | open |
| U4 t₁ slope ψ₀ (H3 windows + chained far) | D5A U4 | 400–700 | open |
| U5 cyl→ray pointwise b0/b1/bz → `boxIII` (room b0 only 1.7e-5 rel at R1!), 700-box → `boxOutIII` | D5A U5 | 800–1400 | open |
| U6 piece L² (A_P + ‖B‖_{L²(W)})² | D5A U6 | 800–1300 | open |
| U7 `intIII` by R6 (room ×1.33/×1.31/×1.084) | D5A U7 | 300–600 | open |
| U8 `ramp` k ≤ 2 whole pieces; k = 3 frame jets order 4 + time change (room N²₃ only 2.3e-5 rel at R1, minus 3.1e-6 horizon) | D5A U8 | 600–1000 | open |
| U9 Lemma R | D5A U9 | 1.5–3k | open |
| U0b exact rational replay of U5–U8 numerics (Lean-shaped tan/atan/log/pow bounds) | py 300–500 | open, **required before U5–U8 proofs** |

Order this session: Z3D-0 → Z3D-1 → Z3D-2 → Z3D-3 → Z3D-4.

## 1. Gate (Z3D-0), Dec 12
- `gate/z3d_gate.py` → `gate/out/z3d_gate.json`, `out/z3d_gate.log`. Python -I, nice 19, <50 MB, <1 s.
- **G1 (exact Fraction, every Lean literal of Box.lean): 21/21 PASS.** Thinnest: `p·U700 ≤ 0.1651` path, Z1 of boxOutIII `0.9 + 0.1651 ≤ 1.166` (×1.095); `350 ≤ 1.202³²` (×1.03).
- **G2 (route rooms of the open fields at the CURRENT repo literals; arb values from D5A gate outputs, NOT an exact Lean-shaped replay): 12/12 PASS**, but thin:
  - boxIII b0 room **1.74e-5** rel (0.10032 is unchanged by the u_export pad), b1 7.7e-4, bz 8.3e-4 (route R1 = repo devC/devF, chain 1/4-cell scan);
  - ramp N²₀..₂ 5.5e-4 / 7.2e-4 / 7.1e-4; **N²₃ 2.3e-5** (and needs Lemma R; horizon costs 3.1e-6);
  - boxOutIII (new literals 2/5, 9/10) vs chain 700-box: ×1.76 / ×1.66 (route R0);
  - intIII via R6: ×1.335 / ×1.309 / ×1.084.
  - Consequence: U5 (boxIII b0) and U8 (N²₃) need Lean bounds within ~1e-5 relative of the chain formulas; an exact Lean-shaped replay (U0b) is required before those proofs.

## 2. Lean, Dec 12
- `Z3D/Box.lean` (rc=0, 95 s, no messages, 3 guards std): `z1A_abs_le` (no smoothness premise), `seg3_of_boxIII`,
  `boxOutIII_input` (def), `abs_Uprof_le700`, `boxOut_pt`, `boxOut_of_parts`.
- `Z3D/Reduce.lean` (rc=0, 30 s, no messages, 3 guards std): `ZoneIIICore`, `zoneIIIData_of_core`,
  `zoneIIIData_bsCanon_of_core`, `endgame_handOff₇` (= `endgame_handOff₆` with `hZ` → `hZc : … → ZoneIIICore`;
  signature generated from EndgameCanon6 text, only the hZ block replaced).
- Both compiled one at a time via lq_hc.sh. No edits to tracked files.

## 3. Status at hand-back (Dec 12)
- Fields DONE as theorems from smaller inputs: `seg3` (from boxIII), `box_out` (from B3U(b,c) + new `boxOutIII_input`).
- `endgame_handOff₇` (Z3D/Reduce.lean): `hZ` replaced by `hZc : … → Z3D.ZoneIIICore` (boxIII, boxOutIII, ramp, intIII); no new premise.
- OPEN: boxIII, boxOutIII, ramp, intIII (D5A U2–U9 + U0b). Recommended next: U0b exact replay first (decides whether
  b0 (room 1.7e-5) and N²₃ (2.3e-5) need a pad + Lemma U consumer recheck), then U2–U4, U9, U5–U8.
- Neither new file is in an aggregator. (REPORT.md not written: the agent harness forbids report files; the report was
  returned to the caller.)
