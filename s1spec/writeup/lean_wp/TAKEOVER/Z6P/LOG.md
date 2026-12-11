# Z6P log: b4Open_v2c (unit Z6)

Dec 9, 2026. Repo /mnt/c/Users/micahw/hairclip (HEAD 8043db9). New files only, in lean/CWFlow/Hairclip/Zone3V2/Z6*.lean.

## Plan (route)
- Strict bounds at σ from `memB4_closure_v2c_Z4` (far part = hypothesis `h6GeomFar_v2_statement`).
- Arcs past t(σ): from `MemReg τ` (OMembersAt at t(τ)); identified with the σ-arcs on [t₁,t(σ)] by `Glue.monoArc_eq`.
- Uniform time continuity, by the u-parametrisation: dx h k (k=1,2,3) = explicit F_k(e, L, (t,u)) in terms of
  ∂_u^k γ · ē (Z6Jets); F_k (clipped denominator) uniformly continuous on sphere × [t₁,T₁] × ℝ (periodic, Z6Unif);
  outward control of arc ends and root displacement |u_s(x) − u_T(x)| small (MVT with ∂_u ξ ≥ m/4), uniform in the
  member (Z6Member); L² by Minkowski (`l2_mink`).
- Z6Jets: compile iterations (congr_deriv, deriv_mul_const _ fix, Pi.pow_apply).
- Z6Jets.lean rc=0 (dx_graphFn_eq proved, guard clean).
- Z6Unif.lean rc=0 (Gk clipped jets, cont_Gk, Gk_per, unif_periodic).
- Z6Member.lean rc=0 (member_jets_close; compiled first try).
- Z6Open.lean rc=0 after 5 fixes (hsps algebra, ‖1‖=1 for the γ modulus, 0 ≤ ργ, 3 ≤ ∞, M1.monotoneOn_of_hasDerivWithinAt).
- Final in-order rebuild of the 4 files: all rc=0 (final/final_*.log). Token scan clean. Hashes SOURCES_SHA256.txt.
  Only warnings: 2 unused simp args in Z6Jets.lean:119 (harmless).
