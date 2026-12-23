# GAUGEL log (resumable), Dec 23 2026
Step 0: S-1 and M-1 applied in `Cert4Split/Statements.lean`; pre copies in `pre/`; logs `raw_*.log`.

## Plan (no angle lift, no smooth inverse up to t = 0)
Time is clamped to `[0,T]` (`cl T`), so every function is continuous on all of R x R; `t`-derivatives are used only for `0 < t < T`.
Let `v = |g_th|`, `q = kappa v`, `V = -kappa_ss`, `V_s = cDs V` (all smooth on the closed strip).
1. `GaugeJet.lean`: class `SC n f` (n theta-derivatives, all jointly continuous). Closed under add, mul, composition `f(t,p(t,a))`,
   change of clock; contains clamped functions `ContDiffOn` on `Icc 0 T x R`. `SC` for all n gives slice smoothness and continuity of `iteratedDeriv k`.
2. `GaugeCore.lean` (one-dimensional, no geometry): `ell = int_0^2pi v`, `aF = 2pi/ell int_0^th v`, `pF = aF^-1` (jointly continuous, SC by
   bootstrap from `p' = 1/a'(p)`), `QF = int_0^th q`, `ThF = QF(t,p) - alpha`; parity, period; d/dt of `ThF(t,alpha)` at interior t
   (`hasStrictFDerivAt_uncurry_coprod` + `HasFDerivAt.of_local_left_inverse`); clock `S`, inverse `tau`.
3. `GaugeGeom.lean`: symmetry => v, kappa even; `q_t = d_th V_s`, `v_t = -kappa V v`; `V_s(t,0)=0`; `int_0^2pi q` constant = 2pi (from Gamma_0);
   tangent at 0 is -i for all t (IVT, no zero of the imaginary part); `T = -i exp(i QF)`.
4. `GaugeLink.lean`: with r = ell/2pi: `1+th' = r kappa(p)`, `th'' = r^2 kappa_s`, `th''' = -r^3 V`, `th'''' = -r^4 V_s`;
   identity with `kinematic_angle_eq_P1RHS`; `L_eq`; initial data by `gauge_X0Curve`; assembly.
5. `HairclipGlue/Cert4SplitFinal.lean`: `cert4Pi_of_split`.

## Status
- All light files rc=0 (Statements, Glue, Sanity recompiled; GaugeJet, GaugeCore, GaugeGeom, GaugeLink). `gaugeLink` proved, clean axioms.
- Heavy: `bash heavy.sh` compiles HairclipGlue/Cert4Split then HairclipGlue/Cert4SplitFinal (`raw_HG_*.log`, `heavy.done`).
- ALL DONE: heavy files rc=0, REPORT.md written.
