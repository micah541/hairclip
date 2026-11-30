# WP-15b log
Started 2026-11-25T06:08:35-08:00. Task: K5_VERDICT C1 (H1, H1', H2-H4, joint chart). Approved by Micah Nov 25.

## Design (06:05-06:30)
- H1 via lift, not tube injectivity: chart parameter Θ(τ,x) = root of the scalar foot-point equation
  ⟨Γ(τ,θ) − S(x), T(x)⟩ = 0 in a window of fixed width around a continuous reference root (Lift/WindowRoot.lean:
  IFT at each point + window uniqueness + compactness). ∂_θ = ⟨Γ_θ,T⟩ = (1−ku)/θ′ ≠ 0 on the arc.
- Joint continuity of the GS tip parameters in τ: local continuation at each τ₀ + WP-8 tipChart_unique (TipLift.local_family).
- Global chart (TipLift.chart_family): window root over K=[ta,tb]×[−L,L] gives Θ,𝒰 C^∞ on an OPEN W ⊇ K,
  so the chart extends past x=±60 and past τa,τb automatically (H3, H4 for the chart).
- H1′/H4 for the path: ODE bootstrap + extension by Mathlib local existence (Lift/PathSmooth.lean), from
  a=Aa(P), b=Ab(P), β=Aβ(P) C^∞ on open 𝒪 ((P2′)(a)), ODE on closed [τa,τb] one-sided.
- Join: K5JoinOpen (k5_join proof over an arbitrary open R, chartAt_of_graph without (X,N));
  K5JoinV2 assembles; transfer to the user's u by locality (ζ(60)=0).
## Compiles
- WindowRoot: _2 rc=0 (06:13).
- TipLift: _1.._3 errors fixed; _4 queued (memory: free commit < 4000 MB, a lake build is running).

## Resume (Nov 26, 2026-11-26T16:36:01-08:00)
- Resumed after Nov 25 stop. State: WindowRoot _2, TipLift _5, PathSmooth _2, K5JoinOpen _1, K5JoinV2Statement _1 rc=0 (sources unchanged since). JointChart (sha 7526f913) and K5JoinV2 (sha 3e8ac9d9) edited after last failing compile -> recompiling.
- 2026-11-26T16:50:45-08:00: JointChart _2/_3 heartbeat timeout in window_E (whnf); split into refC/refC_eq/continuous_refC/window_E_sign/window_E_K, explicit args to window_root, window_E takes hLL and states uniqueness with refC; _4 rc=0. K5JoinV2 _2 rc=0.
- Full ordered chain recompile (WindowRoot_3, TipLift_6, PathSmooth_3, K5JoinOpen_2, K5JoinV2Statement_2, K5JoinV2_3, JointChart_5): all rc=0, sha start=end, heavy=[], guards clean. int_lint 0 hits; token scan clean. Snapshot snap/ + SHA256SUMS. Report finalized. Stop (~6 agent-h total).
