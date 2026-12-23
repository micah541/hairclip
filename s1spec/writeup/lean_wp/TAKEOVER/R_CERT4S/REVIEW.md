# R_CERT4S: adversarial review of the Cert4 split (Dec 23, 2026)

Labels: [cert] own rigorous/exact computation; [float]; [hand] own derivation; [read] read in text/code only.
No reviewed file was edited. Reviewed sources match `CERT4S/SOURCES_SHA256.txt`.

## Verdicts
| statement | verdict |
|---|---|
| `EnclosureCert` | no counterexample; true if the P1 interval run is correct (P1 itself was read, not rerun) |
| `Cert4P2 S D` (real S, slow data) | no counterexample; true if step-4 Theorem P2 is correct: the C^4 ball + L interval is all P2 reads from P1 |
| `GaugeLink` | true [hand]; provable, but the joint `ContDiffOn ∞` clause is more expensive than needed (S-1) |
| `cert4Pi_of_links` | hypotheses exactly GaugeLink, ClosureSigns, EnclosureCert, Cert4P2; conclusion is the type of `hC4` |

## 1. Cert4P2
- Consumption [read]: `switch.py` takes from the P1 state only the centre `xbar`, the five ball norms (lines 118, 199, 203) and the relative length error `dL` (122). `e''''` needs `k'''`, i.e. `th''''`: j = 4 is the highest order used. Later P2 steps start from `Y(tau_a)` and `F_j(tau_a)`, j <= 3. The ramp `e'''` is now controlled in time average (v43), not by data at t96. Higher regularity (V_4, W^{6,inf}) is used only qualitatively, and `IsCDF` gives C^inf. No Fourier decay or analyticity of the flow is used.
- Lean set inside the set P2 covers [cert, c1_data.py]: `e96 j <=` stored ball for all j (checked exactly). Length: the Lean endpoints equal mid +- rad exactly.
- Time bound: `dt_true[1] = 8.0749022938e-6`, start term 1.08e-17, so 8.075e-6 is an upper bound (room 9.8e-11). `out_v42/clock_carry.json` keeps the t1 enclosure; v43 did not change its inputs.
- Edge cases [hand]: autonomous and translation invariant; `HandOffWith` reads the flow only at `P₁.t` and has no absolute time or t1 enclosure. Entry at another time ts, several entries, or `P₁.t` unrelated to ts: harmless (the conclusion is only weaker). T just after ts: second alternative, bounded energy by the P2 Lyapunov bound. Curves are closed by `IsCDF.periodic`; the centre need not be closed.
- `S`, `D` are free: for an arbitrary shrinker or slow data the statement is false. It must only be used at the real S1 and the f3 of step 4 (the constraint c = 0 at hand-off sees f3; same caveat as R_INDEP M-1).

## 2. EnclosureCert
[cert, c1_data.py/txt, 200 bits, exact rationals for literals]
- `modes96` = `xbar` of slab_00096 exactly (2800 nonzero of 3200). `sigma96_q` = exact sum of the 96 step sizes. L endpoints exact.
- Radii recomputed from the npz: 4.57540469156e-15, 4.67753043754e-13, 6.86207825987e-11, 1.28128989853e-8, 2.96344097710e-6; all <= literals (room 3e-11 to 6e-11 relative).
- Gamma0 modes, L0, slab-0 centre exact. b2 interval sticks out of centre +- hw by 1.1206e-32; the slab-0 set pads by 1.5625e-32: covered.
- `P1RHS` against the code [float, c2_gauge.py]: `N_arb` equals the sine coefficients of the nonlinear part to 1e-15; the linear part is n^4 - n^2. L' sign and clock [hand + float]: the curve built from (th, L) moves with normal velocity -k_ss (relative residual 4e-11, FFT noise).
- First exit [hand/read]: works for any smooth solution on [0,s]; slab enclosures hold on partial slabs, so s < sigma96 is fine. Existential C, Lmin are uniform (finite max over slabs, no dependence on b2 or solution).

## 3. GaugeLink
True [hand]: X0Curve is arclength-proportional with a = id at t = 0; kappa = theta_s; N = iT; a(0) = 0 by symmetry, a increasing, odd; dsigma/dt > 0 so S is a bijection onto [0, S T]. b2 is not restricted to the interval, harmless. T_pos gives S T > 0. Values outside the rectangle are never read.

**S-1 (should-fix, decide before starting).** `P1Sol.smooth : ContDiffOn ℝ ∞ th (Icc 0 s ×ˢ univ)` asks for a smooth inverse up to the time boundary, which Mathlib's inverse function theorem does not give directly. Enough for the first-exit argument: each slice `ContDiff ℝ ∞`, and for every k the map `(σ,α) ↦ iteratedDeriv k (th(σ,·)) α` continuous on `Icc 0 s ×ˢ univ`; `eq` stays on the open interval. This makes EnclosureCert formally stronger (more solutions covered), still true [hand], and Glue does not use `smooth`. Alternative: keep it and prove a boundary version of the inverse (bootstrapping the derivative formula).

## 4. Vacuity, junk values
None found. deriv/iteratedDeriv act on smooth slices at interior times; integrals are of continuous functions; `ENNReal.ofReal T` has T > 0. The class in EnclosureCert is non-empty for the real data given GaugeLink and short-time existence; the P2 class is then non-empty via `reach96`. No contradiction between premises seen; joint truth rests on step 4 (the independent float solver STEP4_INDEP agrees with it).

## 5. Glue
Read in full. No sorry/axiom/native_decide in the six files; only standard axioms in the guards. Scratch compile (`scratch_ref.lean`, rc=0): `hairclip_blowupPi` accepts `cert4Pi_of_links hG h1 h2 h3` as `hC4` at D = slowData6F S slowLAMT f3; axioms propext, Classical.choice, Quot.sound. (First attempt failed only on namespaces of my own file.) It used the existing oleans.

## 6. "No hand proofs"
The cut is right. EnclosureCert can later be derived from finite data (per slab: centre polynomials, block matrix, tail, defect bounds) by a Lean theorem on validated integration, without changing the statement (apart from S-1).
Cert4P2 is in the form a Theorem P2 can be proved against, but it is one large premise containing all P2 analysis by hand.
**S-2 (should-fix, before any P2 work, not needed for GaugeLink).** Split it as: (a) switch: P1End => modulated data `Y(tau_a)`, `F_j(tau_a)` over an explicit base; (b) energy theorem from numeric base, residual and coercivity certificates; (c) hand-off transfer to `HandOffWith`. Stating (a)'s conclusion requires the base curve in Lean, the real cost.

Minor. M-1: say in the docstring of `Cert4P2` that it is intended (and true) only for the real S, D. M-2: `dtP2_q`, `e96`, `sigma96` have no pinned stage/@cert tag; pin `End96Data` against slab_00096.

## Not checked
- P1 slab proofs and P2 estimates were not rerun or re-derived (truth of the two premises inherits step 4).
- `base_change.py`, `graph_factor.py`: only their inputs (switch output cells, not the P1 state). step4_proof_v4 l.766-975 only grepped for uses of the t96 state (none found beyond the clock); Lemma O and far-energy scripts only by grep for readers of the P1 checkpoint.
- No worst-direction float perturbation was run: switch.py bounds by the sup norms themselves, so it covers every direction.
- S-1's Lean cost is a judgement, not tried.
