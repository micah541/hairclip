# GAUGEL: `GaugeLink` proved, `cert4Pi_of_split` without link hypothesis

Agent GAUGEL, Dec 23, 2026. Labels: [Lean] kernel-checked, [hand] own hand argument.

## 1. Statement changes (Step 0)
Only `Hairclip/Cert4Split/Statements.lean` (pre copies in `pre/`).
- **S-1**, `P1Sol`: field `smooth : ContDiffOn R inf th (Icc 0 s x univ)` replaced by
  `slice_smooth : forall sigma in Icc 0 s, ContDiff R inf (fun a => th (sigma, a))` and
  `jets_cont : forall k, ContinuousOn (fun q => iteratedDeriv k (fun b => th (q.1, b)) q.2) (Icc 0 s x univ)`.
  All other fields unchanged (`eq`, `L_eq` on the open interval, `L_cont` on the closed one).
- **M-1**: docstring of `Cert4P2` (meant only for the real `S`, `D`; false for arbitrary data). Docstring of `P1Sol` adapted.
`GaugeLink`, `EnclosureCert`, `Cert4P2`, `P1Gauge`, `SymFlow` are textually unchanged (`EnclosureCert` and `GaugeLink` change through `P1Sol`:
the first becomes stronger, the second weaker).

## 2. First exit needs no more than the new `P1Sol` [hand]
Lemma `C1:lem:exit` and Prop. `C1:prop:P1` use the smoothness of `th` in these places only. Let `K = [0,s] x [0,2pi]`.
1. *Decay of the modes.* `u_n(sigma)` = sine coefficient of `th(sigma,.)`. Slices are smooth and periodic, so seven integrations by parts give
   `|u_n| <= 2 n^-7 sup_K |d_a^7 th|`; the sup is finite by `jets_cont` with k = 7. One constant for all `sigma` in `[0,s]`, both ends included.
2. *The mode equations, also at the ends.* `P1RHS(th(sigma,.))(a)` is built from `d_a^j th`, j <= 4, and integrals in `a` of `(th'')^2`,
   so `R(sigma,a)` is continuous on `[0,s] x R` by `jets_cont`. For `0 < s1 < s2 < s`, `eq` gives `th(s2,a) - th(s1,a) = int_s1^s2 R`
   (the derivative is continuous); both sides are continuous up to `s1 = 0`, `s2 = s` (k = 0). So `th(.,a)` is C^1 on the closed interval
   with derivative `R`. Integrating against `sin(na)` over the period (Fubini, `R` continuous) gives `u_n' = -lambda_n u_n + N_n(u)` on `[0,s]`.
   The convolution sums converge absolutely by 1.
3. *Only finitely many modes can exit*: from 1 (`C n^-7 < T n^-6` for large n).
4. *Strict improvement by Duhamel* for the finitely many continuous `z_n`: from 2. Sub-interval ends `sigma_k` lie in `[0,s]`; the last
   interval may be shorter. At `sigma = 0` only `init` and continuity are used.
5. *`L`*: `(ln L)' = -<(th'')^2>` on the open interval, right side continuous on `[0,s]` (k = 2), `L` continuous and positive: integrate.
6. *Conclusions.* `|1+th'| <= C` from `sum n |u_n|` (C^2 slices); `End96` at `sigma96 <= s`: `iteratedDeriv j (th - thbar)`, j <= 4, termwise
   by 1 (`sum n^4 n^-7` converges).
No `sigma`-derivative at `0` or `s`, and no mixed or second `sigma`-derivative, is used. Hence no extra clause is needed and `EnclosureCert`
stays true under the same conditions as before.

## 3. What is proved [Lean]
- `gaugeLink : GaugeLink` (`Hairclip/Cert4Split/GaugeLink.lean`), statement as in `Statements.lean` (with the new `P1Sol`).
- `cert4Pi_of_split : ClosureSigns -> EnclosureCert -> Cert4P2 S D -> Cert4_Step4HandoffPi S D` (`HairclipGlue/Cert4SplitFinal.lean`).

| file | lines | content |
|---|---|---|
| `Hairclip/Cert4Split/GaugeJet.lean` | 192 | class `SC n f` (n jointly continuous theta-derivatives), closure rules, clamping of time to `[0,T]` |
| `Hairclip/Cert4Split/GaugeCore.lean` | 374 | normalised arclength `aF`, inverse `pF`, `ThF`, their time derivatives, clock `clk` and inverse `tauF` (no geometry) |
| `Hairclip/Cert4Split/GaugeGeom.lean` | 377 | parity, periodicity, `(kappa v)_t = d_theta V_s`, turning number, tangent formula, data at t = 0 |
| `Hairclip/Cert4Split/GaugeLink.lean` | 299 | `th', ..., th''''` in terms of kappa, angle and length equations, gauge, `gaugeLink` |
| `HairclipGlue/Cert4SplitFinal.lean` | 22 | `cert4Pi_of_split` |

Differences from the hand proof (same statement):
- No lift of the angle: `th = int_0^p kappa v - alpha`. The turning number is constant because `(kappa v)_t` is a theta-derivative of a periodic
  function; the value at t = 0 is that of `X0Curve`. The tangent at 0 is `-i` for all t because its imaginary part has no zero on `[0,T]`.
- No inverse function theorem at t = 0: the inverse is continuous by monotonicity and its alpha-derivatives by bootstrap. Time derivatives only for 0 < t < T.
- `closureInt b2 = 0` is not used in the proof (periodicity comes from `IsCDF.periodic`).

## 4. Checks
- Order of compilation: Statements, Glue, Sanity, GaugeJet, GaugeCore, GaugeGeom, GaugeLink, HairclipGlue/Cert4Split, HairclipGlue/Cert4SplitFinal; per
  file with `lq_hc.sh`, last logs `raw_*.log`, all rc=0. Every new file ends with an axiom guard [propext, Classical.choice, Quot.sound].
- Scan for sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, maxRecDepth in `Cert4Split/`, `HairclipGlue/Cert4Split*`: none.
- Only linter warnings remain (unused section variables, `<;>`).

## 5. Open
- Nothing in the link. `EnclosureCert`, `Cert4P2`, `ClosureSigns` remain premises. Section 2 is a hand argument, not reviewed.
- Not done: aggregator, `lake build`, independent review, commit. S-2 and M-2 of R_CERT4S untouched. The doc-comments "open in Lean" of `GaugeLink`
  (`Statements.lean`, section title "The link A2") and "one open link" (`HairclipGlue/Cert4Split.lean`) are outdated; left as they are.
