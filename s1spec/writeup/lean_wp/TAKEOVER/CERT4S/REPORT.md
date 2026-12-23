# CERT4S: splitting `Cert4_Step4HandoffPi`

Author: agent CERT4S, Dec 23, 2026. Statements unreviewed. No existing file was changed. Labels: [cert] certified output, [float] floating point, [hand] hand proof, [Lean] kernel-checked.

## 1. Files (in `/mnt/c/Users/micahw/hairclip/lean/CWFlow/`)
| file | content | status |
|---|---|---|
| `Hairclip/Cert4Split/End96Data.lean` (generated) | `modes96` (2800 dyadics), `sigma96_q`, `L96_lo_q`, `L96_hi_q` | compiled |
| `Hairclip/Cert4Split/Statements.lean` | `P1Sol`, `End96`, `EnclosureCert`, `P1Gauge`, `P1End`, `Cert4P2`, `SymFlow`, `GaugeLink` | compiled |
| `Hairclip/Cert4Split/Glue.lean` | energy in the gauge; `reach96` (A4); `handOff_of_P2` (A5) | compiled, proved |
| `Hairclip/Cert4Split/Sanity.lean` | `gauge_X0Curve`, `tangent_zero`, `tangent_pi`, `end96_centre` | compiled, proved |
| `Hairclip/Cert4Split/LiftSmooth.lean` | joint smoothness of the lift on `[0,T] x R` | compiled, proved |
| `HairclipGlue/Cert4Split.lean` (heavy) | `Cert4PiOfSplit`, `symFlow_of_isMaximalCDF`, `cert4Pi_of_links` | compiled, proved (255 s; free commit fell to 354 MB) |

`cert4Pi_of_links : GaugeLink -> (ClosureSigns -> EnclosureCert -> Cert4P2 S D -> Cert4_Step4HandoffPi S D)`. The only open link is `GaugeLink` (A2).
Tools: `tools/gen_modes.py`, `tools/checks.py` (`checks.txt`), `tools/ode_check.py` (`ode_check_c*.txt`), `tools/probe.py`. Compile logs `raw_*.log`.

## 2. Deviations from the requested design
1. **`t` and `X0` are not in the P1 statement.** Nothing downstream uses them: `switch.py` uses the centre, the sup balls and `L` (`t_P1` is only printed and compared), CDF is autonomous and invariant under axis translation, and `Step4HandOffPi` asks only `0 < P1.t < T` and some centre. A smaller premise is safer.
2. **On-the-way bounds are existential** (`C`, `Lmin`, uniform over solutions and `b2`). The P1 run stores no supremum over a slab (gap G1), and only finiteness is needed.
3. **`Cert4P2` is a dichotomy, not "the hand-off holds".** For an arbitrary, possibly non-maximal, flow on `(0,T)` with `T` just after `ts` the hand-off claim is false. The text proves exactly the dichotomy (Lemma (P2-a) and the lemma after it). Existence up to `t1` is then a consequence (`handOff_of_P2`).
4. **Links: only A2 remains a hypothesis**; A4 and A5 are theorems.

## 3. Truth table
`P1` = `/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.{json,npz}`; C-1 = `writeup/c1_v45/C1_identification_v45.tex`.

### `EnclosureCert`
| clause | source | check |
|---|---|---|
| `b2` interval | `t2/gamma0_final.json` `b_j_closing_interval`; run_p1 puts `b_j_halfwidth` in the initial ball | [cert] printed decimals exceed centre +- halfwidth by 1.12e-32; covered by eps0/2^6 = 1.56e-32 of the initial ball (margin only x1.39) |
| data `th0 b2`, `L0_q` | same file, `b_hex`, `L0_hex` | [Lean] `gauge_X0Curve`: `X0Curve b2` is in the gauge with exactly this datum and `a = id` |
| `th_sigma = P1RHS` | C-1 eq. (P1); slab.py linear part n^4 - n^2 | [float] section 4 |
| `L' = -L <w^2>` | C-1 (I2), Y7a; slab.py section 8 (`gbar = 1/2 sum n^4 u_n^2`) | [float] section 4 |
| `C`, `Lmin` | C-1 proof of Prop. P1 ("bound v ... and bound L below, uniformly over the sub-intervals") | [hand]; no stored number |
| `sigma96_q` | P1 `history[k].h`, 96 binary64 steps, exact sum; stored float `tau` agrees to 1e-19 | exact |
| `End96.len` | P1 `L`, ball endpoints, exact | [cert] |
| `End96.ball` | P1 centre `xbar` (exact), radii from `|G|w + box` and tail `T n^-6` | [cert] recomputed in arb: all 5 literals are above the sums |
| no Galerkin/existence claim | C-1 Lemma "first exit" (valid for any smooth solution, any `s`) | [hand] |

### `Cert4P2 S D`
| clause | source | check |
|---|---|---|
| flow class (`IsCDF` on `(0,T)`, `SymAbout 0`) | C-1 Lemma (P2-a), hypotheses | read |
| `P1End` as input | `switch.py`: `ball_norms` (j <= 4), centre, `dL`; `p2/out/switch_s2.json` `raw.meta.ball` | [cert] literals `e96` <= those balls, and `dL` = 3.024e-17 covers the `L` ball |
| hand-off at tip `pi` | C-1 Prop. cert4 (clause table), alternative (i) | [hand]+[cert]; clauses evaluated in `TAKEOVER/HANDOFF_TEST` [float] |
| `T <= ts + 8.075e-6` | alternative (ii); `p2/out/t1clock.json` `dt_true[1]` = 8.0749023e-6, which covers all of slab 180, i.e. up to label 27.15 | [cert] |
| energy bounded on `[ts,T)` | C-1 Lemma "curvature bound on P2's interval" | [hand] |

### `ClosureSigns`
Unchanged (Krawczyk interval in `t2/gamma0_final.json`; signs at the ends).

### `GaugeLink`
C-1 Lemma "the flow in step 4's gauge" (a)-(d) [hand + sympy Y1-Y10]. No certificate enters.

## 4. Convention checks
- **Whole P1 statement against the data** [float]: `ode_check.py` integrates the Lean equations (`P1RHS`, `L' = -L<w^2>`) from the modes parsed out of `Gamma0Data.lean` up to `sigma96_q` and compares with `modes96` and `L96`. Error at three step sizes: sum |du_n| 4.7e-1, 4.1e-3, 3.2e-4; L error 6.4e-2, 5.0e-4, 3.8e-5. The errors go to zero with the step, so signs, clock, `L` normalisation, half-angle factors, base point and `sigma96` are consistent. It does not test the 1e-15 ball.
- **Tip**: [Lean] unit tangent `-i` at parameter 0, `+i` at `pi`. [float] end centre: kappa(0) = +0.80, kappa(pi) = -29.3529 = the maximum of |kappa|. So `pi` is the tip, and with decreasing parameter its curvature is positive, as for S1 (`switch.py`: alpha = pi - s x).
- **Closure** of the end centre: |mean tangent| = 9e-17 [float].

## 5. Not vacuous, not contradictory
- `End96` is satisfiable [Lean `end96_centre`]. `EnclosureCert` would be vacuous in its end clause if no solution reached `sigma96`; the flow from Gamma0 does (C-1 Prop. P1 [hand]; section 4 [float]).
- `EnclosureCert` is not trivially true: the end clause pins the solution to 1e-15, and `C`, `Lmin` are uniform over all solutions.
- `Cert4P2` is not trivially true: for `T > ts + 8.075e-6`, and for `T` = a finite maximal time, the second alternative is impossible, so the hand-off must hold.
- `Cert4P2` is not contradictory: for `T` near `ts` the second alternative holds; for the real flow the first does. It depends on `S`, `D`: it is meant for `D = slowData6F S slowLAMT f3` with the `f3` of step 4, and can be false for other data.
- The three premises together are stronger than `Cert4_Step4HandoffPi` (they cover every solution and every curve in the end set), as the certificates do.

## 6. What stays analytic, what disappears
Stays inside premises: Lemma "first exit" (Fourier/Duhamel bookkeeping behind `EnclosureCert`); all of Theorem P2, (P2-a), switch, change of base, clause table (`Cert4P2`); `GaugeLink` until proved.
Disappears from the C-1 hand content: Prop. P1's continuation argument (T* > t96) and Prop. P2's (T* > t(27.15)), the time shift, transfer of symmetry and smoothness to the lift, the bending-energy formula.

## 7. Gaps and doubts
- **G1** no stored in-slab sup of |1+th'| or lower bound of `L`; hence existential constants.
- **G2** `P1End` is the C^4 sup-ball, larger than P1's own set (`G w + box`). `Cert4P2` is thus claimed for more curves than the literal text. By reading `switch.py` only the ball norms and `L` are used, and later stages start from its output, but I did not re-read all of P2 for other uses of the P1 state (by grep, `p2/switch.py` is the only stage script that reads the checkpoint; `p2/f_err*.py` also do, are float diagnostics and are not in `final_tail.py`). Reviewer should attack this.
- **G3** "first exit" gives the enclosure for every `s <= sigma96`; I read its proof, I did not re-derive the P1 code.
- **G4** the `b2` covering margin is x1.39 (above); safe but it relies on the eps0 = 1e-30 padding.
- **G5** `t1clock.json` is from `p2/out`; I did not rerun it with the v42/v43 inputs (the v43 report says alpha, Lambda, t1 are unmoved).

## 8. Size estimates (guesses, lines of Lean)
- A2 `GaugeLink`: 1200-2200. Arclength parameter and its smooth inverse 250-450; angle lift, oddness, periodicity 300-500; clock inverse and smoothness up to t = 0 on a closed interval 300-600; kinematics 300-600, using `pt_cTan`, `pt_cSpd`, `pt_cKap` and the proved `kinematic_angle_eq_P1RHS`.
- A4, A5: done (`Glue.lean`, 228 lines, plus 70 in the heavy file).
