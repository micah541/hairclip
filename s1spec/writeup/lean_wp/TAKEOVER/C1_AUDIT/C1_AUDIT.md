# C-1 audit: is the step-4 enclosure the Lean flow, and does `Cert4_Step4Handoff` follow?

Scope: `C1_identification_v44.tex`, `GS_lemma_v44.tex`, `step4_handoff_v44.tex`, `step4_proof_v3.tex`, `STEP4_RESULT.md`, the step-4 code,
and the Lean premise at repo HEAD `5a4fc78` plus the untracked `HairclipMainC.lean`. Read only, no Lean compile.
Labels: [cert] certified arithmetic (pinned file, or a script in `checks/`), [hand] argument, [float] uncertified, [read] read in the cited file.
`S4` = `/home/claude/s1spec/step4`. `L` = `lean/CWFlow`.

## 1. Verdict

* **The mathematics of C-1 (the enclosed curve is the smooth flow from Gamma_0) is sound.** I found no wrong step. Three small steps were
  missing from the written chain. All are closed below, two of them by new certified checks.
* **The Lean premise `Cert4` is false as typed.** It puts the S1 tip at circle parameter 0. The real tip is at parameter pi (F-1). So
  `hairclip_blowup`, `hairclip_blowupL` and `hairclip_blowupC` are correct implications with a false hypothesis, and today they say nothing
  about the hair clip. The repair is short and leaves the conclusion unchanged.
* The main remaining *trust* is unchanged: Theorem P2's analytic Steps 2-6 are written by hand and I did not re-derive them line by line.

| id | item | severity | state |
|---|---|---|---|
| F-1 | tip parameter 0 instead of pi in `Step4HandOff` | **blocking (formal)** | fix written, section 2; Lean edit owed |
| F-2 | switch lemma is over the uncorrected base, Theorem P2 over the (SE)-corrected base | should fix | closed here [cert], `checks/se_switch.json`; text and pin owed |
| F-3 | cone centres: Lean uses the ray coordinate, the stage uses the radius | should fix | closed here [cert], `checks/cone_ray.json`; pin owed |
| F-4 | (H1) for the true curve: existence of the exact constraint zero not argued | should fix | argument written, section 5; one widened rerun owed |
| F-5 | P2 Steps 2-6 (modulation, energy identities, far field) by hand | trust item | not a gap I can name; no independent derivation exists |
| F-6 | the P1 enclosure proof uses a Galerkin limit that is not needed | simplification | shorter a-priori proof in section 4 |
| F-7 | wording and small records | minor | section 7 |

## 2. F-1: `Cert4.handoff` is false as typed

**What is typed.** `L/Hairclip/Main/Statement.lean:174-179`: `HandOffWith S D gamma 0 P1 u theta h vartheta thetaend`, where
`gamma(t, theta) = Phi t (Circle.exp theta)` (`L/HairclipMain.lean:49`). `IsCharts.tip0 : theta 0 = theta0` (`L/Hairclip/HandOff.lean:48`)
then forces the tip chart of S1 to be centred at lift parameter 0, which is `alpha = 0` of `F0(e^{i alpha}) = X(alpha)`
(`L/HairclipGlue/C1Main.lean:37-42`).

**Where the tip is.** Step 4 has the tip at `alpha = pi`: `S4/p2/switch.py:121` (`alpha = pi - s x`) and `:158`. Checkpoint values
(`checks/tip_location_float.py`, [float]):

| state | k(alpha = 0) | k(alpha = pi) |
|---|---|---|
| Gamma_0 | 1.135 | -2.43 |
| slab 80, t = 4.589 | 0.801 | -5.04 |
| slab 96, t = 4.59785 | 0.801 | -29.35 (the maximum of abs k) |

At `t96` the point `alpha = 0` is at Re = 0.841 (far end) and `alpha = pi` at Re = 19.063 (tip).

**Why the premise is false, not just unnatural.** Suppose `HandOffWith ... 0 P1 ...` holds at some `t` in `(0, T*)`.
1. By (GS), on `abs x <= 60` the arc is `Psi(x, u(x))` with `abs(k u) <= 1/2`, `abs u' <= 1`. Its tangent differs from that of S1 by
   `arctan(u'/(1 - k u))`, at most `arctan 2 < 1.108`.
2. On `[0, 60]` S1 turns by at least 3.43 rad (up to a tail below 1e-3; half-branch turning at least 3.4321, paper section 3). At `x = 0`
   both tangents are perpendicular to the axis by symmetry. So the arc turns by more than 2.3 rad.
3. Its physical length is at most `lambda1 * 60 * sqrt((3/2)^2 + 1) < 109 * 6.75e-5 < 7.4e-3`. So some point within arclength 7.4e-3 of
   `alpha = 0` has `abs k > 310`.
4. For the real flow this never happens. For `t <= t96` the maximum over the whole curve is 29.4. On P2, near the far end, `abs k` is about 1
   (base curvature plus the box `x abs(e'') <= 3e-4`; the base value there was read at t96 only [float], and P2 lasts 1e-5 in physical time). After `t1`, the far family of Lemma O contains the far end and has
   `abs h_xx <= 0.3` in the unit `113 lambda1`, so `abs k` is at most about 41 times a factor near 1.
   The last case uses step 3 with the *corrected* hand-off, so the conclusion is: if the corrected premise is true, the typed one is false.

Hence no choice of `P1` rescues the existential. The premise audit's line "Mismatch that makes a premise false: 0 found"
(`PREMISE_AUDIT/AUDIT.md`) needs a correction, and so do STATUS and the paper wherever they call Cert4 certified. The earlier reviews checked
clause thresholds and not the marked point.

**The repair.** The endgame theory is generic in the tip parameter: `endgame_of_certs` and `endgame_of_cert123` take `thetatip`, and
`EndgameConclusion` does not mention it. Change the statement and one call:

```lean
-- Main/Statement.lean
def Step4HandOff (S) (D) (Tstar) (γ) : Prop :=
  ∃ P₁ u θ h ϑ θend, 0 < P₁.t ∧ ENNReal.ofReal P₁.t < Tstar ∧ P₁.lam ≤ 6.75e-5 ∧
    Zone3V2.HandOffFar ϑ θend ∧
    (Step3.H6 (fun θ' => γ (P₁.t, θ')) π → HandOffWith S D.toSlowData γ π P₁ u θ h ϑ θend)
-- two transport lemmas (hper: 2π-periodicity in θ, from Circle.exp)
theorem SymAbout.zero_to_pi (h : U1.SymAbout I γ 0) (hper) : U1.SymAbout I γ π
  -- γ(s, π-θ) = γ(s, -(π+θ)) by periodicity; = conj γ(s, π+θ) by h at π+θ
theorem H6.zero_to_pi (h : Step3.H6 c 0) : Step3.H6 c π
  -- c(2π-θ) = c(-θ) = conj c(θ)
-- HairclipMain.lean:71-95: pass (θtip := π); feed the two transported facts
```

About 40-100 lines, then recompile `Main/Statement`, `StatementL`, `HairclipMain`, `HairclipMainL`, `HairclipMainC`. Checked by reading:
* the x > 0 arm is `alpha` decreasing from pi, because S1 has tangent `-i` and `k(0) > 0` at the tip (`Shrinker.lean:59-72`), while the clip
  has tangent `+i` and `k < 0` there for increasing `alpha`; both curvature vectors point in the +x direction;
* `IsTipChart` allows a decreasing `theta`; `far_end` then holds with `thetaend = pi - pi = 0`, and its sign condition is satisfied;
* `K4At`, `H5` and `IsMemberCyl` are insensitive to the direction of the parameter.

The alternative (rotate `F0` by pi) touches `C1/Gamma0` and is not better. **Regression test to add:** a script that evaluates each Cert4
clause on the actual lifted curve, from the Lean text, at the typed marked point. That test would have caught this.

## 3. Line-by-line table

| # | step | verified by | verdict |
|---|---|---|---|
| 1 | Lean Gamma_0 = integrated Gamma_0 | `S4/t3/run_p1.py:97-112` reads the same `b_hex`, `L0`, `X0`; the whole `b2` interval enters the initial radii; modes above M go to the box, so all 3761 are present. Lean data `L/Hairclip/C1/Gamma0Data.lean`; DFT cross-check in PREMISE_AUDIT | PROVED |
| 2 | closure, smoothness, symmetry about 0, H6 at 0 | `L/Hairclip/C1/Gamma0.lean`, `C1Main.lean:57-99`; IVT signs are the only data | PROVED (Lean) |
| 3 | time origin | `run_p1.py:18`: 0.001 is a float label for the mesh; the certified clock starts at `arb(0)`; the flow is autonomous | PROVED |
| 4 | existence, uniqueness, smoothness, symmetry, criterion for the maximal flow | `cdf_exists_maximal`, `cdf_unique`, `cdf_symmetric`, `cdf_maximal_shift` | PROVED (Lean) |
| 5 | gauge lemma: tangent angle in normalised arclength solves the P1 PDE | text Lemma gauge; `GaugePDE.lean:165` proves the PDE identity from the kinematic formula; the chain rule from `IsCDF` to that formula is hand | PROVED (hand; Lean owed) |
| 6 | L, t, X0 slaved equations | Parseval for smooth periodic functions; signs re-read against `slab.py` block 8 | PROVED (hand) |
| 7 | P1 enclosure on each slab | section 4 | PROVED |
| 8 | regularity of the P1 solution | enclosed solution is C0 H5 and C1 L2; H5 embeds in C4; smoothness then comes from step 9, not from parabolic smoothing | PROVED |
| 9 | uniqueness in the P1 class | text Lemma uniq; `Uniqueness.lean:302, 667` is the same Gronwall argument in Lean | PROVED (Lean core) |
| 10 | Prop P1: `T* > t96`, same curve | cases A and B are complete. B: bounded bending energy gives `T* = infinity`, but `sigma >= (2 pi/L0)^4 t` is unbounded. Uses item 4, not step 3: no circle | PROVED |
| 11 | P1 to P2 gauge change (switch) | `switch.py:112-260`: Taylor model with remainder, error ball `n^j`, length factor, normal-graph identity; foot-point condition asserted (`3 k abs D < 0.0099`); IFT contraction 4.2e-9 and `inside_apriori = true` in `switch_s2.json`, asserted by `t1clock.py` | PROVED WITH FIX (F-2) |
| 12 | graph is global on the closed curve | the 1902 cells run from x = 0 to the base end 460.2965; the sine series continues past the end as the mirror image, and symmetry fixes the foot at the axis | PROVED |
| 13 | P2-a (a),(b): local structure, uniqueness of the path | normal coordinates over a base with angle in C5 are C4; IFT with `mbar norm E <= 1.04e-4`; uniqueness by open and closed coincidence set | PROVED |
| 14 | P2-a (c): bounds on the bootstrap set | Theorem P2 Steps 2-6 | PROVED modulo F-5 |
| 15 | P2-a (d),(e),(f): limit, closed, open | Lipschitz `ln lambda`, `c`; Arzela-Ascoli, then the foot-point IFT upgrades to C4 since `abs(k e) <= 1.743e-3` [cert]; the box margins are fixed and strict | PROVED |
| 16 | base only continuous in tau at slab ends (their Remark) | only Lipschitz dependence and a.e. differential inequalities are used, and `t` is increasing | PROVED (remark can be closed) |
| 17 | Prop P2: `T* > t(27.15)` | bounded bending energy on P2 (Lemma kP2) against the Lean criterion. chi = 1 only up to x = 31.24907, not 31.25; the ranges still overlap from 30.25 | PROVED (wording) |
| 18 | good time tau* exists in slab 180 | mean value over the slab, `D2 <= 9.40e-12`. Only the fifth-derivative datum of (H5) needs it. Cert4 is existential, so one tau* is enough | PROVED |

## 4. The P1 enclosure (item 7): hypotheses against the code, and a shorter proof

`S4/t3/slab.py`, function `validate_slab`:
* **Norm and set:** componentwise. `u = xbar + G rho + beta`, `abs rho_j <= w_j`, `abs beta_n <= box_n` for `n <= Nc = 4M`, `<= T n^-6` beyond.
* **Residual:** degree `3K` in time and `3M` in space, evaluated exactly on `3K+1` nodes. N(u) is cubic, so nothing is dropped.
* **Isolation:** `rhs[n] < Zsa[n]` for every `n <= Nc` in ball arithmetic, with `rhs = max(a, e^{-lam h} a + phi F)`. The Duhamel bound is monotone
  between its end values, so this maximum covers the interior of the sub-interval. Mode 1 (`lam = 0`) uses `phi = Delta`.
* **Tail:** `F.p >= 4` is enforced, so `n^{6-p}/lam_n` decreases for `n > Nc` and the check at `Nc + 1` covers the tail. Strict.
* **Block step:** intra-slab absorption is added to `rho` and `etacap` is verified strictly, otherwise the slab is redone. The propagator defect,
  the initial mismatch `P(0) - G` and the truncated coefficients are all in the forcing. A new block column enters with `rho = 0`.
* **Restart:** the exact 128-bit centre is kept and its radius is added to the box.
* **Clock, length, X0:** exact Chebyshev algebra with an error term that includes the quadratic and tail parts.

I found no unsound rounding: float products are used only on nonnegative sums, inflated by 1e-12 or more. T3_DESIGN section 6 (Galerkin limit) is
complete.

**Shorter argument (F-6), which removes the Galerkin limit.** The Lean flow already exists and is smooth, so an a-priori bound is enough.
Let `v` be the smooth solution in the P1 gauge on a compact interval `[0, s]`, starting in the certified set.
1. By smoothness `abs v_n(r) <= C n^-7` uniformly in `r`, and the Fourier equation holds with absolutely convergent sums.
2. Let `r*` be the largest time up to which all the bounds `Z_n` hold. For `n > C/T` the bound `T n^-6` is never met. The other modes are finitely
   many and continuous.
3. On `[0, r*]` the Duhamel estimate and the certified strict inequalities give strict bounds at `r*`. So `r* = s`.

This gives the enclosure *for the Lean flow* directly. It needs neither existence of the Galerkin limit nor the L2 uniqueness lemma, and Prop P1
keeps only case B. It is also the right Lean target (see CERT4_SPLIT.md).

## 5. The three missing steps

**F-2, base mismatch at the switch.** `switch.py:28, 114` loads `t1/polished_v2`. Theorem P2, the residuals and T8 use
`khat = ktilde + (a1/ell) B(x/ell) + (a2/ell^2) B'(x/ell)`, supported in `0.6 <= x/ell <= 0.8` (`p2/t6c/slabc.py:4-6`). No text or stage adds the
difference. The bases agree for `x < 0.6 ell`, so constraints, IFT, A and B do not change. `checks/se_switch.py` bounds the rest [cert, apart from
the first-order graph factor, taken as 2]:

| | switch | with correction | typed input |
|---|---|---|---|
| F_0 | 3.744e-23 | 3.753e-23 | 4e-23 |
| F_1 | 2.4474e-22 | 2.4795e-22 | 3e-22 |
| F_2 | 4.714e-19 | 4.775e-19 | 5e-19 |
| F_3 | 3.1813e-15 | 3.2002e-15 | 3.4e-15 |
| Y | 6.20311e-13 | 6.20312e-13 | 6.21e-13 |

All pass. Caution: this needs the subdivided bound `abs a2 <= 1.25e-15` on slab 2 (`se_direct.sharp`). With the crude whole-slab bound 5.5e-13
that sits next to it in the same file, the check fails.

**F-3, cone centres.** `coneCentres = vartheta '' [300, 380]` uses the ray coordinate (`Defs2Families.lean:158`). Stage `t9_lemmaO_v33_arb.py`
certifies hand-off radius in [300, 380]. At ray coordinate 380 the radius is about 380.2 and the arclength about 382.5; the typed row ends at 382.6.
`checks/cone_ray.py` repeats the stage's position enclosures and selects cells by ray coordinate, over all of slab 180 and with the error box: every
cell is among the row's centre cells, in all 8 rows [cert; 25 s, 134 MB]. The jet rows cover it too: the support ends at radius 531, and
380.2 + 150 + 0.43 is below that. The far family (centres at ray coordinate 490 or more have radius 490 or more) and the K4 cylinder (centre 200, row
[200, 210], whose larger unit 52.5 dominates 50) are covered as they stand.

**F-4, (H1) for the true curve.** Lemma H1(iv) and `t9h/clam.py` bound the shift of `(x_c, lambda, alpha)` by a linearised IFT and do not say why the
true curve has an *exact* zero, which `h1_constr` asks for. Argument:
Let `F_b`, `F_t` be the constraint maps of the base and of the true curve, `p_b` the certified base zero (Krawczyk), `delta = F_t - F_b`. By
Cauchy-Schwarz `abs delta_j(p) <= 1.01 (1 + t) norm(f_j) Ybar` for *every* p in the parameter box. Let `M(p)` be the average of `DF_b` over the
segment from `p_b` to `p`. It is continuous in p and lies in the enclosed matrix [M], which is invertible. A zero of `F_t` is a fixed point of
`p -> p_b - M(p)^{-1} delta(p)`. This is continuous and maps the closed box of half-width `C_* Ybar` about `p_b` (about 1e-11) into itself, so by
Brouwer a zero exists, with exactly the bounds of `clam.py`. No derivative of `F_t` is needed.
Owed: `clam.py` encloses [M] on `P_hull`; rerun it on `P_hull` widened by 1e-10, so the small box is certainly inside. The factor 1.01 in the transfer
of the *full* norm Lambda (which contains third derivatives) is a one-line hand estimate. It has large room: the bound stays below 5e-8 up to
`Ybar = 1.12e-9`, so the error coefficient could be 1000 times larger.

## 6. Cert4 clause by clause (with the tip at pi)

"Uniform" means for every tau* in slab 180. "Good" means at the good time only.

| clause | source | range | verdict |
|---|---|---|---|
| `signs` | `gamma0_final.json`, C(lo) = 1.62e-23, C(hi) = -1.63e-23 | - | PROVED |
| `0 < t1 < T*` | `t1clock.json` [4.597857477, 4.597858615]; item 17 | uniform | PROVED |
| `lam <= 6.75e-5` | lambda1 at most 6.7401e-5 (`step3nl_v4c_premises/PREMISES_REPORT.md`; room 0.147%) | uniform | PROVED; thin, assert it in a pinned stage |
| tip chart, `tip0` | GS_tau1 on abs x <= 60.25; symmetry gives X(0) = 0 | uniform | false at 0, PROVED at pi (F-1) |
| ray chart, `link`, `dir` | `AUDIT_H4/h4_true.py`: angle to the ray at most 0.1279, ray coordinate increasing, covers [14, 700] for the true curve; at y = 14 the tip-chart arclength is about 16.3, below 60 | uniform | PROVED |
| `h1_constr` | section 5, F-4 | uniform | PROVED WITH FIX |
| `h1_alpha`, `h1_Lam` | 1.1740e-4 < 1.5e-4; 2.29e-8 < 5e-8 | uniform | PROVED |
| `h2`, `h2f`, `h3` | arb rows and error constants; margins x27, x3.19, x15.7 (in Ybar) | uniform | PROVED modulo F-5 |
| `h3_K4` | 5.6e-3 < 0.06 | uniform | PROVED |
| `h5` cone and far | jets, slope, L2 data and H1 graph | uniform | PROVED (F-3) |
| `h5`, integral of the squared fifth derivative | `h4loc_v33`, `h4far_v38`, needs `D2(tau*)` | **good** | PROVED |
| `far_end` | `thetaend = 0`: half a period from pi, the axis point `alpha = 0` | - | PROVED at pi |
| `HandOffFar` | see below | uniform | PROVED |
| `h6` | item 4 | - | PROVED (Lean) |
| `gs_ku`, `gs_du` | 6.52e-3, 0.0542 | uniform | PROVED |

**HandOffFar, the parameter against arclength step** (previously "by hand", not written). The foot map from base arclength to circle parameter
`x -> theta(x)` is continuous and strictly decreasing from pi (x = 0) to 0 (x = ell), because its derivative has constant sign when
`abs(k e) < 1`. The true ray coordinate is increasing in x on the certified cells and passes 700 before x = 730. So `vartheta(y) = theta(x(y))` with
x increasing, `0 < x(490) < x(700) < 730 < 356244 <= ell`, hence `0 < vartheta(700) < vartheta(490)`, which is the claim
`vartheta 700 in uIcc (vartheta 490) 0`. The witness is ours to choose, so no uniqueness of ray charts is needed.

## 7. Minor items
* State once in `C1_identification` and in the paper that the tip is the image of `p = -1` (`alpha = pi`); `p = 1` is only the gauge base point.
* Lemma kP2: "x <= 31.25" should read "x <= 31.249".
* Remark C1:rem:C1 can be closed (item 16).
* Theorem 4 says every bound holds "for every tau* in slab 180". The fifth-derivative datum holds only at good times.
* `SCOPE_CERTA` lists `cdf_symmetric` as input for the symmetry about 0; after F-1 the symmetry used is about pi.

## 8. What I did not check
P2 Steps 2-6, Lemmas 4a-4c, F, B, J, N3' (read, not re-derived); the T7 coercivity code; the T6 engine; numerical values not named above; Lean by
compiling.
