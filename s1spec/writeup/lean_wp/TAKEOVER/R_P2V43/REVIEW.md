# Review of the P2 repair (step4/p2/v43) and of unchecked parts of step 4

**Verdict. The repair is sound: it closes H1 and the omitted-term gaps, with nothing blocking.** One new finding on reproducibility (B-1) affects the stored base, not the estimates.
Labels: [C] exact or interval arithmetic in my scripts, [F] float recomputation with own code, [R] read / hand-derived only.

## 1. The repair
- Pointwise e''' box on the ramp y<22 [R, rederived]: it is no longer assumed. The excess over the reference box enters the ramp majorants at most quadratically, is bounded by t^4/4, and is integrated in time through V_2 (uniform) and V_4 (dissipation). V_4 is controlled from the switch by mu eps_I V_2(tau_a)^2 <= Lambda(tau_a). The order (Y) -> Lemma J' -> F_0..F_3 -> boxes has no circle. On y in [22,28], e''' comes from F_2, F_3.
- Lemma L4, Lemma str, Lemma J', Lemma res, Lemma id (commutator, c1''+2c0', c0'') [R]: each line rederived; code and text agree.
- Closure [C given the published term list]: exact-rational LDL^T is positive on 25/25 intervals, min rho_c 0.04492. I rebuilt all pair coefficients from the lemma constants: agreement 2e-12. (`r1_closure.py`)
- Constants G1, q_0..q_3, G3, c_c, c0'' [F, 8 slabs, own quadrature]: script values are >= mine, by x1.00 to x1.17. (`r2_lin.py`)
- Lemma J', excess, amplification [F, own program, slabs 2-180]: J_m agree to about 2e-5; excess shares mine 1.0e-7 / 6.2e-7 / 7.5e-6 / 8.8e-8, script 1.0e-7 / 7.6e-7 / 9.3e-6 / 9.2e-8; the A-part of sqrt F_j is script/mine in [1.0000, 1.0095]. So 9.3e-6 is confirmed as an upper value. (`r3_camp.py`)
- Level 4.175e-14 (room x24 to Ybar): formula read, not recomputed [R].
- Downstream [R, files compared]: the overlay used the new amplification (same numbers as amp43.json; metadata and last-digit differences only); 34 stages rc = 0; no pass flag changed; H1/clam, t1clock (t1, alpha, sqrt Lambda, lambda1) have no changed transitive input. Largest change is 8.2% (H4 cone error), then -7.6% on far H4 margins; both keep large room. n3_b1 depends on the amplification only through the |e| box, which n3boxes re-verifies.
- F-4 (Brouwer) [R]: the argument is right. The hand factor 1.01 is not proved for third derivatives, but the whole error term could grow x1125 before sqrt Lambda reaches 5e-8, so it cannot matter [F].
- F-2 (factor 2) [F/R]: the (SE) correction at slab 2 is a1 = 1.9e-18, a2 = 4.5e-16 (own Newton solve); its energies are many orders below the room. The factor cannot matter.

## 2. Findings
**B-1 (medium; reproducibility, not an estimate). The store polished_v2 does not determine the base.** The tip knots `xtip` are not stored; `rep.Mesh` recomputes them with numpy powers, which round differently by platform. On this machine knot 1 is 18 ulp and knot 23 is 1 ulp off the original values.
- Evidence: from the proof-tree store on this machine the turning defect is 4.3e-17, against a certified 2.2e-20 (slab 40), and at 7 of 14 sample points r lies outside its certified hull. An integer fit against the kit store (re-polished here) recovers the original knots exactly (fit residual 2e-13). With them the defect is 7.9e-21 and every r, V~ is inside its hull (`r7*.py`, `r8_knots.py`, `xtip_fit.json`).
- Size [F, slab 180]: curvature and derivatives differ by <= 2e-12 (x<1) and <= 1e-17 (x>=1), theta by 4e-17, position by <= 6e-12 (at x = 2e5). Far below every hand-off margin.
- Consequence: certificates made on the original machine and on kits (re-polished locally) are each consistent. Anything run here from the proof-tree store used a slightly different base: v33 h2f and M9, the v39-v41 reruns that load the store, and in v43 nlterms43, clam_wide and the Lemma O reruns. Formally these certify another curve.
- Fix: store the 41 knots (xtip_fit.json), have Mesh read them, pin them, rerun those stages. The kit runs are unaffected.

**M-1 (minor).** `switch.py` energies() uses (1+x^2)^-2 for V0, V2 instead of the larger flattened W_inf (up to x1.65 for x > ell/2). Effect on Y(tau_a): 7e-9 relative [F]; 6.2032e-13 stays below 6.21e-13. Needs one sentence. The F_j weights do cover flattening. (`r4_switch.py`)

**M-2 (records).** v43 is not pinned; the 1.01 and 2 deserve the "room" sentence above rather than a claim.

## 3. Parts never independently checked before
| item | status | how |
|---|---|---|
| Base continuity across slabs | verified [C, sampled points] | 47 joins incl. all remeshes: jumps <= 1.4e-27 in k..k'''' and 1e-28 in ell, c, t; no energy jump (`r5_joins.py`) |
| Residual r and (SE) correction | verified at points [F, 160-bit] | own quadrature, own a1, a2, time difference: r and V~ inside certified hulls at 56/56 points, slabs 2, 40, 120, 180 (`r6_resid.py --fit`) |
| n3forms, n3qforms, D(N), weak (M) form, Q split | verified [F, 900-bit random points] | own Taylor evaluation of the graph operator, 18 identity groups, error <= 1e-77 (`r9_forms.py`) |
| Lemma 4c, 55 terms | not falsified [F]; E0/E2/I0/I2 terms read, suprema not re-certified | 230 random wave packets, slabs 3 and 100: actual/bound <= 2.1e-3; linear E2, I0, I2 also below their bounds (`r10_closure_sample.py`). E0 linear part (constrained coercivity) not sampled |
| Switch lemma | verified in part [F] | Lambda_e, F_j re-summed from the per-cell bounds agree; the per-cell bounds and IFT step read only |
| t9 chart | verified [F] | 40 random points: identities exact, 0/160 remainder violations |
| t9 windows | verified in part [F] | own E_0..E_3 at y = 253: 1.46e-8, 5.00e-8, 1.60e-7, 4.37e-7, below the arb values 2.99e-8, 7.96e-8, 2.19e-7, 5.52e-7; fitted alpha -1.125e-4 is compatible with the certified interval. Shells not recomputed |
| h4loc | read only [R] | leading term re-estimated by hand (1.76e-4 against 1.774e-4) |

## 4. Not checked
The certified suprema of Lemma 4c and of n3far; the constrained coercivity certificates (T7); Lemma F's c, k, r, d constants (cconst); P1 ball norms and the switch IFT; H1 orthogonality integrals; hand-off shells; the level computation; LaTeX; any Lean.
