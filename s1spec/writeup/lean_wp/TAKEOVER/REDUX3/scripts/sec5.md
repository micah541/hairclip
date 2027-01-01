## 5. What is still done by hand or outside Lean
(rewritten after the review R_REDUX2, F-4; completed after R_REDUX3, F-3)

### 5.0 The largest part left outside: hP1, hP2, hSigns
The premises `hP1 : P1F.P1CertF` (early phase), `hP2 : P2W6.BaseCertH` (late phase) and `hSigns : P1F.SignsF` (closure signs) of `finiteFK` are finite numerical statements that other programs check
(P1F, P1X; P2CERT, WITN3; closure.py). They were not touched in this work, and the lists 5b and 5c below describe the programs of hC1, hC2, hC3 only. For hP1, hP2, hSigns the same kinds of steps occur
(interval evaluation, witnesses, splitting of domains, transcription). In computed numbers they are the largest part that Lean does not check.

### 5a. Removed since the first version
- Square roots: Lean (`Redux3/Squares.lean`), premises `NumEITS`, `FluxShellNumS`.
- |x| <= (x^2/d + d)/2, sqrt(chi) = cos/sin, closed form of I_int, factor alpha^2 in Feps2: the rows were computed again from the Lean expression (pform.py evaluator), without these steps.
- `hCells`, `hHJW`: no premise any more. `Redux3/Quad/Final.lean` proves `CellsCertN Cells.A15.table` and `HJWCertN` in the kernel, from integers that `leafgen.py` found. Tangent planes, degree reduction,
  multipliers and the elimination test are Lean lemmas (`Quad/Core, Leaf, Cell`). The program cells.py / rdx_cells.py is not used by `finiteFK`.
- Sweeps SW_*: ball arithmetic instead of numpy doubles with a factor 1e-12.

### 5b. Steps inside the programs that Lean does not check
1. **Enclosure of S1 between and beyond the Lean nodes, and of F3** (data `S1FINE/data/prof_A.pkl`, `adj_A.pkl`), used by nearly all rows. Lean proves values of S1 at nodes (`S1Fine`, radius about 1e-19) and bounds
   for the tail; the program continues from there with interval Taylor steps (remainder by the usual a-priori box) and with the linear equation of F3.
   Lean lemma: "a polynomial p on [a,b] with defect <= d and initial error <= e stays within e' of the solution" (Gronwall), applied to stored polynomials. `S1Ex` has this pattern for S1 already;
   for S1 with finer polynomials and for the linear system of F3 it would be new data plus one linear Gronwall lemma.
2. **Witnesses exist only inside the programs**: cells of ramp_chi and HdTab, the `M i`, the `w_k`, the number n in AlphaNum, CfTab, CfCells, Nl0Num. The premises are `exists` statements; the sums and grid conditions
   over these witnesses are checked by the program in ball arithmetic. Lean: export them as rational lists; the sums and grid conditions then are `decide`/`norm_num`, and only the per-cell sups stay outside.
3. **Rewritten formulas** for ramp/core/shell of `ChartNum`, `Nl0Num` and the kernel rows of `NumUFin`: the program evaluates another formula, whose equality was shown by exact computer algebra
   (REDUX id_chart, id_nl0, id_kernel). Lean: the three identities (`ring`/`field_simp` after unfolding), or a reader that evaluates the Lean expression itself (EXPORT2).
4. **Derivatives** in alpha, h and x of explicit formulas (alin, cdr, mstrip, c3T, HdTab, AlphaNum, Feps2, tame) come from automatic or symbolic differentiation, and are used in mean value forms. Lean: `HasDerivAt` lemmas for these
   formulas, or a verified differentiation of an expression type.
5. **Small analytic steps**
   - e02.py `alin2`: the expression is affine in alpha, so the two end values suffice. Lean: convexity of |affine| on an interval (`abs_le_max_abs_abs` pattern, 10 lines per use).
   - e02.py `cf`: for the cubic coefficients the variation over the (h0,h1,h2) box is bounded by a gradient term times 1/400 (half width of the boxes). Lean: mean value inequality on a convex box.
   - chart.py (ramp): the weight W is largest at the left end of a cell. Lean: W is decreasing in x (one monotonicity lemma).
   - theta_cells.py: pivots are computed after a fixed congruence of the matrix. Lean: positivity is invariant under congruence; or store the pivots of the original matrix (the premise `ThetaPiv` itself speaks of the
     original pivots, the congruence is used only to enclose them).
   - unbounded coordinates were removed from the premises; programs use the compact charts of the Lean statement.
6. **Assignment of rows to clauses.** That row X is about clause Y is fixed in `coverage_FJ.py`; it is now tested against the exported clause at sample points (section 7), which is a strong test but not a proof.
   It disappears if the verdict is computed from the exported expression (EXPORT2).
7. **Transcription.** Formulas are parsed from the Lean text (`leanx`) or were typed after reading it. Removal: as in 6.

8. **Splitting of domains at breakpoints.** Taylor and quadrature remainders need a smooth integrand on each cell. The programs split at the joints of psi3, h2, zeta, chi, the bump end of f3 and the pieces of S1 (`base.grid`);
   that the list of points is complete is checked from the Lean text (`breaks.py`, full names), not proved.
9. **Collapse of a box to one end** when a derivative has a constant sign on it (`bx.bsup`, `numu.bnb`, `sliver_cert.py`): monotonicity from an enclosed derivative. Lean: `monotoneOn_of_deriv_nonneg` per use.

### 5c. What stays outside, or is trusted
10. **Interval evaluation itself**: ball arithmetic (python-flint), Taylor and mean value forms, quadrature remainders.
11. **Trusted software**: python-flint; sympy for the identities of item 3; the Lean kernel, with its built-in big-integer arithmetic (used by every `decide +kernel` leaf).

If every row is recomputed by a generic evaluator from the exported Lean expressions, items 3, 6 and 7 disappear. Items 4, 5, 8 and 9 become smaller but do not disappear: such an evaluator still needs a rule for derivatives,
splitting at breakpoints and monotone boxes; these would be checked once, in the evaluator, instead of once per row. Items 1 and 2 need the Lean work named there.

