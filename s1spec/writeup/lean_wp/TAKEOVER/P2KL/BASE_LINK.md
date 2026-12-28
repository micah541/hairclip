# How the final theorem refers to the step-4 base (Dec 24)

## 1. Reflection: exact, by construction
The program (`step4/t1/rep.py`, `t6/base.py`) stores the curvature at one time as a spline with C4 joints: at every knot it stores the derivatives of order 0-4.
The unknowns "k'(l)" and "k'''(l)" do not exist: `rep.py` sets them to the constant 0 (`fixed = {(N,1): 0, (N,3): 0}`), as it does for k', k''' at the tip.
The derivative of an element at its end equals the stored nodal value identically in the data, so k'(l) = k'''(l) = 0 is an identity:
for every slab, every time in it, both sides of every joint between slabs, whatever the stored numbers are (also for every choice inside the stored balls).
The length normalisation plays no role: the last knot is l itself.
The fifth derivative of k is not continuous, neither at l nor at the other knots. Nothing uses its continuity (`P2.BaseSlab.jet6` asks for a right derivative).
**Lean:** `P2K/Spline.lean`: `ej_zero_eq` (element = Hermite formula of the program), `kB_jet` (reflected curvature C4 on the whole line), `kB_at_end`, `thB_refl`.
`P2K/Base.lean`: `SlabData.fixed`.

## 2. The base object
### Sizes
Slabs 2-180: 840 to 1197 unknowns per time node, 9 nodes: 1,653,696 numbers of 128 bits, about 26 MB binary, about 70 MB as Lean text. 77 % are balls with radius > 0, not single numbers.

### Options
(i) Concrete Lean definition from the data: 70 MB of source, and no gain. The certificates would still be checked by a program outside the kernel, and the theorem about the flow does not mention the base.
(ii) One existential premise. **Recommended, in the following sharper form.**

### Recommendation: one existential over the finite data, functions by a Lean formula
`SlabData` (`P2K/Base.lean`): knots, coefficients in s of the nodal unknowns, of l and of ln lam. The functions `x, l, lam, v, k, th, c, the` are defined from it by the formula of the program.
One premise for everything:

    def BaseCert : Prop := ∃ D : ℕ → SlabData,
      (∀ i, 2 ≤ i → i ≤ 180 → ∀ s, -1 ≤ s → s ≤ 1 → SlabData.Mesh (D i) s) ∧
      CoerCert (fun i => (D i).k) (fun i => (D i).c) (fun i s => 19/10 * (D i).l s) ∧ C1 D ∧ C3 D ∧ C4 D ∧ C5 D ∧ C6 D ∧ C7 D

- `D` is bound once, so all certificates are about the same base. No certificate may introduce its own existential for the base.
- The structure facts are theorems about every `D` with increasing knots (`Mesh`: t0 = 0 and all steps > 0, finitely many interval tests), not premises.
- The numbers are real numbers, so nothing has to be said about balls: the witness is the midpoint of each stored ball, with the time nodes of `t6/base.py`.
  The conclusion of the final theorem does not contain `D`; that a different base might also satisfy the premise is harmless.
- Coefficients are taken as powers of s. The program uses values at 9 time nodes; this is a linear change of the witness and is not part of the statement.

### What each program must then certify
Its enclosures must contain the functions of the ONE witness. Two readers are in use: `t6/base.py` and `STEP4_RECHECK/mybase.py`.
`scripts/same_base.py` [cert] checks: the time basis of the first lies in the coefficient balls of the second (0 of 81 outside), nodal and bubble norms are equal. Both read the same stored balls and the same 41 tip knots.
So one witness serves both. Any further reader needs the same test.

## 3. What is proved and what is owed, against CERTS_v3 section 0
| | status |
|---|---|
| R1 th: Jet 5, th 5 with bounded measurable right derivative th 6 | theorem `SlabData.fixed` (on all of R, so on every fixed [0, X_i]) |
| R3 th 0, 2, 4 = 0 at x = 0; th 2, 4 = 0 at x = l | theorem |
| R4 reflection, l > 0; lam > 0 (it is an exponential) | theorem (`refl` holds for all x) |
| R1, R2, R3 for the time derivative thT; joint continuity | **owed**, unit T below |
| P2.BaseSlab.lX, Xl: one X_i with 1.9 l ≤ X_i ≤ 2 l on slab i | needs max l / min l ≤ 20/19 = 1.0526 per slab; largest end ratio 1.0385 (slab 5) [float]; certify as a field |
| R5 joints | numeric, C1(6) |

**Unit T (time derivative).** Define `thT s j x := deriv (fun r => th r j x) s`: no second formula, no freedom. To prove for all s in a neighbourhood of [-1,1] (the steps stay positive there):
1. elements, knots and nodal values are smooth in s (cube root and square root of positive numbers);
2. gluing: two families that agree to order n on a moving knot x = c(s) have equal s-derivatives of order ≤ n-1 there. Proof: the difference d_j satisfies |d_j(s, c0)| ≤ sup|d_{j+1}| |c0 - c(s)| = o(s - s0).
   At a fixed x the glued function is then one of two functions with the same value and the same derivative at s0, so it is differentiable;
3. continuity on the two closed sides of the knot.
Estimate 400-600 lines. Factor dt/2 between s and tau: CERTS_v3 section 0.

**Not covered by this:** the element data are read by a Python program; that its enclosures are enclosures of the formulas in `Base.lean` is a reading check (formulas compared line by line here; `ej_zero_eq` proves the element formula).
