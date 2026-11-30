# WP-27b report: RC4 review fixes F-1, F-2, F-7 for (P3′)

Date 26 Nov 2026 (23:20–23:31 PT). Repo `agents/lean/CWFlow`, new files only in `CWFlow/Hairclip/P3/` (4 files, 420
lines), **uncommitted**. The 19 WP-27 files and `LemmaO/` are unchanged (19/19 hashes = `WP27/snap/SHA256SUMS`).
Every file was compiled through `lq.sh … 4000`, rc=0, 0 errors, 0 warnings in the final runs (`logs/*_2.log`,
`AllWP27b_1.log`). No sorry, axiom, native_decide, implemented_by or maxHeartbeats. `int_lint`: 0 hits in 4 files.
Light: the closure of `AllWP27b` is 2896 MB with heavy=[]. 17 `#guard_msgs` axiom guards, all
`[propext, Classical.choice, Quot.sound]`.

## F-1 (`P3/LimitSmooth.lean`)
* `P3_limit_smooth_statement` / `_holds`: given `P3Hyp` and `a < c < d < b`, **any** family `G j` of uniform limits
  of `∂_x^j h(t,·)` on `[c,d]` as `t ↑ T` has `ContDiffOn ℝ ∞ (G 0) (Icc c d)` and
  `iteratedDerivWithin j (G 0) (Icc c d) x = G j x` on `[c,d]`, i.e. `g_j = g_0^{(j)}`.
* `P3_limit_exists_statement` / `_holds` (`c ≤ d`): there is a family of limits with `HasDerivAt (g j) (g (j+1) x) x`
  at every `x ∈ [c,d]`, `g 0` smooth there, and `iteratedDeriv j (g 0) = g j`.
* `P3_limit_smooth_of_P3`: shows the statement is not vacuous (conclusion 4 of `P3_holds` supplies a `G`).
* Proof: enlarge `[c,d]` inside `(a,b)`, then apply Mathlib's `hasDerivAt_of_tendstoUniformlyOn` on the open interval.
  The interior slice derivative is `dxk_hasDerivAt`, and limits are unique because `𝓝[<]T ≠ ⊥`.
* The statements are printed with `pp.parens` in `logs/LimitSmooth_2.log`.

## F-2 (`P3/Bridge.lean`)
* `vkap_eq_Gop`: on a slice smooth on `[−X,X]`, `v⁻¹ ∂_x κ = Gop` (`= a(h_x)h_xxx + b(h_x)h_xx²`) at every point, so
  Lemma O's `G` form of the equation and (P3′)'s `v⁻¹∂_xκ` form agree.
* `P3Hyp_of_Gop`: the `G`-form equation on `[0,T)` with (A)'s bounds gives `P3Hyp (−X) X 0 T ¼ K₂ (2K₃²+(9/4)XK₂⁴) h`,
  through `P3_corA_holds`.
* **`P3Hyp_of_graphCDF`**: from `0<X`, `0<T` and `∀ t' ∈ (0,T), GraphCDF X t' h ∧ HypA X t' K₂ K₃ h`, it gives
  that `P3Hyp`.
  * Smoothness on the half-open `[0,T)` comes from the closed slabs `[0,t']` via `contDiffOn_of_locally_contDiffOn`.
  * `dth 0 T` equals `dt t'` near every `t < t' ≤ T` (`dth_eq_dt`, by `derivWithin_congr_set`).
* `P3Hyp_of_graphCDF_closed`: one object on `[0,t₁]` gives `P3Hyp` on `[0,t₁)`.
* `P3_of_graphCDF`: the composite. From Lemma O objects it gives the conclusions of Proposition 1 on
  `[c,d] ⊂ (−X,X)` and the smooth limit (F-1).
* **Every hypothesis is bridged; none is left open.**
* Scope notes:
  * the time origin is `t₀ = 0`, as in Lemma O;
  * `0 < X` is an explicit hypothesis (`Admissible` gives `1 < X`);
  * nothing is claimed at `t = T`;
  * the bridge reads the step-3 use as "a Lemma O object on every `[0,t']`, `t' < T`". Tying this to the actual
    member, frame or B3U objects is still not formalised, as already noted in the WP-27 report.
  * RC4 F-3 (Cor 2 (B), ray window) is untouched.

## F-7, the optional `T − t₀` form (`P3/UniformShift.lean`)
The brief called this F-6; in RC4 it is F-7.
* `P3_uniform_shift_statement` / `_holds`: for fixed data and duration `τ`, one `C` serves every `t₀` and every
  solution on `[t₀, t₀+τ)` with initial slice `h₀`.
* An `example` derives `P3_uniform_statement` from it.

## `P3/AllWP27b.lean`
It imports all 22 P3 modules: the 19 from WP-27 and the 3 new ones. It carries 9 axiom guards and re-types the 6
statements.
* It is a new file because `P3/All.lean` already exists (from WP-27) and may not be edited.
* If you want the name `All.lean`, replace that file after review.

## Open
* An independent review.
* A `lake build` including P3 (F-4).
* The commit (Micah's go).
* RC4 F-4 records (source hashes in WP-27's own logs) and F-5/F-6 text and cosmetic items are not addressed here.
