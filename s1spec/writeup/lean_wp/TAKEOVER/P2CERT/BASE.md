# The base: definition (one page)

**In Lean:** a family `D : ℕ → P2K.SlabData` (`lean/CWFlow/Hairclip/P2K/Base.lean`), slabs i = 2..180, slab coordinate s in [-1,1]. It is bound once, in `BaseCert` (`P2NEW/CERTS_v3.md`, section 0). Nothing below has to be typed into Lean; it says which witness the programs used.

**Files (read only, hashes in `out/check.json`)**
- `/home/claude/s1spec/step4/t1/polished_v2/slab_XXX.pkl`, XXX = 002..180: `Yn` = unknowns at 9 time nodes, as balls (radius ≤ 4e-32).
- `/home/claude/s1spec/step4/p2/out_v42/tip_knots.json`, field `xtip`: the 41 knots x_0 = 0, .., x_40 = 40 (doubles, exact). They are not recomputed on the machine.
- Reader: `step4/t6/base.py` (class `SlabBase`), called by `scripts/common.py`.

**The functions**
1. Time: τ = slab start + (dt/2)(1 + s), dt = 5404319552844595/2^55. Every unknown is the polynomial of degree 8 in s through its 9 nodal values; nodes: s = -1 and the 8 Radau numbers of `base.py` (60-digit dyadic numbers).
2. Unknowns: l~, ln λ~, scaled derivatives of the curvature of order 0-4 at the knots, two interior coefficients per element.
3. Knots: x_0..x_40 fixed; then 40 (1 + C_j l~³)^{1/3}; the last one is l~.
4. On an element the curvature κ~ is the polynomial of degree 11 in x with these derivatives at both ends plus the two interior terms. κ~', κ~''' = 0 at x = 0 and at x = l~ (stored as constants). κ~ is C4; κ~''''' jumps at the knots.
5. θ~(x) = ∫_0^x κ~ (Lean `th`, 0 at the tip); in C6 the angle is θ~ - π/2. Beyond l~: reflection. c~ = -(κ~''''(0) + K0² κ~''(0))/K0.
6. τ_a: slab 2, s = 982986695892350/2^50. τ_f: slab 180, s = 1.

**The witness is the midpoint of every stored ball.** Programs that compute with the balls (C0, C1, C3, C5, C6, C7) contain it; C1(6) uses the midpoints themselves.
`P2KL/scripts/same_base.py` (run Dec 24: 0 coefficients outside, norms equal) shows that the time basis of this reader lies in the balls of the second reader (`STEP4_RECHECK/mybase.py`, used for C2). So C0-C7 and C2 speak about the same D.

**Not checked by a program:** that `base.py` evaluates exactly the formulas of `P2K/Base.lean` (compared by reading, `P2KL/BASE_LINK.md` section 3).
