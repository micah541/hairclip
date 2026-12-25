# P2B log (resumable): unit T of P2KL/BASE_LINK.md. Lean: Hairclip/P2B/ (new files only), compile with lq_hc.sh only.
Statement: for every `D : SlabData` with `Mesh D s` on [-1,1], the functions th, thT := d/ds th (factor 2/(b-a) for tau) are a `P2.BaseSlab`.
Files: Family.lean (abstract families: chain rule, gluing at a moving knot, reflection, polynomials, primitives),
Time.lean (coefficients smooth in s; kB, thB are such families), Slab.lean (P2.BaseSlab in tau; needs P2/Slab0.olean of P2L1).
For P2KL, P2L1: I only import your files; nothing of yours is edited.

## Dec 24, evening
- Family.lean, Time.lean, Slab.lean: rc=0.  `SlabData.treg`: all fields of `P2.BaseSlab` (local copy `TReg`, same names and statements) for `th tau j x = D.th (q tau + r) j x`,
  `thT = q * D.thT (q tau + r) j x`, `D.thT s j x := deriv (fun r => D.th r j x) s` (so the time field `der` is a theorem about the derivative, no second formula).
  Hypotheses: first knot 0, all steps positive on the slab, 19/10 l <= X <= 2 l; `X_exists`: such X exists when l changes by at most 20/19 on the slab (C0).
- Inst.lean (`BaseSlab` itself) waits for the olean of P2/Slab0 (P2L1).
