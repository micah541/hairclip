# Summary: how to bring the last big hand proof into Lean

**The task.** Between Fourier time t96 and the hand-off, step 4 shows by hand that the true curve stays extremely close to a stored numerical curve (the "base").
Formalising that text as it stands was estimated at 20,000–50,000 Lean lines.

**The proposal: a different proof, not a translation.** Today the difference between the two curves is measured as a normal graph. That gives a hard equation, three
adjustment parameters, eight energies and long bookkeeping. I propose to compare the *tangent angles* of the two curves, as functions of arclength from the tip.
Our Lean code already produces this description from the flow. The equation becomes short (cubic, with one integral), only the scale has to be adjusted, and two or three energies with one weight suffice.

**Does it work?** Float tests say yes so far:
- the linear part has exactly the known eigenvalues of step 2;
- one fixed weight gives decay at rate 0.058 on all nine stored base slabs tried (the present proof has 0.045);
- one high-derivative energy is enough, and the residual of the stored base is small enough at the basic level.

These are floating-point tests by one person, not certificates.

**The three parts.**
1. *Switch:* the curve at t96 has small angle error against the base. A table comparison; short.
2. *Energy theorem:* small error at the start and certified numbers about the base imply small error at the end, or else the flow stops early with bounded energy (a case already handled).
3. *Transfer:* a curve that close to the base at one fixed time satisfies all hand-off conditions of step 3. This is now the largest part.

**The base** has 1.7 million long numbers and stays outside Lean. The theorem will say "there is a base with these certified properties".
The "for every function" spectral statements are replaced by a pointwise matrix inequality on finitely many cells, the method already in Lean for the `theta` field.

**Size.** 11,000–22,000 lines in total, about half of it in part 3. The lemma that turns the Fourier part P1 into finite data is separate: about 2,300–4,600 lines and one rerun of P1 (about 6 hours) that stores more data.

**What could stop it.** Three checks come first, about a day each: the matrix certificates in rigorous arithmetic; the complete error budget up to every hand-off condition
(the tightest item has only a factor of about 2 in one variant); and a Lean test of the basic energy identity.

**Main risk.** Part 3: many separate conditions, and no short cut found. Also, this is a new argument: it needs a written proof and an independent review before Lean statements are fixed.
