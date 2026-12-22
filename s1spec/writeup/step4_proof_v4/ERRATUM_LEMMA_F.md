# Erratum to step4/t8/LEMMA_F.md, section 1.5 (22 Dec 2026)

`LEMMA_F.md` itself is not edited.

**Printed:** "so e in W^{7,inf} and v in W^{6,inf} on the far field".

**Correct:** e in W^{6,inf} and v = e' in W^{5,inf}.

**Reason.** The base curvature k has k in C^4 and k^(5) in L^inf, and the true curve is smooth. The formula for e'' in terms of the two curvatures contains the term k' e e'/(1 - k e). So e'' has only the regularity of k', that is W^{4,inf}, and in general no more.

**Effect: none on the lemma or on any number.** The identity (I_j) contains w_i = d^{i+1} e for i <= j+2 <= 5, that is, derivatives of e up to order 6, and derivatives of k up to order 5. All are bounded. The identity must be read in the weak form of section 6, 2 int (T_j w_j)'' d^{j-1}(.): two derivatives are moved off the equation. The density argument of 1.5 then works by mollifying in x. In strong form, level 3 would contain d^8 e, which need not exist.

**Where it is stated correctly:** `step4_proof_v4.tex`, Theorem P2, Step 1 ("Regularity"); `C1_identification_v45.tex`, Lemma P2-a. The same false exponent is in `step4_proof_v3.tex` and `C1_identification_v44.tex`. Found by the referee review `R_TEXT45/REVIEW.md` (m-1).

Status: hand argument, checked by the review; not machine-checked.
