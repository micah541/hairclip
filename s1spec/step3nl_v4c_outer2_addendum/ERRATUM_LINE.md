# Erratum line (for the next erratum round; not applied to any .tex)

**(A) Step 5, outer annulus, level 2 (outer_L2.py:100, :210; found 28 Nov 2026, D1_L2 fork D3 / ROUTE_OUT2).** `fix13_v37chain/t2_A/rigor/outer_L2.py:100`
omits the Leibniz factor $4^p$ of $\varepsilon=e^{-4s}$ in the integrated-by-parts level-2 outer class weights ($c_0=A(v\cdot\mathrm{mult}\cdot co)$; correct
$4^p$ as in `ramp_rep.py:132`), and l.210 evaluates (T5) as a sum of two sups instead of the stated sup of the sum. As coded the level-2 class
sups (0,2), (1,2), (2,2), (2,3), (2,2,2) are too small; with $4^p$ and the chain's parameter rule $\kappa^o_{2k}$ would be $\times1.0788,\times1.0790,\times1.0025$.
The pinned values (and SAlit $\kappa_{2k}$) remain valid: the addendum certificate `step3nl_v4c_outer2_addendum/out/outer2_addendum.json` (e7f369c2) recomputes
them with $4^p$, (T5) as stated, and $\mu_{02}=131/20$, $\mu_{12}=463/100$, $\delta_{(2,4)}=423/10000$, chain $\mu=131/1000$, $\delta_{T5}=9.3\cdot10^{-6}$
(reserve used $0.24952\le\frac14$): $\kappa^o_{2k}\le0.99930,0.99916,0.98378$ of the pinned values [cert]. No constant of Theorem A changes.
