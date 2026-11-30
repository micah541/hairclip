# Proposed text for lemmaS_A Step 5 (A:sec:outer), level 2 — for the next text round (no .tex edited)

Base: `writeup/lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex` l.258–286. Numbers [cert] from `step3nl_v4c_outer2_addendum/out/outer2_addendum.json`.

1. In "Cutoff parts on $O$", after "...one integration by parts (T4; asserted $m\le1$).", insert:

   > In each integration by parts the derivative falls also on $\varepsilon=e^{-4s}$: with $D_q=(d/ds-1)^q\,\mathrm{rem}_m$,
   > $\frac{d^d}{ds^d}[\varepsilon\omega\,\mathrm{rem}_m A]=\varepsilon\omega\sum_{p+q+u=d}\frac{d!}{p!\,q!\,u!}(-4)^pD_qA^{(u)}$ \tS\
   > (\fn{R_OUT2/tools/leib_check.py}); the class weights carry the factor $4^p$ (as on the ramp, Step~3).

2. Lemma T (T5): keep the statement; make the constant explicit:
   > (T5) $\int\vartheta_*z_3^2\le\delta'a_o\int\Theta z_4^2+\sup_O\big[\vartheta_*^2/(4\delta'a_o\Theta)+|\vartheta_*''|/2\big]\,\Nb_2^2$ (one sup of the sum).

3. Class table, level-2 rows (contributions to $\kappa^o$):
   - $(0,2)$, $(1,2)$, $(2,2)$ T2: "$\le1.2\cdot10^{-7}$" → "$\le1.5\cdot10^{-7}$" (class sups $1.90\cdot10^{-9}$, $1.69\cdot10^{-8}$, $1.46\cdot10^{-7}$);
   - $(2,4)$ T3: "$6.9\cdot10^{-7}$" → "$7.1\cdot10^{-7}$" ($\delta_{(2,4)}=423/10000$);
   - $(2,2,2)$: $1.0\cdot10^{-6}$ (unchanged, $1.02\cdot10^{-6}$); $(2,2,3)$: $5.8\cdot10^{-8}$, $8.0\cdot10^{-8}$ (unchanged).

4. Replace the reserve sentence and the result by:
   > The reserve is allocated among the T3 classes and the $(2,3)$ chain ($\sum\le\delta_o$ asserted): level 1 as before (used $0.2498$);
   > level 2: AM--GM parameters $\mu_{02}=131/20$, $\mu_{12}=463/100$ for the mixed pairs, $\delta_{(2,4)}=423/10000$, chain $\mu=131/1000$,
   > $\delta_{T5}=9.3\cdot10^{-6}$, used $0.2495$ of $\frac14$ \tC\ (\fn{step3nl_v4c_outer2_addendum}). Result: $\oh_j=\sum_k\kappa^o_{jk}\Nb_k^2$ with
   > $\kappa^o_{20}\le6.2269\cdot10^{-9}$, $\kappa^o_{21}\le3.9112\cdot10^{-8}$, $\kappa^o_{22}\le1.22138\cdot10^{-5}$ \tC, below the values
   > $\kappa^o_{2k}$ used in the assembly (\kapOtwotwoV\ etc., pinned \fn{outer_L2.json}); $81\%$ of $\kappa^o_{22}$ is the $(2,3)$ chain.

5. Records sentence (new): "The pinned \fn{outer_L2.py} run omits the factor $4^p$ and evaluates (T5) as a sum of sups; its level-2 values are
   certified as upper bounds by the addendum stage (erratum)." The level-1 and level-0 text is unchanged.
