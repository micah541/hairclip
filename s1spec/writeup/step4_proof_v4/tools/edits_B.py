S=[]; RG={}; INS={}
def s(l,o,n): S.append((l,o,n))
s(509,r"T8's far box $\mathbb B'$ on $x\ge30.249$",r"the far box $\mathbb B'$ on $x\ge30.249$ (this part of $\mathbb B'$ is the one with $y\ge28$, so the change below $y=22$ is irrelevant here)")
s(513,r"(linear mode $0.04713$)",r"(linear mode $0.04713$; with the strip and source terms, $0.04492$, Proposition~\ref{prop:clos})")
s(515,r"no $e'''$ box is used below $x=30.25$",r"no $e'''$ box is used below $x=30.25$")
s(517,r"T7's own (Y) level with $\varrho_c^{\rm NL}$ and $\mathrm{DN}=\mathrm{D4CUB}=0$ is $3.21\cdot10^{-14}$. ",'')
s(520,r"\fn{n3_b1.json}, \fn{amp_A1_w180.json}; statement and proof \fn{t8/LEMMA_F.md} \S1--6.",r"\fn{n3_b1.json}, and \fn{v43/out/amp43.json} (script \fn{v43/camp43.py}; with \fn{--off} it is \fn{camp.py}); statement and proof \fn{t8/LEMMA_F.md} \S1--6, with Lemma~J and the ramp as below.")
s(522,r"On $y\ge y_a\ge14.001$ we have $\zeta_\infty=1$ and $v=e'$.",r"For $x\ge16.25$ we have $\zeta_\infty=1$ and $v=e'$. The weights below start at $y_a=14$, that is at $x=16.24908$, slightly below $16.25$; the sliver $14\le y\le14.0009224$ is Lemma~\ref{lem:sliver}. In this subsection $v$ denotes $e'$ throughout.")
RG[(570,582)]=F('lemJ.tex')
s(586,r"(\fn{camp.py}: per-slab sups",r"(\fn{camp43.py}: per-slab sups")
s(601,r"for $y\ge28$ and $(\eta_1,\eta_1,\eta_F/x_{lo},\eta_F/x_{lo}^2)$ below.",r"for $y\ge28$ and $(\eta_1,\eta_1,\eta_F/x_{lo},\eta_F/x_{lo}^2)$ below. On the ramp the last entry, $\eta_F/x_{lo}^2\ge Z_b$, is a \emph{reference value}, not a bound that holds; Proposition~\ref{prop:ramp} removes it.")
s(604,r"Assume $\mathbb B'$, (SE),",r"Assume $\mathbb B'$, and in addition $x^2\abs{e'''}\le\eta_F$ on $14\le y\le22$ (removed in Proposition~\ref{prop:ramp}), (SE),")
s(604,r"then \fn{camp.py --n3}, iterated once)",r"then \fn{camp43.py --n3})")
INS[605]='\n'+F('ramp.tex')
s(608,r"\fn{amp_A1_w180.json}, window slab 180)",r"\fn{v43/out/amp43.json}, window slab 180)")
s(612,r"$6.17\cdot10^4$",r"$6.31\cdot10^4$"); s(612,r"$6.34\cdot10^{-8}$",r"$6.49\cdot10^{-8}$")
s(613,r"$1.13\cdot10^6$",r"$1.17\cdot10^6$"); s(613,r"$1.18\cdot10^{-6}$",r"$1.22\cdot10^{-6}$")
s(614,r"$1.13\cdot10^8$",r"$1.19\cdot10^8$"); s(614,r"$1.21\cdot10^{-4}$",r"$1.27\cdot10^{-4}$")
s(616,r"$\le3.8\%$",r"$\le3.9\%$")
s(616,r"$D_2(\tau^*)\le9.40\cdot10^{-12}$ (parts: residual $1.44\cdot10^{-14}$, linear $6.46\cdot10^{-13}$, quadratic $8.74\cdot10^{-12}$;",r"$D_2(\tau^*)\le1.017\cdot10^{-11}$ (parts: residual $1.45\cdot10^{-14}$, linear $6.69\cdot10^{-13}$, quadratic $9.49\cdot10^{-12}$;")
s(616,r"$\le2.18\cdot10^{-3}$",r"$\le2.27\cdot10^{-3}$")
s(616,r"$E_3$ $1.575\cdot10^{-11}$ (binding), $E_2$ $1.81\cdot10^{-9}$, $E_1$ $3.82\cdot10^{-8}$",r"$E_3$ $1.498\cdot10^{-11}$ (binding), $E_2$ $1.74\cdot10^{-9}$, $E_1$ $3.74\cdot10^{-8}$")
s(616,r"$2.89\cdot10^{-11}$",r"$2.76\cdot10^{-11}$")
s(616,r"margin $\times15.7$. The final tail runs the T8 iteration and the window \fn{camp} twice (passes A, B), and \fn{t9.py} reproduces bit for bit between them.",r"margin $\times14.9$. (The excess terms of Proposition~\ref{prop:ramp} are evaluated at $\Yb=10^{-12}$, so the $\Yb$-limits of items 3 and 4 are indicative above that value.)")
s(619,r"\emph{log} \fn{p2/out/n3boxes_final_B.log}",r"\emph{input} the amplitudes of \fn{v43/out/amp43.json} (\fn{v43/run43.sh})")
s(624,r"$\times6.42$",r"$\times6.43$")
s(625,r"$1.08\cdot10^{-4}$",r"$1.11\cdot10^{-4}$"); s(625,r"$\times4.69$",r"$\times4.57$")
s(626,r"far $x^2\abs{e'''}$",r"far $x^2\abs{e'''}$ ($y\ge28$)"); s(626,r"$8.34\cdot10^{-3}$",r"$8.69\cdot10^{-3}$"); s(626,r"$\times1.99$\\",r"$\times1.92$\\"+'\n'+r"$x^2\abs{e'''}$, $22\le y\le28.001$ & $\eta_F=10^{-2}$ & $6.89\cdot10^{-5}$ & $\times145$ at $1.7\cdot10^{-12}$\\"+'\n'+r"$x\abs{e''}$, $14\le y\le28.001$ & $\eta_F=10^{-2}$ & $2.01\cdot10^{-5}$ & $\times499$ at $1.7\cdot10^{-12}$\\")
s(631,r"On the direct residuals the far $\abs{e'}$ box has margin $\times6.42$ (it was $\times1.29$ on the \fn{se_corr} residuals, review B2). The",r"There is no box for $e'''$ on $14\le y<22$. The")
INS[631]=r"""
\begin{table}[htbp]\centering\footnotesize
\caption{Constants of Theorem~P2 and of the hand-off that changed with the repair (stage v43; certified, not yet pinned), against version~3. $\abs\alpha$, $\sqrt\Lam$, $t_1$, $\lambda_1$ and the switch depend only on $\Yb$, $\bar x$ and the base, and do not change.}\label{tab:v43}
\begin{tabular}{@{}lll@{}}\toprule
quantity & version 3 & version 4\\\midrule
$\min\varrho_c$ & $0.04711$ & $0.04492$\\
residual level of $\sqrt{\Lam_e}$ (limit $10^{-12}$) & $3.22\cdot10^{-14}$ & $4.18\cdot10^{-14}$\\
$A_1$; $A_2$; $A_3$ & $6.17\cdot10^4$; $1.13\cdot10^6$; $1.13\cdot10^8$ & $6.31\cdot10^4$; $1.17\cdot10^6$; $1.19\cdot10^8$\\
$D_2(\tau^*)$ & $9.40\cdot10^{-12}$ & $1.017\cdot10^{-11}$\\
far boxes $\abs{e'}$, $x\abs{e''}$, $x^2\abs{e'''}$, $\abs e$ & $\times6.42$, $4.69$, $1.99$, $1.69$ & $\times6.43$, $4.57$, $1.92$, $1.69$\\
$\Yb$-limit of the windows ($E_3$) & $1.575\cdot10^{-11}$ & $1.498\cdot10^{-11}$\\
$K_4$ on the cylinder $r_c=200$ & $5.60\cdot10^{-3}$ & $5.83\cdot10^{-3}$\\
Lemma~O H4: cone; far (centre 376) & $\times4.18$; $\times5.68$ & $\times3.87$; $\times5.25$\\
Lemma~O H4, far family of v3.3, minimum & $\times15.58$ & $\times14.41$\\\bottomrule
\end{tabular}\end{table}"""
s(637,r"$D_2(\tau^*)\le9.40\cdot10^{-12}$",r"$D_2(\tau^*)\le1.017\cdot10^{-11}$"); s(637,r"$\times4.35$",r"$\times3.87$")
s(657,r"at $\Yb=10^{-12}$" if False else r"(it holds for",r"(it holds for")
s(657,r"and Lemma~4b on the cutoff tail.",r"and Lemma~4b on the cutoff tail; the exact zero of the constraints for the true curve exists by Lemma~\ref{lem:brouwer}. (The factor $1.01$ in the $\Lam$ part of $C_\Lam$ is \tH; see below.)")
s(659,r"the factor $1.01$ in \fn{clam.py} is now justified by $\abs{u'},\abs u\le2\cdot10^{-4}$ and $k_1\le1.55$.",r"the factor $1.01$ in \fn{clam.py} is treated in Lemma~\ref{lem:gf} (the bounds $\abs{u'},\abs u\le2\cdot10^{-4}$ quoted for it in version~3 are wrong: in the frame of the hand-off $\abs{u'}$ reaches $0.054$).")
INS[659]='\n'+F('h1true.tex')
s(662,r"$\eps,\eps_I,\mu=0.08$",r"$\eps,\eps_I,\mu=0.08$")
s(674,r"\fn{camp.py --window 180-180} gives the item-3 limit $\Yb\le1.575\cdot10^{-11}$",r"\fn{camp43.py --window 180-180} gives the item-3 limit $\Yb\le1.498\cdot10^{-11}$")
s(674,r"margin $\times15.7$ in $\Yb$. \fn{t9.py} uses only the amplification's per-slab $a_F,b_F$ and the values at $\Yb$; the final tail runs \fn{t9}, \fn{camp}, \fn{t9}, and the second \fn{t9} output is identical (manifest check \fn{t9_fixed_point}).",r"margin $\times14.9$ in $\Yb$.")
s(677,r"$K_4\le5.60\cdot10^{-3}$",r"$K_4\le5.83\cdot10^{-3}$"); s(677,r"$\times10.7$",r"$\times10.2$")
s(677,r"\emph{(H4):} the base satisfies $\abs{\theta-\Theta}\le0.078$ over the ray to $y=350$, and the error adds $\le5.5\cdot10^{-4}$, so the curve is a graph over the $S_1$ ray.",r"It holds at the good time only, because C4 uses $D_2(\tau^*)$. \emph{(H4):} on $y\in[14,700]$ the angle of the \emph{true} curve against the ray satisfies $\abs{\theta-\Theta}\le0.12782$ (base $\le0.12632$, error $\le1.503\cdot10^{-3}$), and the ray coordinate increases with arclength; so the arm is a graph over the $S_1$ ray there \tC\ (stage \fn{audit_h4} of manifest\_v39, \fn{h4_true.json}, rerun with the v43 error constants). Versions 1--3 stated this on $y\le350$ only.")
s(692,r"it is the smooth symmetric CDF flow from $\Gamma_0$ on $[0,t(27.15)]$, including $t=0$ (Theorem C-1 (i)--(iv) of \fn{C1_identification_v44.tex};",r"it is the smooth symmetric CDF flow from $\Gamma_0$ on $[0,t(27.15)]$, including $t=0$ (Theorem C-1 (i)--(iv) of \fn{C1_identification_v45.tex};")
s(692,r"By Lemma~\ref{lem:gal} the solution lies in $C^0H^5$ on every P1 slab, and Theorem~P2 continues it to $t_1$;",r"The enclosures of P1 hold for the smooth maximal flow from $\Gamma_0$, and Theorem~P2 continues it to $t_1$;")
s(699,r"(any $\tau^*$ in base slab 180)",r"(a good time $\tau^*$ in base slab 180; only H4 and the $K_4$ bounds need the good time)")
s(699,r"\fn{t9_lemmaO_far.json} (H1).",r"\fn{t9_lemmaO_far.json} (H1); the jets and H4 are the reruns of these stages with the v43 amplitudes (\fn{p2/v43/down/final/}).")
s(703,r"\thin{$\times1.40$}",r"\thin{$\times1.39$}")
s(704,r"$K_2,K_3,K_4\le1.89\cdot10^{-2},4.78\cdot10^{-4},1.23\cdot10^{-2}$ against $0.12$: $\times6.3$, $\times251$, $\times9.7$; data threshold $m_2=0.03$: $0.01883$",r"$K_2,K_3,K_4\le1.89\cdot10^{-2},4.81\cdot10^{-4},1.29\cdot10^{-2}$ against $0.12$: $\times6.3$, $\times249$, $\times9.3$; data threshold $m_2=0.03$: $0.01884$")
s(704,r"$\le1.797\cdot10^{-4},2.595\cdot10^{-8},6.964\cdot10^{-9}$" if False else r"1.797\cdot10^{-4},2.595\cdot10^{-8},6.964\cdot10^{-9}$",r"1.797\cdot10^{-4},2.612\cdot10^{-8},7.262\cdot10^{-9}$")
s(704,r"$\times450.9$, $\times14.79$",r"$\times448$, $\times14.18$")
s(704,r"$3.313\cdot10^{-4},0.01005$, $\times452.8$, $\times14.92$",r"$3.335\cdot10^{-4},0.01048$, $\times449.8$, $\times14.31$")
s(705,r"$\le0.2393\,M^2$ (worst, $r_c\in[370,380]$): $\times4.18$ & $\le0.1761\,M^2$ (centre 376): $\times5.68$",r"$\le0.2581\,M^2$ (worst, $r_c\in[370,380]$): $\times3.87$ & $\le0.1903\,M^2$ (centre 376): $\times5.25$")
s(706,r"$N_3\le1.170\cdot10^{-3}$; data threshold $n_3=0.004$: $\times3.41$ & $\le6.626\cdot10^{-4}$; $n_3=0.004$: $\times6.03$; $\lambda_1$ units $5.516\cdot10^{-7}$ against $3.32\cdot10^{-6}$: $\times6.01$",r"$N_3\le1.178\cdot10^{-3}$; data threshold $n_3=0.004$: $\times3.39$ & $\le6.669\cdot10^{-4}$; $n_3=0.004$: $\times5.99$; $\lambda_1$ units $5.552\cdot10^{-7}$ against $3.32\cdot10^{-6}$: $\times5.97$")
s(713,r"$K_3\le4.78\cdot10^{-4}$, $K_4\le1.23\cdot10^{-2}$, $N_3\le1.170\cdot10^{-3}$",r"$K_3\le4.81\cdot10^{-4}$, $K_4\le1.29\cdot10^{-2}$, $N_3\le1.178\cdot10^{-3}$")
s(713,r"$0.05724\le0.08$ ($\times1.40$), $\sup\abs{h_0''}=0.01883\le0.03$ ($\times1.59$), $\norm{h_0'''}_{L^2}=1.170\cdot10^{-3}\le0.004$ ($\times3.41$)",r"$0.05724\le0.08$ ($\times1.39$), $\sup\abs{h_0''}\le0.01884\le0.03$ ($\times1.59$), $\norm{h_0'''}_{L^2}\le1.178\cdot10^{-3}\le0.004$ ($\times3.39$)")
INS[713]=r'''
\emph{Radius and ray coordinate} \tC. The stages index the cone cylinders by the hand-off \emph{radius} $r_c$; step~3 indexes them by the \emph{ray coordinate} $y$ of the centre. The two differ by less than $0.2$ here (at $y=380$ the radius is $380.15$ \tF). The check \fn{cone_ray.py} (audit item F-3 of \fn{C1_AUDIT.md}) shows, for the eight rows covering $[300,380]$ on which the fixed-$L$ family of v3.3 is stated, that every cell which can contain a curve point with ray coordinate in the row is among the cells certified for that row; and the certified cylinders extend beyond the last centre far enough ($380.2+150+0.43<531$). The check is not yet pinned.'''
s(715,r"$\abs{h_{xxx}}\le2.595\cdot10^{-8}$, $\abs{h_{xxxx}}\le6.964\cdot10^{-9}$",r"$\abs{h_{xxx}}\le2.612\cdot10^{-8}$, $\abs{h_{xxxx}}\le7.262\cdot10^{-9}$")
s(715,r"$\norm{h_{xxx}}_{L^2(\abs x\le2L)}\le5.516\cdot10^{-7}$",r"$\norm{h_{xxx}}_{L^2(\abs x\le2L)}\le5.552\cdot10^{-7}$")
s(715,r"$6.626\cdot10^{-4}\le0.004$ ($\times6.03$)",r"$6.669\cdot10^{-4}\le0.004$ ($\times5.99$)")
s(717,r"give $\times48$, $\times2698$, $\times89$, $\times5.0$, $\times1509$ (far) and $\times119$ (cone), and far H4 $\le0.00397\,M^2$",r"give $\times48$, $\times2680$, $\times85$, $\times5.0$, $\times1499$ (far) and $\times118$ (cone), and far H4 $\le0.00429\,M^2$")
s(720,r"\fn{constants/h4loc_v32.json}]",r"\fn{constants/h4loc_v32.json}; rerun in \fn{p2/v43/down/final/}]")
s(725,r"$D_2(\tau^*)\le9.40\cdot10^{-12}$: worst cone ($r_c\in[370,380]$) $\le0.2393\,M^2$ at $M=0.12$; far (centre 376) $\le0.1761\,M^2$ at $M=0.15$ (at $M=1$: $0.00397\,M^2$)",r"$D_2(\tau^*)\le1.017\cdot10^{-11}$: worst cone ($r_c\in[370,380]$) $\le0.2581\,M^2$ at $M=0.12$; far (centre 376) $\le0.1903\,M^2$ at $M=0.15$ (at $M=1$: $0.00429\,M^2$)")
s(725,r"$\times4.18$ (cone) and $\times5.68$ (far)",r"$\times3.87$ (cone) and $\times5.25$ (far)")
s(730,r"Effect: worst cone",r"Effect at the time (with $D_2(\tau^*)\le9.40\cdot10^{-12}$): worst cone")
s(798,r"\textbf{Step~3 is not closed.} The current step-3 texts are the v3.3 line, text v44",r"\textbf{Step~3 is not closed.} (This subsection keeps the status of Nov~24 for the step-3 texts, with the step-4 values updated. Since then the logical part of step~3 has been formalised in Lean: \fn{hairclip_blowupPi} derives the blow-up from four groups of premises, of which \fn{Cert4_Step4HandoffPi} is the step-4 hand-off; Theorem C-1 states that premise and gives the source of each clause.) The step-3 texts are the v3.3 line, text v44")
s(800,r"(\fn{step4_handoff_v44.tex}; the values of Theorem~4 are unchanged):",r"(\fn{step4_handoff_v44.tex}, with the error constants of stage v43):")
s(805,r"$\times15.58$",r"$\times14.41$")
s(806,r"(step~3 v3.3 uses $[48,700]$; Theorem~4(c) states $[48,350]$)",r"(Theorem~4(c)(H4))")
s(807,r"\fn{C1_identification_v44.tex}",r"\fn{C1_identification_v45.tex}")
s(807,r"and (GS) of Theorem~4(c) \tC.",r"and (GS) and (FA) of Theorem~4(c) \tC.")
s(809,r"These items are pinned by \fn{FINAL_manifest_v33.json} and \fn{FINAL_manifest_v38.json} (\S\ref{app:repro}).",r"The older values of these items are pinned by \fn{FINAL_manifest_v33.json} and \fn{FINAL_manifest_v38.json} (\S\ref{app:repro}); the reruns with the v43 constants are not pinned yet.")
s(809,r"(smallest factor $\times1.86$, far $K_3$)",r"(smallest factors $\times1.53$ for the cone slope and $\times1.80$ for the far $K_3$, \fn{gz_h6.json}; the factor $\times1.86$ quoted in the v44 texts is corrected to $\times1.80$)")
RG[(834,834)]=r'''\item \textbf{The true curve's $k_{\max}$ at $t_1$} (Theorem~4(b); \fn{STEP4_RESULT.md} \S3). Only the base value $[2.279\cdot10^4,2.376\cdot10^4]$ is certified; the true curve's needs a pointwise tip bound on $e''$. No hypothesis of step~3 uses it. \OPEN{not needed}'''
s(835,r"Windows run in progress (run copy \fn{kitruns/kit4bv5_win1} on the authors' Windows machine, started Nov~24), no result yet \OPEN{kit\_step4b v5 on Windows}.",r"Windows run \fn{s1spec/kit4bv5_run_win1/RUN_NOTES.md}: 159 PASS, 0 FAIL, 1 WARN. The first attempt lost 45 slabs of one stage through a race between workers writing a cache file (a kit bug, not a numerical one); the run was resumed and these slabs recomputed. All these kits reproduce the chain \emph{before} the repair v43; no kit contains v43 yet.")
s(837,r"H4 is now $\le0.2393\,M^2$ ($\times4.18$) and $\le0.1761\,M^2$ ($\times5.68$) (\S\ref{ss:H4}).",r"H4 was then $\le0.2393\,M^2$ and $\le0.1761\,M^2$; with v43 see \S\ref{ss:H4}.")
INS[837]=r'''\item \textbf{Records of the repair.} Stage v43 and the checks \fn{base_change.py}, \fn{graph_factor.py}, \fn{cone_ray.py} are certified and v43 was reviewed (\fn{R_P2V43/REVIEW.md}), but none of them is pinned in a manifest \OPEN{pin}. The stages that load the base store are being rerun with the stored tip knots (\S\ref{s:base}); manifest v42: \ManifestVfourtwo\ \OPEN{rerun and pin}.
\item \textbf{The factor $1.01$ for the full functional $\Lam$} in the passage from the base to the true curve (Lemma~\ref{lem:H1}(iv)) is a hand estimate; Lemma~\ref{lem:gf} proves it for the constraints only. Room: over $\times1000$ in the error term \OPEN{certify, or carry a cruder factor}.
\item \textbf{The analytic steps of Theorem~P2} (\S\ref{ss:proofP2}--\ref{ss:boxes}: the representation, the energy identities at the moving end, Lemmas F, B, J, N3$'$, \ref{lem:L4}, \ref{lem:sliver}) are hand proofs. The algebraic identities are checked by computer algebra and the constants by ball arithmetic, but the derivation as a whole is not machine-checked \OPEN{not formalised}.'''
s(845,r"(step-3 kits v4 and v5, kit~B v4; O4)",r"(step-3 kits v4 and v5, kit~B v4 and v5; O4)")
s(859,'','') if False else None
INS[879]=r'''\item \emph{Later manifests.} \fn{p2/out_v39/}, \fn{p2/out_v40/} and \fn{p2/out_v41/} add stages on top of v38 (among them \fn{audit_h4} for (H4) on $[14,700]$ and \fn{hfar_assert} for (FA)); none changes an output listed in Table~\ref{tab:hashes}. The repair v43 (\fn{p2/v43/run43.sh}, outputs \fn{p2/v43/out/}) reads the pinned T6, T7, T8 inputs and reproduces the pinned values when its new terms are switched off (\fn{--off}); it is not pinned. The rerun with stored tip knots will be manifest v42, SHA-256 \ManifestVfourtwo.'''
s(883,r"\caption{SHA-256",r"\caption{\emph{The chain before the repair v43.} SHA-256")
s(936,r"\fn{STEP4_RESULT.md} is authoritative.",r"\fn{STEP4_RESULT.md} is authoritative for the chain before the repair v43; for the constants of Table~\ref{tab:v43} the source is \fn{p2/v43/V43_REPORT.md}.")
s(936,r"against step~4's certified $0.2393\,M^2$ and $0.1761\,M^2$",r"against step~4's certified $0.2581\,M^2$ and $0.1903\,M^2$")
s(702,r"\sup\abs{h_0}\le0.1872$, $H\le0.1895$",r"\sup\abs{h_0}\le0.1873$, $H\le0.1896$")
s(735,r"\sup\abs{h_0}\le0.1872$ and",r"\sup\abs{h_0}\le0.1873$ and"); s(735,r"\le0.1895$ with",r"\le0.1896$ with"); s(735,r"$H\le0.1893$",r"$H\le0.1894$")
s(302,r"Let $u$ be the P1 solution at the end of slab 96 (\fn{t3/p1/ckpt/slab_00096.json}), at time $t_{96}$.",r"Let $u=\mathrm{th}(t_{96})$ be any state in the P1 enclosure at the end of slab 96 (\fn{t3/p1/ckpt/slab_00096.json}; the estimates use only the enclosure), at time $t_{96}$.")
