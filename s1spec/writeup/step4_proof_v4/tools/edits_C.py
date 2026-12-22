# round 2 (referee review R_TEXT45): once-only replacements on the assembled text; P2_ entries: (old, new) or (old, new, count)
R2=[]
def P(o,n,c=1): R2.append((o,n,c))
# --- status, 1.x
P(r"pinning of v43 and v42; the factor $1.01$ for the \emph{full} functional $\Lam$ in the transfer from the base to the true curve (hand estimate, with room over $\times1000$; for the three constraints it is now proved, Lemma~\ref{lem:gf}); the analytic",
  r"pinning of v43, of v42 and of the checks added with this text; the analytic")
P(r"\emph{Stage v43 and the two checks added with this text (Lemmas~\ref{lem:basechange}, \ref{lem:gf}) are not yet pinned.}",
  r"\emph{Stage v43 and the checks added with this text (Lemmas~\ref{lem:basechange}, \ref{lem:gf}, \ref{lem:lamt}, and \fn{alpha_shift.py}) are not yet pinned.}")
P(r"(\fn{R_P2V43/REVIEW.md}). $\Yb=10^{-12}$", r"(\fn{R_P2V43/REVIEW.md}). The text itself was then refereed (\fn{R_TEXT45/REVIEW.md}) and corrected. $\Yb=10^{-12}$")
P(r"$|\alpha|$ $\times1.27$; cone slope datum $\times1.39$; cone $\sup|h_0''|$ datum $\times1.59$; initial", r"$|\alpha|$ $\times1.27$; initial")
P(r"far $|e|$ box $\times1.69$.}}\end{center}", r"far $|e|$ box $\times1.69$; far slope and $|h''|$ data $\times1.92$, $\times1.96$; for the older cone family of v3.2, slope $\times1.39$ and $|h''|$ $\times1.59$.}}\end{center}")
P(r"satisfies the hand-off conditions of Theorem~W of step~3, v3.1 as amended by v3.2, with the step-3 modulation $(x_c,\lambda,\alpha)$ at $\tau_1$:",
  r"satisfies the following hand-off conditions, with the step-3 modulation $(x_c,\lambda,\alpha_1)$ at $\tau_1$. They are the conditions that step~3 now uses, i.e.\ the clauses of the Lean premise \fn{Step4HandOffPi}. Here $f$ is the slope of $\Gamma_1$ over the $S_1$ ray as a function of the ray coordinate $y$, $U_1(y)=1.3056\,\alpha_1y^{1.0246}$, $D=y\,d/dy$, and $E_j=\int(28/y)\,(D^j(f-U_1))^2\,dy/y$ over the range named.")
P(r"\item on $y\in[14,60]$, $(E_0,E_1,E_2)\le(2\cdot10^{-7},10^{-4},0.2)$: the base values are $(8.01\cdot10^{-11},1.34\cdot10^{-10},2.94\cdot10^{-10})$, and the error keeps them below the thresholds for every $\Yb\le3.63\cdot10^{-10}$;",
  r"""\item on $y\in[14,60]$, $(E_0,E_1,E_2)\le(3.658\cdot10^{-10},1.777\cdot10^{-9},1.665\cdot10^{-6})$ (required: $(10^{-8},10^{-6},10^{-3})$);
\item[(H2f)] on $y\in[60,700]$, $(E_0,E_1,E_2)\le(3.137\cdot10^{-7},1.004\cdot10^{-6},2.436\cdot10^{-6})$ (required: $(10^{-6},5\cdot10^{-6},10^{-5})$);""")
P(r"\item on every window $[y,1.5y]$, $y\in[50,253]$, the deviation energies satisfy $E_0\le2\cdot10^{-7}$ and $E_1,E_2,E_3\le10^{-5}$ (base values $3.48\cdot10^{-8}$, $1.27\cdot10^{-7}$, $3.76\cdot10^{-7}$, $9.71\cdot10^{-7}$; the error keeps them below for every $\Yb\le1.498\cdot10^{-11}$); and $K_4\le5.83\cdot10^{-3}$ on $y\in[50,350]$ (required: $0.06$);",
  r"\item on every window $[y,1.5y]$, $y\in[50,253.5]$ (required: up to $253.125$), $(E_0,\dots,E_3)\le(3.509\cdot10^{-8},1.262\cdot10^{-7},3.773\cdot10^{-7},1.299\cdot10^{-6})$ (required: $2\cdot10^{-7}$ for $E_0$, $10^{-5}$ for the others; the bounds stay below the thresholds for every $\Yb\le1.498\cdot10^{-11}$); and $K_4\le5.83\cdot10^{-3}$ on the cylinder with centre $y=200$, $L=50$, $X=3$, i.e.\ on $y\in[50,350]$ (required: $0.06$);")
P(r"\item the Lemma~O data of v3.2, read arc by arc (Table~\ref{tab:LO}): for the cone family ($r_c\in[200,380]$, $X=3$, $M=0.12$) and the far family (centres $\ge376$, $X=2$, $L=113$, $M=0.15$), Lemma~O H2 (slope), H3 (jets), H4 ($\int(h_0^{(5)})^2\le M^2$ per cylinder) and H5 hold (H4 because $\tau^*$ is a \emph{good} time: it uses $D_2(\tau^*)$, which is bounded only there), together with the six data thresholds of v3.2 and the far thresholds in $\lambda_1$ units; Lemma~O H1 (graph) holds for both families, arc by arc (\S\ref{ss:LOH1});",
  r"""\item the Lemma~O data, arc by arc, in own units (heights and lengths divided by $L\lambda_1$). \emph{Cone family:} centres $y\in[300,380]$, $L=50$, $X=3$, $M=0.12$. The arc is a graph $h_0$ over $[-3,3]$, with $\abs{h_0'}\le0.03029$, $\abs{h_0''}\le0.009876$, $\norm{h_0'''}_{L^2}\le1.471\cdot10^{-4}$ (required: $0.08$, $0.03$, $0.004$), $\abs{h_0'''}\le6.005\cdot10^{-5}$ and $\abs{h_0''''}\le8.720\cdot10^{-4}$ (required for all four jets: $M$), and $\int(h_0^{(5)})^2\le1.391\cdot10^{-5}$ (required: $M^2=0.0144$). \emph{Far family:} all centres $y\ge490$ up to the far axis point, $L=113$, $X=2$, $M=0.15$. The arc is a graph over $[-2,2]$, with $\abs{h_0'}\le0.04153$, $\abs{h_0''}\le0.02031$, $\norm{h_0'''}_{L^2}\le6.669\cdot10^{-4}$ (required: $0.08$, $0.04$, $0.004$), $\abs{h_0'''}\le3.335\cdot10^{-4}$, $\abs{h_0''''}\le0.01048$ (required: $M$), and $\int(h_0^{(5)})^2\le1.562\cdot10^{-3}$ (required: $M^2=0.0225$). The bounds on $\int(h_0^{(5)})^2$ and on $h_0''''$ use $D_2(\tau^*)$ and hold at the good time;""")
P(r"which hold at the good times $\tau^*$; and they hold for every $S_1$ in the certified set.",
  r"which hold at the good times $\tau^*$; and they hold for every $S_1$ in the certified set. Files: (H2) \fn{h2u_v33.json}, (H2f) \fn{h2f_result.json}, (H3) \fn{h3_arb.json}, cone \fn{t9_cone_v33.json}, \fn{t9_lemmaO_v33.json}, \fn{h4loc_v33.json}, far \fn{t9_far_v32.json}, \fn{t9_h6_v32.json}, \fn{t9_lemmaO_far.json}, \fn{h4far_v38.json}, all as rerun in stage v43 (\fn{p2/v43/down/final/}).")
P(r"\noindent\textbf{Under v3.1 alone.} Without",
  r"""\begin{remark}[the v3.2 list]\label{rem:v32list}
Versions 1--3 of this text stated Theorem~4(c) with the older list of step~3 v3.2. That list also holds, and the sections below still print its values: (H2) with thresholds $(2\cdot10^{-7},10^{-4},0.2)$ (base $(8.01\cdot10^{-11},1.34\cdot10^{-10},2.94\cdot10^{-10})$, valid for $\Yb\le3.63\cdot10^{-10}$), and the Lemma~O data for the cone family with \emph{variable} unit, $r_c\in[200,380]$, $L=r_c/4$, $X=3$, $M=0.12$, and for the far family with centres $\ge376$ (Table~\ref{tab:LO}). (H2f) and the fixed-$L$ cone family are not part of it. The two lists agree in (H1), (H3), (H4), (H6), and the far bounds are the same numbers.
\end{remark}

\noindent\textbf{Under v3.1 alone.} Without""")
P(r"Theorem~4(c) delivers the v3.2 data, which do not depend on (F).", r"The v3.2 data (Remark~\ref{rem:v32list}) do not depend on (F).")
P(r"In the v3.3 line (F) is no longer assumed, and the hand-off list has further items certified by step~4 (\S\ref{ss:v33status}).", r"In the v3.3 line (F) is no longer assumed, and the hand-off list is the one of Theorem~4(c).")
P(r"The constant $1.01$ in the transfer of $\Lam$ from the base to the true curve is \tH\ (Lemma~\ref{lem:H1}(iv), Lemma~\ref{lem:gf}); (GS)", r"The transfer of $\Lam$ from the base to the true curve is Lemma~\ref{lem:lamt}; (GS)")
P(r"base $\le2.282\cdot10^{-8}$; with error $\le2.29\cdot10^{-8}$ ($C_\Lam\Yb\le2.42\cdot10^{-11}$); holds for $\Yb\le1.12\cdot10^{-9}$", r"base $\le2.282\cdot10^{-8}$; with error $\le2.285\cdot10^{-8}$ ($C_\Lam\Yb\le2.99\cdot10^{-11}$, Lemma~\ref{lem:lamt}); holds for $\Yb\le9.12\cdot10^{-10}$")
P(r"(H2) shells, $y\in[14,60]$ & $E_{0,1,2}\le(2\cdot10^{-7},10^{-4},0.2)$ & base $(8.01\cdot10^{-11},1.34\cdot10^{-10},2.94\cdot10^{-10})$; $\Yb$-limit $3.63\cdot10^{-10}$ ($E_2$; own bound by $\Lam_e$) (\fn{h1slab/win_summary.json}, \fn{t9_cone_kch.json}) & $\times363$ in $\Yb$\\",
  r"""(H2) shells, $y\in[14,60]$ & $E_{0,1,2}\le(10^{-8},10^{-6},10^{-3})$ & $(3.658\cdot10^{-10},1.777\cdot10^{-9},1.665\cdot10^{-6})$, with error (\fn{h2u_v33.json}) & $\times27.3$, $\times562$, $\times600$\\
(H2f), $y\in[60,700]$ & $E_{0,1,2}\le(10^{-6},5\cdot10^{-6},10^{-5})$ & $(3.137\cdot10^{-7},1.004\cdot10^{-6},2.436\cdot10^{-6})$, with error (\fn{h2f_result.json}) & $\times3.18$, $\times4.98$, $\times4.10$\\""")
P(r"$E_{1,2,3}\le10^{-5}$, $y\in[50,253]$ & base $(3.48", r"$E_{1,2,3}\le10^{-5}$, $y\in[50,253.125]$ & on $[50,253.5]$: base $(3.48")
P(r"(H5) & Lemma~O data & Table~\ref{tab:LO} & \S\ref{s:LO}\\", r"(H5) & Lemma~O data, fixed-$L$ cone and far family & Theorem~4(c), Table~\ref{tab:LO}, \S\ref{ss:LOjets} & $\times2.64$ (cone slope), $\times1.92$ (far slope)\\")
P(r"(H1) $\sqrt\Lam$ & $2.29\cdot10^{-8}$ & $5\cdot10^{-8}$ & $\times2.18$ & \ref{ss:alpha}\\", r"(H1) $\sqrt\Lam$ & $2.285\cdot10^{-8}$ & $5\cdot10^{-8}$ & $\times2.18$ & \ref{ss:alpha}\\")
P(r"(H2) shells ($E_2$ binding) & $\Yb$-limit $3.63\cdot10^{-10}$ & $\Yb=10^{-12}$ & $\times363$ in $\Yb$ & \ref{ss:win}\\",
  r"""(H2f) $E_0$ ($E_1$, $E_2$: $\times4.98$, $\times4.10$) & $3.137\cdot10^{-7}$ & $10^{-6}$ & $\times3.18$ & \ref{ss:win}\\
(H2) $E_0$ ($E_1$, $E_2$: $\times562$, $\times600$) & $3.658\cdot10^{-10}$ & $10^{-8}$ & $\times27.3$ & \ref{ss:win}\\
(H5) fixed-$L$ cone: slope; $\abs{h_0''}$ & $0.03029$; $0.009876$ & $0.08$; $0.03$ & $\times2.64$; $\times3.03$ & \ref{ss:LOjets}\\
(H5) fixed-$L$ cone: $\norm{h_0'''}_{L^2}$; $\int(h_0^{(5)})^2$ & $1.471\cdot10^{-4}$; $1.391\cdot10^{-5}$ & $0.004$; $0.0144$ & $\times27.1$; $\times1035$ & \ref{ss:LOjets}\\
(H5) far $\int(h_0^{(5)})^2$, centres $\ge490$ & $1.562\cdot10^{-3}$ & $0.0225$ & $\times14.4$ & \ref{ss:LOjets}\\""")
P(r"\multicolumn{5}{@{}l}{\emph{Lemma~O data, v3.2 (own cylinder units unless marked)}}\\", r"\multicolumn{5}{@{}l}{\emph{Lemma~O data: far rows (current), and the cone family $L=r_c/4$ of v3.2; own units unless marked}}\\")
# --- 1.6, tables
P(r"\subsection{The review and its resolution}\label{ss:review}", r"""\subsection{The review and its resolution}\label{ss:review}
Table~\ref{tab:review} lists the findings of the first review of step~4 (Nov~11) and how each was settled. The later reviews concern stage v43 (\fn{R_P2V43/REVIEW.md}, its point M-1 is the weight \eqref{eq:Winf}) and this text (\fn{R_TEXT45/REVIEW.md}); their corrections are made in place.""")
P(r"\begin{table}[htbp]", r"\begin{table}[!htbp]", 10)
# --- P1: Galerkin lemma to the appendix
P(r"\subsection{The Galerkin-limit lemma}"+"\n", r"\subsection{From the enclosures to the flow}"+"\n"+r"""The certificates of P1 say: if a solution starts in the enclosure at the beginning of a sub-interval, it stays strictly inside the enclosure on the sub-interval. For the smooth maximal flow from $\Gamma_0$ this is a first-exit argument, applied directly to the flow (Lemma \fn{C1:lem:exit} and Proposition \fn{C1:prop:P1} of \fn{C1_identification_v45.tex}). Its modes decay faster than any power on compact time intervals, so only finitely many of them could leave the enclosure. No Galerkin limit and no uniqueness theorem in $H^5$ is needed. The older route, which constructs a solution in $H^5$ as a Galerkin limit, is Lemma~\ref{lem:gal} in Appendix~\ref{app:gal}.
@@GAL@@""")
P(r"\noindent The proof is in Appendix~\ref{app:gal}. It constructs the solution, so chaining sub-intervals and slabs gives existence and uniqueness on all of P1. The review found the lemma complete as written. A shorter route is available and is the one used for the identification in \fn{C1_identification_v45.tex} (Proposition \fn{C1:prop:P1}): start from the smooth maximal flow, whose modes decay faster than any power on compact time intervals, and run the first-exit argument directly on it. No Galerkin limit and no uniqueness theorem in $H^5$ are needed then."+"\n","@@GALEND@@\n")
P(r"\subsection{Proof of the Galerkin-limit lemma}\label{app:gal}", r"\subsection{The Galerkin-limit lemma (older route)}\label{app:gal}"+"\n@@GALTEXT@@")
# --- switch
P(r"such that $\gamma(t_{96})$ has the modulated decomposition of Theorem~P2 over the base, with"+"\n", r"such that $\gamma(t_{96})$ has the modulated decomposition of Theorem~P2 over the base. Its graph function $e$ is defined on the \emph{whole} half-length $[0,\lt]$, is even about both ends, and satisfies $\abs{\kt e}\le\frac12$; so $\Gt+e\,\tilde\nu$, continued by the symmetry, is the whole closed curve. Moreover"+"\n")
P(r"the length factor, and 1902 cells.", r"the length factor, and 1902 cells. The cells cover all of $[0,\lt]$, so the normal graph exists on the whole half-length; it is even about both ends because both curves are symmetric about the $x$-axis and meet it at right angles there.")
P(r"With the corrected base Lemma~\ref{lem:switch} still holds, with", r"With the corrected base Lemma~\ref{lem:switch} still holds, including the graph on all of $[0,\lt]$ with $\abs{\kt e}\le\frac12$, with")
P(r"closed by a first-exit argument with bars twice the size of the linear prediction.", r"closed by a first-exit argument with bars twice the size of the linear prediction. While the bars hold, $\abs{\kappa_se_s}\le\frac12$ on the whole half-length, so the graph exists for all $s\in[0,1]$; both curves keep the symmetry, so $e_s$ stays even about both ends.")
P(r"(\lambda_0,c_0,\tau_0)", r"(\lambda_0,\xi_0,\tau_0)", 3)
# --- P2 statement, letter xi for the centre
P(r"there are $C^1$ functions $\lambda>0$, $c$ and $t$ of the label $\tau\in[\tau_a,27.15]$, with", r"there are continuous functions $\lambda>0$, $\xi$ and $t$ of the label $\tau\in[\tau_a,27.15]$, $C^1$ on each base slab, with")
P(r"\frac{\gamma(t(\tau))-c(\tau)e_1}{\lambda(\tau)}", r"\frac{\gamma(t(\tau))-\xi(\tau)e_1}{\lambda(\tau)}")
P(r"put $\Gamma=(\gamma-ce_1)/\lambda$ as a function of the label $\tau$, with $t_\tau=\lambda^4(1-\vartheta)$.", r"put $\Gamma=(\gamma-\xi e_1)/\lambda$ as a function of the label $\tau$, with $t_\tau=\lambda^4(1-\vartheta)$, $a=\frac14+\lambda_\tau/\lambda$ and $b=-\xi_\tau/\lambda$. (The centre is called $\xi$; the letter $c$ is kept for $\frac14-\tilde a$.)")
P(r"Existence and continuity of $(\lambda,c,t)$ follow", r"Existence and continuity of $(\lambda,\xi,t)$ follow")
P(r"Since $e''=\kappa-\kt+\dots$ with $\kappa$ smooth, $e\in W^{7,\infty}$ when $\hat\kappa\in C^4$ with $\hat\kappa^{(5)}\in L^\infty$, which is enough for every identity below.",
  r"\emph{Regularity.} The true curve is smooth, and $e''$ is a smooth function of $\kappa,\kt,\kt',e,e'$: it contains $\kt'\,e\,e'/(1-\kt e)$. With $\hat\kappa\in C^4$ and $\hat\kappa^{(5)}\in L^\infty$ this gives $e\in W^{6,\infty}$ and in general no more. That is enough. The far identities have the highest order: $F_3$ involves $w_3=\partial_x^4e$, and its derivative pairs $w_3$ with $\partial_x^4$ of the equation, which would contain $\partial_x^8e$. It is used in weak form, $2\int(T_3w_3)''\,\partial_x^2(\cdot)$, after two integrations by parts (\fn{LEMMA_F.md} \S6); there only $\partial_x^je$, $j\le6$, and $\partial_x^j\kt$, $j\le5$, occur, all bounded. The weak form follows by mollifying in $x$. The identities for $A,B,V_0,V_2,F_0,F_1,F_2$ are of lower order. (Version~3, and \fn{LEMMA_F.md} \S1.5, stated $e\in W^{7,\infty}$; that is false in general, and nothing uses it.)")
P(r"$\mathrm{DN}=\mathrm{D4CUB}=0$ would suffice. the script still", r"$\mathrm{DN}=\mathrm{D4CUB}=0$ would suffice. The script still")
# --- H1
P(r"with $C_\Lam\le24.2$ and $C_\alpha\le0.721$, using $\Lam^{S3}[e]\le(0.08/\mu_e)\Lam_e$, Cauchy--Schwarz", r"with $C_\Lam\le29.82$ and $C_\alpha\le0.721$, using Lemma~\ref{lem:lamt}, Cauchy--Schwarz")
P(r" (The factor $1.01$ in the $\Lam$ part of $C_\Lam$ is \tH; see below.) At $\Yb=10^{-12}$: $\sqrt\Lam\le2.29\cdot10^{-8}$ (it holds for $\Yb\le1.12\cdot10^{-9}$)", r" At $\Yb=10^{-12}$: $\sqrt\Lam\le2.285\cdot10^{-8}$ (the threshold $5\cdot10^{-8}$ is met for $\Yb\le9.12\cdot10^{-10}$)")
P(r"the factor $1.01$ in \fn{clam.py} is treated in Lemma~\ref{lem:gf} (the bounds", r"the factor $1.01$ in \fn{clam.py} is replaced by Lemmas~\ref{lem:gf} and~\ref{lem:lamt} (the bounds")
P(r"needs two facts that version~3 did not argue: a bound for the difference of the two graphs over $S_1$, and the existence", r"needs three facts that version~3 did not argue: a bound for the difference of the two graphs over $S_1$ in $L^2_\rho$, a bound for this difference in the norm of $\Lam$, and the existence")
P(r"\noindent On the widened hull $\sqrt\Lam\le2.29\cdot10^{-8}$ and", r"\noindent On the widened hull $\sqrt\Lam\le2.285\cdot10^{-8}$ and")
P(r"\begin{lemma}[(H1) for the true curve]\label{lem:brouwer}", "@@LAMT@@\n\n"+r"\begin{lemma}[(H1) for the true curve]\label{lem:brouwer}")
# --- windows
P(r"a sliding cover of $y\in[50,253]$. The base", r"a sliding cover of the windows $[y,1.5y]$, $y\in[50,253.5]$ (starts $50,50.5,\dots,253$, each cell sum taken over $[y,1.5(y+0.5)]$; the error constants are computed up to $y=380.5$). The base")
P(r"\emph{The windows.} With these constants,", r"""\emph{(H2), (H2f) in the variable $f-U_1$.} The shells of Theorem~4(c)(H2) use $f-U_1$, not the slope variable $w'$ of the older list; the difference is the certified function $d$ of step~3 (\fn{b0_dprof}), added by the triangle inequality in $\sqrt{E_j}$ (\fn{h2u_v33.json}). (H2f) is computed in the same way as the windows, on $y\in[60,700]$, with its own chart constant $1.1569$ (\fn{t9_h2f.json}, \fn{h2f_result.json}).

\emph{The shift of $\alpha$} \tC. $U_1$ contains $\alpha$. The error constants compare the two curves at the same $\alpha$, and the true curve has $\abs{\alpha_1-\tilde\alpha}\le7.3\cdot10^{-13}$. Since $D^jU=q^jU$ with $q=1.0246$, the shift changes $\sqrt{E_j}$ on $[a,b]$ by at most
\[
1.3056\,q^j\cdot7.3\cdot10^{-13}\Bigl(28\int_a^by^{2q-2}dy\Bigr)^{1/2}\le1.55\cdot10^{-10}
\]
for (H2), (H2f) and all windows up to $[253.5,380.25]$. This is at most $4.62\cdot10^{-7}$ of the room $\sqrt{\text{threshold}}-\sqrt{E_j}$, and the printed bounds include it (\fn{checks/alpha_shift.py}).

\emph{The windows.} With these constants,""")
# --- LO
P(r"\emph{Radius and ray coordinate} \tC.", r"""\emph{The fixed-$L$ cone family} \tC\ (\fn{t9_cone_v33.json}, \fn{t9_lemmaO_v33.json}, \fn{h4loc_v33.json}, as rerun in v43). This is the family of Theorem~4(c)(H5): $L=50$, $X=3$, centres in $[300,380]$, eight rows. Bounds: slope $0.03029$ against $0.08$ ($\times2.64$); $K_2\le0.009876$ against $0.03$ ($\times3.03$); $N_3\le1.471\cdot10^{-4}$ against $0.004$ ($\times27.1$); $K_3\le6.005\cdot10^{-5}$, $K_4\le8.720\cdot10^{-4}$ against $M=0.12$; $\int(h_0^{(5)})^2\le1.391\cdot10^{-5}$ against $M^2=0.0144$ ($\times1035$); graph over $[-X,X]$ in all eight cylinders, $\sup\abs{h_0}\le0.2163$. Its time ratio (Lemma~O H7) is at most $1.6000014\cdot10^{-7}\le1.6001\cdot10^{-7}$, with $t^*\ge3.68334\cdot10^{-7}$ ($\times2.302$).

\emph{Radius and ray coordinate} \tC.""")
P(r"Each threshold is asserted to be", r"The same bounds hold for the centres $y\ge490$ of Theorem~4(c)(H5), a subset of this family; for them $\int(h_0^{(5)})^2\le1.562\cdot10^{-3}$ against $M^2=0.0225$ ($\times14.4$; \fn{h4far_v38.json}). Each threshold is asserted to be")
# --- 10.1
P(r"""\begin{itemize}
\item (H1)--(H5) of Theorem~4(c), with the v3.2 values;
\item the tightened (H2)""", "@@CUT101@@\n"+r"\item the tightened (H2)")
P(r"with $\sup|\tilde\kappa e|\le0.0017429$ \tC; and (GS) and (FA) of Theorem~4(c) \tC."+"\n"+r"\end{itemize}", "@@CUT101END@@")
# --- open items
P(r"but none of them is pinned in a manifest \OPEN{pin}.", r"but none of them is pinned in a manifest, and neither are \fn{lambda_factor.py} and \fn{alpha_shift.py} \OPEN{pin}.")
P(r"The algebraic identities are checked by computer algebra and the constants by ball arithmetic, but the derivation", r"So are the pointwise and norm estimates of Lemmas~\ref{lem:gf} and~\ref{lem:lamt}. The algebraic identities are checked by computer algebra and the constants by ball arithmetic, but the derivation")

P(r"\item \textbf{The factor $1.01$ for the full functional $\Lam$} in the passage from the base to the true curve (Lemma~\ref{lem:H1}(iv)) is a hand estimate; Lemma~\ref{lem:gf} proves it for the constraints only. Room: over $\times1000$ in the error term \OPEN{certify, or carry a cruder factor}."+"\n","")
P(r"$\sqrt\Lam\le2.29\cdot10^{-8}$ (required: $1.5", r"$\sqrt\Lam\le2.285\cdot10^{-8}$ (required: $1.5")

P(r"""\begin{table}[!htbp]\centering\small
\caption{Certified margins.""", r"""\begin{table}[!htbp]\centering\footnotesize
\caption{Certified margins.""")
P(r"and (H2) holds with margin $\times363$", r"and (H2) in its v3.2 form (Remark~\ref{rem:v32list}) holds with margin $\times363$")
# round 3 (delta check D-1..D-5)
P(r"i.e.\ the clauses of the Lean premise \fn{Step4HandOffPi}. Here", r"i.e.\ the clauses of the Lean premise \fn{Step4HandOffPi}; its clauses on the parametrisation (\fn{link}, \fn{dir}, \fn{far_end}) are treated only in \fn{C1_identification_v45.tex}, Proposition \fn{C1:prop:cert4}. The scale satisfies $\lambda_1\le6.7401\cdot10^{-5}$ (required: $6.75\cdot10^{-5}$; room $0.147\%$, the thinnest hand-off margin; \fn{step3nl_v4c_premises/out/step4_clock.json}, not pinned) \tC. Here")
P(r"$\sup|u'|\le0.054182$ (stage 23", r"$\sup|u'|\le0.054182$ (required: $\frac12$ and $1$; stage 23")
P(r"i.e.\ on $y\in[50,350]$ (required: $0.06$);", r"i.e.\ on $y\in[50,350]$ (required: $0.06$; for the centre as a ray coordinate see \S\ref{ss:LOjets});")
P(r"(H1) $\alpha$ & $|\alpha|\le1.5", r"scale $\lambda_1$ & $\le6.75\cdot10^{-5}$ & $\le6.7401\cdot10^{-5}$ (\fn{step4_clock.json} of \fn{step3nl_v4c_premises/}, not pinned) & \thin{$\times1.001$}\\"+"\n"+r"(H1) $\alpha$ & $|\alpha|\le1.5")
P(r"(H1) $|\alpha|$ & $1.1739", r"scale $\lambda_1$ (room $0.147\%$) & $6.7401\cdot10^{-5}$ & $6.75\cdot10^{-5}$ & \thin{$\times1.001$} & \ref{ss:t1}\\"+"\n"+r"(H1) $|\alpha|$ & $1.1739")
P(r"\textbf{Thinnest margins} (Table~\ref{tab:margins}): $|\alpha|$", r"\textbf{Thinnest margins} (Table~\ref{tab:margins}): scale $\lambda_1$ $\times1.001$; $|\alpha|$")
P(r"(H1)--(H4), (GS) and the far-arm condition for every $\tau^*$ in slab 180", r"$\lambda_1$, (H1)--(H4), (GS) and the far-arm condition for every $\tau^*$ in slab 180")
P(r"Lemma~\ref{lem:lamt}); holds for $\Yb\le9.12\cdot10^{-10}$", r"Lemma~\ref{lem:lamt}, proved for $\sqrt{\Lam_e}\le1.7\cdot10^{-12}$)")
P(r"(the threshold $5\cdot10^{-8}$ is met for $\Yb\le9.12\cdot10^{-10}$)", r"(Lemma~\ref{lem:lamt} is proved for $\sqrt{\Lam_e}\le\Yb_{\rm box}=1.7\cdot10^{-12}$; the linear bound itself would reach $5\cdot10^{-8}$ only at $\Yb=9.12\cdot10^{-10}$)")
P(r"The identities for $A,B,V_0,V_2,F_0,F_1,F_2$ are of lower order.", r"The identities for $B$, $V_2$, $F_1$, $F_2$ are of lower order, but in strong form they too contain $\partial_x^je$ with $j\ge6$; they are used in the same weak form, where only $j\le6$ occurs. Those for $A$, $V_0$, $F_0$ need no such step.")
P(r"The check is not yet pinned.", r"The same script shows that the row $[200,210]$ covers the $K_4$ cylinder of (H3) with \emph{ray} centre $200$ (\fn{C1_identification_v45.tex}, paragraph (F-3)). The check is not yet pinned.")
P(r"and neither are \fn{lambda_factor.py} and \fn{alpha_shift.py} \OPEN{pin}.", r"and neither are \fn{lambda_factor.py}, \fn{alpha_shift.py} and the bound on $\lambda_1$ (\fn{step3nl_v4c_premises/step4_clock.py}) \OPEN{pin}.")
