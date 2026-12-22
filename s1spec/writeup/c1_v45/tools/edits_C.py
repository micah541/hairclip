# round 2 (referee review R_TEXT45): replacements on the assembled text (old, new, count)
R2=[]
def P(o,n,c=1): R2.append((o,n,c))
# names: xi = centre, c = 1/4 - a~; constraints \mathsf C_j, far energies F_j
P(r"(\lambda,c,t)", r"(\lambda,\xi,t)", 3)
P(r"\Gamma_p:=(\gamma(t)-ce_1)/\lambda$.", r"\Gamma_p:=(\gamma(t)-\xi e_1)/\lambda$. (The centre is $\xi$; the letter $c$ is kept for $\frac14-\tilde a$, and $\mathsf C_j$ for the constraints, since $F_j$ are the far energies.)")
P(r"put $F_j(\tau,p):=\ip{\chi e}{\varphi_j}_\rho$", r"put $\mathsf C_j(\tau,p):=\ip{\chi e}{\varphi_j}_\rho$")
P(r"functions $\lambda>0$, $c$, $t$ on", r"functions $\lambda>0$, $\xi$, $t$ on")
P(r"the constraints $F_j(\tau,p(\tau))=0$ hold;", r"the constraints $\mathsf C_j(\tau,p(\tau))=0$ hold;")
P(r"Hence $F=(F_1,F_2,F_3)$ is continuous in $\tau$ and $C^\infty$ in $p$, and $D_pF$ is the matrix $M+E$ of Step~2 (up to the fixed scaling of the directions $g_i$), invertible while $\bar m\|E\|<\frac12$.",
  r"Hence $\mathsf C=(\mathsf C_1,\mathsf C_2,\mathsf C_3)$ is continuous in $\tau$ and $C^\infty$ in $p$. The matrix $D_p\mathsf C$ is the matrix $M+E$ of Step~2 multiplied by an invertible matrix: the changes of $(\ln\lambda,\xi,t)$ are combinations of the directions used there (scaling, translation, normal motion), with a triangular change of basis whose diagonal entries are nonzero because $\lambda>0$. So $D_p\mathsf C$ is invertible while $\bar m\|E\|<\frac12$.")
P(r"$\mathcal G(\tau,p(\tau))$, $F(\tau,p(\tau))=0$ and $\mathbb B\cup\mathbb B'$ for $\tau\in[\tau_a,\tau']$.",
  r"$\mathcal G(\tau,p(\tau))$, $\mathsf C(\tau,p(\tau))=0$, $\sqrt{\Lambda_e}\le\bar Y$ and $\mathbb B\cup\mathbb B'$ for $\tau\in[\tau_a,\tau']$. (The energy condition is needed: Steps 3--6 assume it.)")
P(r"by the switch lemma ($Y(\tau_a)\le6.21\cdot10^{-13}$, boxes strictly).", r"by the switch lemma: $\sqrt{\Lambda_e}\le Y(\tau_a)\le6.21\cdot10^{-13}<\bar Y$, boxes strictly, and the graph exists on all of $[0,\tilde\ell]$, even about both ends, with $|\tilde\kappa e|\le\frac12$.")
P(r"$\sqrt{\Lambda_e}\le\bar Y$ (Step 5); the far bounds", r"$\sqrt{\Lambda_e}\le6.21\cdot10^{-13}<\bar Y$ (Step 5: the hypothesis improves strictly); the far bounds")
P(r"With $a=\frac14+\lambda_\tau/\lambda$ and $b=-c_\tau/\lambda$,", r"With $a=\frac14+\lambda_\tau/\lambda$ and $b=-\xi_\tau/\lambda$,")
P(r"So $\ln\lambda$ and $c$ are Lipschitz on $[\tau_a,\tau_e)$ and $p(\tau)\to p_e=(\lambda_e,c_e,t_e)$", r"So $\ln\lambda$ and $\xi$ are Lipschitz on $[\tau_a,\tau_e)$ and $p(\tau)\to p_e=(\lambda_e,\xi_e,t_e)$")
P(r"so they hold at $\tau_e$. Hence", r"so they hold at $\tau_e$; in particular $\sqrt{\Lambda_e}\le\bar Y$ does, since $\Lambda_e$ involves $e$ up to order~3 only. Hence")
P(r"and $D_pF(\tau_e,p_e)$ is invertible", r"and $D_p\mathsf C(\tau_e,p_e)$ is invertible")
P(r"The implicit function theorem for $F$ (continuous", r"The implicit function theorem for $\mathsf C$ (continuous")
P(r"to $[\tau_e,\tau_e+\delta]$ with $F=0$ and", r"to $[\tau_e,\tau_e+\delta]$ with $\mathsf C=0$ and")
P(r"and the boxes, strict at $\tau_e$ with fixed margins and continuous in $\tau$, hold on", r"and $\sqrt{\Lambda_e}\le\bar Y$ and the boxes, which are strict at $\tau_e$ by (c) and continuous in $\tau$, hold on")
P(r"$\lambda,c,t$ are $C^1$ on each", r"$\lambda,\xi,t$ are $C^1$ on each")
P(r"$\ln\lambda$, $c$, $t$ are Lipschitz", r"$\ln\lambda$, $\xi$, $t$ are Lipschitz")
P(r"The curve is $ce_1+\lambda", r"The curve is $\xi e_1+\lambda")
# regularity
P(r"(Step~1: $e\in W^{7,\infty}$ in $x$, identities a.e.\ in $\tau$)", r"(Step~1: $e\in W^{6,\infty}$ in $x$; the third-order far identity is used in weak form; identities a.e.\ in $\tau$)")
P(r"with $e\in W^{7,\infty}$ in $x$;", r"with $e\in W^{6,\infty}$ in $x$;")
P(r"then $T_*\le t_{96}+\int_{\tau_a}^{27.15}\lambda^4<\infty$,", r"then $T_*\le t_{96}+1.001\int_{\tau_a}^{27.15}\lambda^4d\tau<\infty$ (as $t_\tau=\lambda^4(1-\vartheta)$),")
# F-4 and the crude factor
P(r"No derivative of $F_t$ is needed. \tH\ on top of the two certificates.", r"No derivative of $F_t$ is needed. \tH\ on top of the two certificates. (In this paragraph $F_b,F_t$ are constraint maps, not energies.)")
P(r"$\sqrt\Lambda\le2.29\cdot10^{-8}<5\cdot10^{-8}$ (\fn{t9_h1_clam_s180.json}); the factor $1.01$ for the full $\Lambda$ in the error term is \tH, room over $\times1000$",
  r"$\sqrt\Lambda\le2.285\cdot10^{-8}<5\cdot10^{-8}$ ($\times2.18$): base \fn{clam_wide.py}, error $\le2.99\cdot10^{-11}$ by Lemma ``crude transfer of $\Lambda$'' of \fn{step4_proof_v4.tex} (\fn{lambda_factor.py})")
P(r"\item \textbf{OPEN: the factor $1.01$ in \fn{h1_Lam}.} The passage of the full functional $\Lambda$ from the base to the true curve involves derivatives of $e$ up to order three; the factor is proved for the constraints only. Room over $\times1000$ in the error term."+"\n", "")
P(r"\fn{base_change.py}, \fn{graph_factor.py}, \fn{cone_ray.py}", r"\fn{base_change.py}, \fn{graph_factor.py}, \fn{lambda_factor.py}, \fn{alpha_shift.py}, \fn{cone_ray.py}")
# table rows
P(r"the foot of $x=0$ is $\theta=\pi$ by symmetry &", r"the foot of $x=0$ is $\theta=\pi$ (proof below) &")
P(r"$(3.66\cdot10^{-10},1.78\cdot10^{-9},1.67\cdot10^{-6})$ against $(10^{-8},10^{-6},10^{-3})$ &", r"$(3.658\cdot10^{-10},1.777\cdot10^{-9},1.665\cdot10^{-6})$ against $(10^{-8},10^{-6},10^{-3})$; $\times27.3$, $\times562$, $\times600$ (\fn{h2u_v33.json}) &")
P(r"$\times3.18$, $\times4.98$, $\times4.10$ (base and error) &", r"$\times3.18$, $\times4.98$, $\times4.10$ (\fn{h2f_result.json}) &")
P(r"\fn{h3}, windows & hold for every", r"\fn{h3}, windows $[y,1.5y]$, $y\in[50,253.125]$ & certified for $y\in[50,253.5]$; hold for every")
P(r"\fn{step4_proof_v4.tex} \S``Lemma O data'' and the fixed-$L$ family of v3.3; centres by (F-3); the $K_4$ bounds use $D_2(\tau^*)$ &",
  r"$L=50$, $X=3$, $M=0.12$: graph on $[-3,3]$; slope $0.03029\le0.08$; $|h''|\le0.009876\le0.03$; $\|h'''\|\le1.471\cdot10^{-4}\le0.004$; $|h'''|\le6.005\cdot10^{-5}$ and $|h''''|\le8.720\cdot10^{-4}$ against $M$ (\fn{t9_cone_v33.json}, \fn{t9_lemmaO_v33.json}); centres by (F-3) &")
P(r"\fn{h5}, far: the same & every centre", r"\fn{h5}, far: the same & $L=113$, $X=2$, $M=0.15$: slope $0.04153\le0.08$; $|h''|\le0.02031\le0.04$; $\|h'''\|\le6.669\cdot10^{-4}\le0.004$; $|h'''|\le3.335\cdot10^{-4}$ and $|h''''|\le0.01048$ against $M$ (\fn{t9_far_v32.json}, \fn{t9_h6_v32.json}); every centre")
P(r"cone at most $0.2581M^2$ (family of v3.2) and margin at least $\times1035$ (fixed $L$); far margin at least $\times14.41$; all use $D_2(\tau^*)$",
  r"cone $1.391\cdot10^{-5}\le M^2=0.0144$ ($\times1035$, \fn{h4loc_v33.json}); far $1.562\cdot10^{-3}\le M^2=0.0225$ ($\times14.4$, \fn{h4far_v38.json}); both use $D_2(\tau^*)$")
P(r"so one good time is enough. It remains to prove \fn{HandOffFar}.",
  r"""so one good time is enough. It remains to discuss the shift of $\alpha$, the parameter $\pi$ of the tip, and \fn{HandOffFar}.

\emph{Shift of $\alpha$.} \fn{h2}, \fn{h2f} and \fn{h3} contain $U_1$, which depends on $\alpha_1$. The certificates use $\tilde\alpha$ of the base; $|\alpha_1-\tilde\alpha|\le7.3\cdot10^{-13}$ by (F-4). This changes $\sqrt{E_j}$ by at most $1.55\cdot10^{-10}$, which is at most $4.62\cdot10^{-7}$ of the room to the threshold, in every shell and window \tC\ (\fn{alpha_shift.py}).

\emph{The tip.} For $\tau\in[\tau_a,27.15]$ let $\theta_\tau(x)$ be the parameter in gauge angle of the point of $\gamma(t(\tau))$ whose foot on the base is $x$. The point over $x=0$ lies on the axis and the graph is symmetric, so $\theta_\tau(0)$ is a fixed point of $\theta\mapsto-\theta$ modulo $2\pi$: it is $0$ or $\pi$. The foot-point map is continuous in $(\tau,x)$ (part (a) of the proof of Lemma~\ref{C1:lem:P2a}), so $\theta_\tau(0)$ does not depend on $\tau$. At the switch it is $\pi$, because the comparison there is made with $\alpha=\pi-sx$. So it is $\pi$ for all $\tau$. In the same way $\theta_\tau(\tilde\ell)=0$, and $x\mapsto\theta_\tau(x)$ decreases for all $\tau$. The curve parameter $p=e^{i\theta}$ of Lean and the gauge angle agree at the two fixed points and have the same orientation (Lemma~\ref{C1:lem:gauge}).

\emph{\fn{HandOffFar}.}""")
P(r"By symmetry $\theta(0)=\pi$ and $\theta(\tilde\ell)=0$.", r"By the preceding paragraph $\theta(0)=\pi$ and $\theta(\tilde\ell)=0$.")
P(r"let $\theta(x)$ be the parameter of the point", r"let $\theta(x)$ be the Lean parameter of the point")
P("\\emph{\\fn{HandOffFar}.}\n\nLet $x", "\\emph{\\fn{HandOffFar}.} Let $x")
