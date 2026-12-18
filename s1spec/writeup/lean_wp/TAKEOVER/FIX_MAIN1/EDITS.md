
### paper/hairclip.tex :: P1-abstract-1
F-1: abstract stated clauses not in the Lean conclusion (embeddedness, rate without time range, smooth far convergence, certified loss of embeddedness) as proved.

OLD:
```
We prove that an explicit smooth, embedded, reflection-symmetric planar curve $\Gamma_0$---a ``hair clip'' given by $3{,}762$ sine modes of its tangent angle---develops a finite-time curvature singularity under curve diffusion flow $\partial_t\gamma = -\kappa_{ss}\nu$. The singularity forms at a single point $p_\star$ on the symmetry axis at time $T < \infty$, with self-similar blow-up rate $\sup_\theta |\kappa(t,\theta)| \ge 0.33\,(T-t)^{-1/4}$ and local bending energy $\int \kappa^2 ds \ge 2.24/\lambda(t)$ on a collapsing tip arc of diameter $O(\lambda(t))$, while the curve converges smoothly away from $p_\star$. The singularity is modelled on the non-embedded one-loop self-similar shrinker $S_1$, which possesses a single transverse double point; consequently, embeddedness is necessarily lost before the singular time (and is certified lost by the hand-off time $t_1 \approx 4.59786$).
```
NEW:
```
We prove, conditional on four explicit hypothesis records (\fn{Cert1}--\fn{Cert4}, Section~\ref{ss:trust}), that an explicit smooth, reflection-symmetric planar curve $\Gamma_0$---a ``hair clip'' given by $3{,}762$ sine modes of its tangent angle---develops a finite-time curvature singularity under curve diffusion flow $\partial_t\gamma = -\kappa_{ss}\nu$. The Lean theorem \fn{hairclip_blowup} states: the maximal flow from $\Gamma_0$ has finite maximal time $T$; there is a hand-off time $t_1 > 0$ with $T - t_1 \le 2.1\times 10^{-17}$; and for every $t \in [t_1, T)$ there is a point within $(13.2 + C_p)\lambda(t)$ of a fixed axis point $p_\star$ where $\abs{\kappa(t,\cdot)} \ge 0.33\,(T-t)^{-1/4}$, the bending energy of a tip arc near $p_\star$ is at least $2.24/\lambda(t)$, and the curvature stays bounded away from $p_\star$ and is unbounded near it as $t \uparrow T$. Further facts are established outside the Lean theorem, by certified computation or hand proof (Proposition~\ref{prop:outside}). They include: $\Gamma_0$ is embedded; the hand-off time is $t_1 \approx 4.59786$; and $\gamma(t_1)$ self-intersects, so embeddedness is lost before the singular time. That loss is expected, because the model is the non-embedded one-loop self-similar shrinker $S_1$, which has a single transverse double point.
```

### paper/hairclip.tex :: P1-abstract-2
F-3/F-4: the certificates are not all pure numerics; Cert4 carries the C-1 hand link.

OLD:
```
with four explicit, auditable computer-assisted certificates (\fn{Cert1}--\fn{Cert4}) verified in outward-rounded ball and interval arithmetic (\fn{arb} and CAPD).
```
NEW:
```
with four explicit hypothesis records (\fn{Cert1}--\fn{Cert4}). Most of their fields are fixed-number claims checked in outward-rounded ball and interval arithmetic (\fn{arb} and CAPD). Some fields are analytic statements not yet proved in Lean (\fn{HJWCert}, \fn{FluxShellNumW.W57}, \fn{F3Reg}, and $24$ closed-form fields of \fn{NumUCanonOC}). \fn{Cert4} also carries the hand-proved identification C-1 of the Step-4 validated numerical solution with the Lean flow.
```

### paper/hairclip.tex :: P2-main-theorem
F-1: Theorem 1.1 restated as exactly the Lean conclusion (hairclip_blowup + EndgameConclusion, constants hairclipConsts: abar=1e-6); clauses not in Lean moved to Prop. 'Established outside the Lean theorem' with [C]/[H] labels and sources. Rate now on [t1,T) only. Lambda1 lower bound, t1 interval, abar 2.14039e-7, embeddedness, trapping, smooth far convergence, self-intersection moved.

OLD:
```
Let $\Sset$ denote the certified set of one-loop shrinkers $S_1$ of Definition~\ref{def:Sset}, and let $\Gamma_0$ be the explicit $3{,}762$-mode trigonometric curve of Definition~\ref{def:G0}. Our main result is the Lean-verified theorem \fn{hairclip_blowup} (\fn{CWFlow/HairclipMain.lean}), parameterized explicitly by the four computer-assisted certificates \fn{Cert1}--\fn{Cert4} audited in Section~\ref{s:audit}.

\begin{theorem}[Main Theorem; \fn{hairclip_blowup}]\label{thm:main}
Let $S_1 \in \Sset$, let $\Gamma_0$ be the curve of Definition~\ref{def:G0} with closure root $b_2^*$, and let $\gamma : [0, T_*) \times \mathbb{S}^1 \to \C$ be the unique maximal smooth curve diffusion flow starting from $\Gamma_0$. Assume the external certificates \fn{Cert1_ShrinkerS1}, \fn{Cert2_LinearCoercivity}, \fn{Cert3_PointwiseTables}, and \fn{Cert4_Step4Handoff}. Then:
\begin{enumerate}[label=\textup{(\roman*)},leftmargin=2.2em,itemsep=2pt]
\item \emph{Initial geometry and hand-off.} $\Gamma_0$ is $C^\infty$ (real-analytic), $2\pi$-periodic, embedded, and reflection-symmetric about the $x$-axis. The maximal existence time $T = T_*$ is finite, and there exist a hand-off time $t_1 \in [4.5978574775,\, 4.5978586144]$ and scale $\lambda_1 \in [6.49\times 10^{-5},\, 6.75\times 10^{-5}]$ such that
\[
0 < T - t_1 \le \frac{\lambda_1^4}{1 - 4\bar a} \le 2.1\times 10^{-17}, \qquad \bar a := \sup_{\tau \ge \tau_1} \abs{a(\tau)} \le 2.14039\times 10^{-7}.
\]
\item \emph{Self-similar blow-up rate.} For every $t \in [0, T)$, there exists $\theta \in \R$ such that
\[
\abs{\kappa(t,\theta)} \ge 0.33\,(T - t)^{-1/4}.
\]
\item \emph{Single singular point and local bending energy.} There exist an axis point $p_\star \in \R \subset \C$ and a scale function $\lambda : [t_1, T) \to (0,\infty)$ satisfying $\lambda(t) = (T-t)^{1/4}(1 + O(\bar a))$ such that for all $t \in [t_1, T)$ there is a collapsing tip arc $[a(t), b(t)]$ with $b(t)-a(t) \le 2\pi$ satisfying
\[
\norm{\gamma(t,\theta) - p_\star} \le (13.2 + C_p)\,\lambda(t) \quad (\forall \theta \in [a(t),b(t)]),
\]
where $C_p = 10^{-6}/(\tfrac{1}{4} - 10^{-6})$, together with the local and total bending energy lower bounds
\[
\int_{a(t)}^{b(t)} \kappa(t,\theta)^2 \norm{\gamma_\theta(t,\theta)}\,d\theta \ge \frac{2.24}{\lambda(t)}, \qquad \int_{\mathbb{S}^1} \kappa^2\,ds \ge \frac{2.24}{\lambda(t)}.
\]
\item \emph{Global trapping, smooth far convergence, and loss of embeddedness.} In rescaled variables $(\tau, \Gamma)$ for $\tau \ge \tau_1$, the curve remains trapped in a shrinking tube about $S_1$: $\abs{\alpha(\tau)} \le 1.5\times 10^{-4}$ and $\sqrt{\Lam(\tau)} \le 5.31\times 10^{-8}$, decaying at rate $\varrho \ge 2.6792\times 10^{-3}$ to the floor $\sqrt{\Lam_F} \le 9.8972\times 10^{-10}$ and $\abs{\alpha} \le 6.8824\times 10^{-7}$. Away from $p_\star$, $\gamma(t) \to \gamma(T)$ smoothly as $t \uparrow T$. Moreover, $\gamma(t_1)$ has a certified transverse self-intersection, so embeddedness is lost on $(0, t_1]$.
\end{enumerate}
\end{theorem}
```
NEW:
```
Let $\Sset$ denote the certified set of one-loop shrinkers $S_1$ of Definition~\ref{def:Sset}, and let $\Gamma_0$ be the explicit $3{,}762$-mode trigonometric curve of Definition~\ref{def:G0}. Our main result is the Lean theorem \fn{CWFlow.Hairclip.hairclip_blowup} (\fn{lean/CWFlow/HairclipMain.lean}; the hypothesis records are defined in \fn{lean/CWFlow/Hairclip/Main/Statement.lean}). Theorem~\ref{thm:main} states what that theorem concludes, and nothing more.

The constants are those of \fn{M1.hairclipConsts} (\fn{lean/CWFlow/Hairclip/M1Assemble.lean}:36):
\[
\bar a = 10^{-6},\quad C_p = 10^{-6}/(\tfrac14 - 10^{-6}),\quad \Theta = 6.782,\quad \ell = 20.53,\quad \rho_{\mathrm{tip}} = 13.2.
\]
Here $\bar a = 10^{-6}$ is the a-priori bootstrap bound $\abs{a},\abs{b} \le 10^{-6}$ (member \fn{F2}). It is not the sharper certified value of Proposition~\ref{prop:outside}. Results that are true by certified computation or by hand proof, but are not part of the Lean conclusion, are collected separately in Proposition~\ref{prop:outside}.

\begin{theorem}[Main Theorem; Lean \fn{hairclip_blowup}]\label{thm:main}
Let $S$ be a \fn{Shrinker} and $D$ slow-manifold data (\fn{SlowData6}), and assume the four hypothesis records \fn{Cert1_ShrinkerS1}, \fn{Cert2_LinearCoercivity}, \fn{Cert3_PointwiseTables} and \fn{Cert4_Step4Handoff} for $(S, D)$ (Section~\ref{ss:trust}). Then there exist:
\begin{itemize}[leftmargin=2em,itemsep=1pt]
\item $b_2^* \in [b_{2,\mathrm{lo}}, b_{2,\mathrm{hi}}]$ with $C(b_2^*) = 0$;
\item a maximal time $T_* \in [0,\infty]$;
\item a map $\Phi : \R \times \mathbb{S}^1 \to \C$, written $\gamma(t,\cdot)$ for its $2\pi$-periodic lift;
\end{itemize}
such that the following hold.
\begin{enumerate}[label=\textup{(\alph*)},leftmargin=2.2em,itemsep=2pt]
\item \emph{Flow.} $\Phi(0) = \Gamma_0 = X^0(b_2^*,\cdot)$, and $\Phi$ is the maximal curve diffusion flow from $\Gamma_0$ in the sense of \fn{IsMaximalCDF} (\fn{Curve/Endgame.lean}:39). That is, $\Phi$ is a smooth flow on $[0,T]$ for every $0 < T$ with $T < T_*$. Any flow from the same initial curve on some $[0,T]$ has $T < T_*$ and agrees with $\Phi$ on $[0,T]$.
\item \emph{Symmetry.} $\overline{\Phi(t, p^{-1})} = \Phi(t, p)$ for $0 \le t < T_*$ and $p \in \mathbb{S}^1$.
\item \emph{Blow-up.} There exist $t_1, \lambda_1, T \in \R$, a scale function $\lambda$, a centre function $p$, and an axis point $p_\star \in \R \subset \C$, such that
\[
0 < t_1 < T, \qquad 0 < \lambda_1 \le 6.75\times 10^{-5}, \qquad T - t_1 \le 2.1\times 10^{-17},
\]
and the clauses of \fn{EndgameConclusion} (\fn{Curve/Endgame.lean}:112) hold:
\begin{enumerate}[label=\textup{(\roman*)},leftmargin=2em,itemsep=1pt]
\item $T_* = T < \infty$, and no curve diffusion flow from $\Gamma_0$ exists on $[0, T']$ with $T' \ge T$;
\item $T - t_1 \le \lambda(t_1)^4/(1-4\bar a)$. For all $t \in [t_1, T)$, $\lambda(t)^4/(1+4\bar a) \le T - t \le \lambda(t)^4/(1-4\bar a)$. Also $\lambda(t) \to 0$ as $t \uparrow T$;
\item $\norm{p(t) - p_\star} \le C_p\,\lambda(t)$ for $t \in [t_1, T)$, and $p(t) \to p_\star$ as $t \uparrow T$;
\item \emph{Rate.} For every $t \in [t_1, T)$ there is $\theta$ such that
\[
\norm{\gamma(t,\theta) - p_\star} \le (\rho_{\mathrm{tip}} + C_p)\lambda(t), \qquad \abs{\kappa(t,\theta)} \ge \frac{\Theta}{\ell\,(1+4\bar a)^{1/4}}\,(T-t)^{-1/4} \ge 0.33\,(T-t)^{-1/4}.
\]
The constant is $\Theta/(\ell(1+4\bar a)^{1/4}) = 0.33034\ldots$. The last inequality is \fn{Numerics.rate_const}, proved by \fn{norm_num};
\item \emph{Tip energy.} For every $t \in [t_1, T)$ there is a parameter interval $[a(t), b(t)]$ with $0 \le b(t) - a(t) \le 2\pi$, mapped into the disc of radius $(\rho_{\mathrm{tip}} + C_p)\lambda(t)$ about $p_\star$, such that
\[
\int_{a(t)}^{b(t)} \kappa^2 \norm{\gamma_\theta}\,d\theta \ge \frac{\Theta^2}{\ell\,\lambda(t)}, \qquad \int_{\mathbb{S}^1}\kappa^2\,ds \ge \frac{\Theta^2}{\ell\,\lambda(t)}, \qquad \frac{\Theta^2}{\ell} \ge 2.24 \;(\fn{Numerics.tip_energy_const});
\]
\item $\int \kappa^2\,ds \to \infty$ as $t \uparrow T$;
\item \emph{Single singular point.} For every $r_0 > 0$, $\kappa$ is bounded on $\{(t,\theta) : t \in [t_1,T),\ \norm{\gamma(t,\theta) - p_\star} \ge r_0\}$, and $\sup\{\abs{\kappa(t,\theta)} : \norm{\gamma(t,\theta)-p_\star} < r_0\}$ is unbounded as $t \uparrow T$.
\end{enumerate}
\end{enumerate}
\end{theorem}

\begin{remark}[What the Lean statement does not say]\label{rem:main_scope}
\mbox{}
\begin{enumerate}[label=\textup{(\arabic*)},leftmargin=2em,itemsep=1pt]
\item The rate, the tip energy and the single-point clauses hold on $[t_1, T)$ only. On $[0, t_1)$ the theorem asserts only (a) and (b).
\item Lean asserts only $0 < t_1$; the numerical value of $t_1$ is not part of the theorem.
\item $\lambda_1$ is a witness with $0 < \lambda_1 \le 6.75\times 10^{-5}$. In the proof it is the Step-4 hand-off scale \fn{P1.lam}. The statement does not equate $\lambda_1$ with $\lambda(t_1)$, and it gives no lower bound on $\lambda_1$. The far-field constant $K_{\mathrm{far}} = 0.0036/\lambda_1$ enters the constant record but no conclusion clause.
\item The shrinker $S$ and the data $D$ are universally quantified and do not occur in the conclusion. The existence of a shrinker satisfying \fn{Cert1} enters through \fn{hairclip_blowup_exists}, whose hypothesis is that some $(S, D, B_f)$ satisfies \fn{Cert1}--\fn{Cert4}. Lean does not construct $S_1$; that construction is Theorem~\ref{thm:S1} (certified computation).
\item Lean proves existence of a zero $b_2^*$ in the interval (IVT from \fn{ClosureSigns}). Its uniqueness, by the Krawczyk test, is not proved in Lean.
\item Embeddedness of $\Gamma_0$, trapping in the rescaled frame, smooth convergence away from $p_\star$, and the self-intersection of $\gamma(t_1)$ are not part of the Lean theorem (Proposition~\ref{prop:outside}).
\end{enumerate}
\end{remark}

\begin{proposition}[Established outside the Lean theorem]\label{prop:outside}
The following statements are not part of \fn{hairclip_blowup}. Each item says how it is established: [C] certified computation (\fn{arb}/CAPD, pinned records) or [H] hand proof.
\begin{enumerate}[label=\textup{(\roman*)},leftmargin=2.2em,itemsep=2pt]
\item\label{out:G0} \emph{Initial curve.} [C] $\Gamma_0$ is embedded (Proposition~\ref{prop:G0}(c); \fn{s1spec/step4/STEP4_RESULT.md}, row $\Gamma_0$ (T2)). This check is not yet part of \fn{certificates/verify_all.py} (punchlist P3.5).

[C] $b_2^*$ is the unique zero of $C$ in the interval (Krawczyk; \fn{cert4_step4/verify_gamma0_and_curvjets.py}).

Elementary: $\Gamma_0$ is real-analytic, being a finite sine series of the tangent angle. Lean proves separately, in \fn{C1/Gamma0.lean}, that $X^0(b_2,\cdot)$ is $C^\infty$, has constant speed $L_0/(2\pi)$ and is reflection symmetric, and that it is $2\pi$-periodic when $C(b_2) = 0$.
\item\label{out:t1} \emph{Hand-off numbers.} [C] $t_1 \in [4.5978574775,\, 4.5978586144]$, measured as time since $\Gamma_0$ (\fn{s1spec/step4/STEP4_RESULT.md}:66, 138; stage \fn{t1clock}, pinned in \fn{s1spec/step4/p2/out/FINAL_manifest.json}).

[C] $\lambda_1 \in [6.49\times 10^{-5},\, 6.75\times 10^{-5}]$ (\fn{t1clock.json} gives $[6.4920\times 10^{-5}, 6.7401\times 10^{-5}]$; recorded in \fn{archive/s1spec/writeup/paper_v1/numbers/R10_REPORT.md}:28).

[H] These numbers describe the Lean flow $\Phi$ only through the identification C-1 (Section~\ref{ss:c1}), which is a hand proof carried inside \fn{Cert4}.
\item\label{out:abar} \emph{Sharper modulation bound.} [C] $\bar a = \bar b \le 2.14039\times 10^{-7}$ (D1 \fn{mod_sups}, \fn{s1spec/step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json}, key \fn{1.5e-4.sup_ab}). In Lean this value is the constant \fn{SA.abar} (\fn{SA/Consts.lean}:168) used by Lemma~S(A). The endgame constants of Theorem~\ref{thm:main} use $\bar a = 10^{-6}$ instead.
\item\label{out:trap} \emph{Trapping numbers.} [C] In rescaled variables, for $\tau \ge \tau_1$: $\abs{\alpha(\tau)} \le 1.5\times 10^{-4}$, $\sqrt{\Lam(\tau)} \le 5.31\times 10^{-8}$, decay at rate $\varrho \ge 2.6792\times 10^{-3}$ to the floor $\sqrt{\Lam_F} \le 9.8972\times 10^{-10}$, and $\abs{\alpha} \le 6.8824\times 10^{-7}$. Source: verifier \fn{fin13v4c}, \fn{s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json}, keys \fn{tail.*}; \fn{s1spec/step3nl_v4c/V4C_REPORT.md}. Inside Lean these quantities appear as bootstrap members and through \fn{CellsCert} (\fn{Cert3}). They are not stated in the conclusion.
\item\label{out:far} \emph{Smooth convergence away from $p_\star$.} [H] $\gamma(t) \to \gamma(T)$ smoothly away from $p_\star$, via \fn{(P3')} and the uniform window bounds. A Lean version of \fn{(P3')} exists (\fn{Hairclip/P3/*}), but it is not connected to \fn{hairclip_blowup}. Lean proves only the curvature bound away from $p_\star$, (vii) of Theorem~\ref{thm:main}.
\item\label{out:emb} \emph{Loss of embeddedness.} [C] The Step-4 solution at $t_1$ has a certified transverse self-intersection (slab~180; stage \fn{t9_axis_crossing}, \fn{s1spec/step4/STEP4_RESULT.md}:60, pinned in \fn{s1spec/step4/p2/out/FINAL_manifest.json}).

[H] Through C-1 this applies to $\gamma(t_1)$, so embeddedness is lost on $(0, t_1]$.
\end{enumerate}
\end{proposition}
```

### paper/hairclip.tex :: P3-G0-a
F-2 (P3.5 wording)/F-1: Lean ClosureSigns is non-strict; uniqueness outside Lean.

OLD:
```
with contraction factor $3.751\times 10^{-25} < 10^{-10}$, giving a unique root $b_2^* \in X$.
```
NEW:
```
with contraction factor $3.751\times 10^{-25} < 10^{-10}$, giving a unique root $b_2^* \in X$. In Lean, \fn{Cert4} carries only the weaker non-strict disjunction \fn{Main.ClosureSigns} (\fn{Main/Statement.lean}:168), and the existence of a root follows by the IVT. Uniqueness is not used in Lean and is not proved there.
```

### paper/hairclip.tex :: P3-G0-c
F-1: embeddedness labelled as certified computation outside Lean.

OLD:
```
with slot half-gap $\ge 0.0248219$. Hence $\Gamma_0$ is embedded.
```
NEW:
```
with slot half-gap $\ge 0.0248219$. Hence $\Gamma_0$ is embedded. This is a certified computation (\fn{s1spec/step4/STEP4_RESULT.md}, row $\Gamma_0$ (T2)). It is not part of the Lean theorem and not yet part of \fn{certificates/verify_all.py} (punchlist P3.5).
```

### paper/hairclip.tex :: P3-G0-note
F-1/F-3: self-intersection is a certified computation applied via C-1, outside Lean.

OLD:
```
Hence $\gamma(t_1)$ is already non-embedded.
```
NEW:
```
Hence the Step-4 solution at $t_1$ is already non-embedded (stage \fn{t9_axis_crossing}, \fn{s1spec/step4/STEP4_RESULT.md}:60). It applies to the Lean flow $\gamma(t_1)$ through the hand-proved identification C-1 (Section~\ref{ss:c1}). It is not part of the Lean theorem.
```

### paper/hairclip.tex :: P4-fig-c3
Stale citation (punchlist §0.4): Flux2 route superseded by Flux3/FluxM.

OLD:
```
\fn{E02S}, \fn{EIS}, \fn{SA}, \fn{Flux2},\\ \fn{Cells} ($18{,}879$ leaves), \fn{ModM}};
```
NEW:
```
\fn{E02S}, \fn{EIS}, \fn{SA}, \fn{Flux3}/\fn{FluxM},\\ \fn{Cells} ($18{,}879$ leaves), \fn{ModM}};
```

### paper/hairclip.tex :: P4-fig-s3
Stale citation: Zone3 -> Zone3V2 + Z3D; Lemma U via PropU; final glue endgame_handOff_8.

OLD:
```
\fn{LemmaU}, \fn{Zone3}, \fn{H6/EndFace},\\ \fn{Bootstrap}, \fn{M1.endgame_of_BS}};
```
NEW:
```
\fn{LemmaU/PropU}, \fn{Zone3V2}, \fn{Z3D},\\ \fn{Bootstrap}, \fn{Glue.endgame_handOff_8}};
```

### paper/hairclip.tex :: P4-tab-EI
Stale citation: Flux2 -> Flux3/FluxM.

OLD:
```
$E_I = V_0^2 + \eps_I V_2^2$; \fn{EIS/*}, \fn{Flux2/*} \\
```
NEW:
```
$E_I = V_0^2 + \eps_I V_2^2$; \fn{EIS/*}, \fn{Flux3/*}, \fn{FluxM/*} \\
```

### paper/hairclip.tex :: P4-tab-mw
Stale citation: LemmaU/Closure.lean -> PropU/PropUCanon.

OLD:
```
$\E^\rho_j$ ($j\le 2$); \fn{LemmaU/Closure.lean} \\
```
NEW:
```
$\E^\rho_j$ ($j\le 2$); \fn{LemmaU/PropU.lean}, \fn{Glue/PropUCanon.lean} \\
```

### paper/hairclip.tex :: P4-tab-strip
Stale citation.

OLD:
```
U-fine $\hat B^{\mathrm{fine}}$; \fn{LemmaU/Closure.lean} \\
```
NEW:
```
U-fine $\hat B^{\mathrm{fine}}$; \fn{LemmaU/PropU.lean} (\fn{uFine_holds}) \\
```

### paper/hairclip.tex :: P4-tab-z3
Stale citation: Zone3/Assemble -> Z3D, LemmaNCanon.

OLD:
```
Outer ramp $\Delta^R$; \fn{Zone3/Assemble.lean} \\
```
NEW:
```
Outer ramp $\Delta^R$; \fn{Z3D/*} (\fn{zoneIIICore_bsCanon}), \fn{Glue/LemmaNCanon.lean} \\
```

### paper/hairclip.tex :: P4-tab-cyl
Stale citation: Zone3/Assemble -> Zone3V2.

OLD:
```
Lemma~O, \fn{H6/EndFace.lean}, \fn{Zone3/Assemble.lean} \\
```
NEW:
```
Lemma~O, \fn{Zone3V2/*} \\
```

### paper/hairclip.tex :: P4-sec-title
Stale citation in title.

OLD:
```
\subsection{\texorpdfstring{Inner energy blocks ($E_0, E_2, E_I$), \fn{ModM} continuation, and \fn{Flux2}}{Inner energy blocks (E0, E2, EI), ModM continuation, and Flux2}}
```
NEW:
```
\subsection{\texorpdfstring{Inner energy blocks ($E_0, E_2, E_I$), \fn{ModM} continuation, and the flux lemma}{Inner energy blocks (E0, E2, EI), ModM continuation, and the flux lemma}}
```

### paper/hairclip.tex :: P4-flux-head
Stale citation.

OLD:
```
\paragraph{Flux lemma v2 and reflected-integral absorption (\fn{Flux2/*}).}
```
NEW:
```
\paragraph{Flux lemma v2 and reflected-integral absorption (\fn{Flux3/*}, \fn{FluxM/*}).}
```

### paper/hairclip.tex :: P4-flux-body
Stale citation: Flux2/Flux2.lean (NumFlux2, flux2_I3p_holds) is superseded.

OLD:
```
and \fn{Flux2/Flux2.lean} derives the combined integrated condition \fn{I3p}:
```
NEW:
```
and \fn{Flux3/Traj.lean} (\fn{flux2_I3p_traj}) with \fn{FluxM/Canon.lean} (\fn{fluxObligation_bsCanon}) derives the combined integrated condition \fn{I3p} along the trajectory. The earlier record \fn{Flux2.NumFlux2} is false in its Lean form and is not reachable from \fn{hairclip_blowup} (punchlist P2.3):
```

### paper/hairclip.tex :: P4-flux-nums
Clarify that the quoted numbers are not the Lean literals (no number changed).

OLD:
```
combined pointwise margin $\times 4.804$).
```
NEW:
```
combined pointwise margin $\times 4.804$). These values are from the v37 flux record (\fn{fix13_v37chain/flux/out}). The Lean route uses the re-chosen constant table \fn{Flux2/ConstsR.lean} (gate PF, \fn{s1spec/writeup/lean_wp/TAKEOVER/GATES/}), whose literals differ.
```

### paper/hairclip.tex :: P4-LU
Stale citation.

OLD:
```
\item \emph{Lemma U (\fn{LemmaU/Closure.lean}, \fn{lemmaU_v44.tex}).}
```
NEW:
```
\item \emph{Lemma U (\fn{LemmaU/PropU.lean}: \fn{uCrude_holds}, \fn{uFine_holds}; \fn{Glue/PropUCanon.lean}; \fn{lemmaU_v44.tex}).}
```

### paper/hairclip.tex :: P4-LU-bfine
Number matched to Lean BhFine (Spec.lean, @cert bhat101 facts.ufine).

OLD:
```
$\hat B^{\mathrm{fine}} = (4.8722\times 10^{-6},\, 2.6267\times 10^{-4},\, 0.025848)$
```
NEW:
```
$\hat B^{\mathrm{fine}} = (4.87165\times 10^{-6},\, 2.62614\times 10^{-4},\, 0.02582)$ (Lean \fn{LemmaU.BhFine}, \fn{LemmaU/Spec.lean}:46--54; certified per-cell maxima, \fn{s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json}, key \fn{facts.ufine})
```

### paper/hairclip.tex :: P4-Z3-head
Stale citation + numbers matched to the Lean zone-III box (padded b1, bz).

OLD:
```
\item \emph{Zone III and \fn{H6/EndFace.lean} (\fn{Zone3/Assemble.lean}).} On $[253, 379.5]\lambda_1$, Zone~III bounds $(b_0,b_1,b_z) \le (0.10032, 0.41974, 0.014291)$
```
NEW:
```
\item \emph{Zone III and the cylinder families (\fn{Z3D/*}, \fn{Zone3V2/*}; earlier route \fn{H6/EndFace.lean}).} On $[253, 379.5]\lambda_1$, Zone~III bounds $(b_0,b_1,b_z) \le (0.10032, 0.42016, 0.014306)$ (Lean \fn{LemmaU.zoneIIIBox_input}, \fn{LemmaU/Spec.lean}:136--141, the minimal pad of \fn{s1spec/step3nl_v4c_uexport}; proved in \fn{Z3D/*})
```

### paper/hairclip.tex :: P4-Z3-tail
Stale citation: the Lean route differs from the quoted v44 numbers; cite actual Lean route and its margin.

OLD:
```
with minimum margin $\times 1.85$ (\fn{h6Closure_B4_drift}).
```
NEW:
```
with minimum margin $\times 1.85$ (\fn{h6Closure_B4_drift}). The figures in this item from ``Purely inside Lean'' on describe the earlier route \fn{H6/EndFace.lean}. The Lean chain behind \fn{hairclip_blowup} uses the restated route \fn{Zone3V2/*}: \fn{h6GeomCone_v2_holds}, \fn{h6GeomFar_v2_holds}, the constants of \fn{Zone3V2/Lit.lean} (gate \fn{GZ_H6}), and minimum margin $\times 1.53$ (cone slope, \fn{Zone3V2/Numbers.lean} \fn{h6_strict_v2}). The far part uses the hand-off hypothesis \fn{HandOffFar}, which is inside \fn{Cert4}.
```

### paper/hairclip.tex :: P5-p1p2
F-1: label t1 interval as outside Lean.

OLD:
```
Step~4 transports $\Gamma_0$ to the hand-off time $t_1 \in [4.5978574775, 4.5978586144]$ in two validated phases
```
NEW:
```
Step~4 transports $\Gamma_0$ to the hand-off time $t_1 \in [4.5978574775, 4.5978586144]$ (time since $\Gamma_0$; certified computation, not part of the Lean theorem, Proposition~\ref{prop:outside}\ref{out:t1}) in two validated phases
```

### paper/hairclip.tex :: P5-c1-intro
F-3: C-1 is a hand link inside Cert4; was presented as formalized.

OLD:
```
To eliminate all unverified parabolic-regularity and continuation citations from Step~4, Identification C-1 (\fn{C1_identification_v44.tex}) is formalized in Lean~4 (\fn{C1/Gamma0.lean}, \fn{C1/GaugePDE.lean}, \fn{C1/Uniqueness.lean}, \fn{HairclipGlue/C1Main.lean}):

```
NEW:
```
Identification C-1 (\fn{C1_identification_v44.tex}) says that the Step-4 validated numerical solution (P1 Galerkin limit, then P2 normal graph) is the Lean maximal flow $\Phi$ from $\Gamma_0$ on $[0, t_1]$, and that $T_* > t_1$. \textbf{C-1 is a hand proof and is not formalized end to end.} Its conclusion enters \fn{hairclip_blowup} as part of \fn{Cert4_Step4Handoff}. The field \fn{handoff} (\fn{HairclipMain.lean}:46) is stated directly about every maximal flow $\Phi$ from $\Gamma_0$: it asserts $0 < t_1 < T_*$, $\lambda_1 \le 6.75\times 10^{-5}$, \fn{HandOffFar}, and the hand-off bounds \fn{HandOffWith} for $\Phi$ at $t_1$. So \fn{Cert4} is not purely validated integration. It also contains the identification of the enclosed numerical solution with $\Phi$. The Lean pieces below support the hand argument; the bridge from a (P1)/(P2) solution to a Lean \fn{IsFlow} is not formalized (punchlist P6.2). The Lean pieces are in \fn{C1/Gamma0.lean}, \fn{C1/GaugePDE.lean}, \fn{C1/Uniqueness.lean} and \fn{HairclipGlue/C1Main.lean}:

```

### paper/hairclip.tex :: P5-c1-c
F-3: T*>t1 is taken from Cert4 in the Lean theorem.

OLD:
```
\fn{Tstar_gt_of_bendingEnergy_bdd} rules out finite-time blow-up prior to $t(27.15) \ge t_1$, so $T_* > t_1$. Consequently, \fn{H6_at_time_of_maximal} proves \fn{Step3.H6} at $t_1$ automatically,
```
NEW:
```
\fn{Tstar_gt_of_bendingEnergy_bdd} rules out finite-time blow-up prior to $t(27.15) \ge t_1$, so $T_* > t_1$. This step is part of the hand argument: \fn{hairclip_blowup} takes $0 < t_1 < T_*$ from \fn{Cert4} rather than deriving it. Given that, \fn{H6_at_time_of_maximal} proves \fn{Step3.H6} at $t_1$ inside Lean, and it is used in \fn{hairclip_blowup}. Also,
```

### paper/hairclip.tex :: P5-endgame-T
F-1: Lean uses abar = 1e-6 and lambda(t1).

OLD:
```
$T - t_1 = \int_{\tau_1}^\infty \lambda^4 d\tau \le \lambda_1^4/(1-4\bar a) \le 2.1\times 10^{-17}$, and $p(t) \to p_\star$.
```
NEW:
```
$T - t_1 = \int_{\tau_1}^\infty \lambda^4 d\tau \le \lambda(t_1)^4/(1-4\bar a) \le 2.1\times 10^{-17}$ with $\bar a = 10^{-6}$ (\fn{Numerics.time_const}), and $p(t) \to p_\star$.
```

### paper/hairclip.tex :: P5-endgame-smooth
F-1: smooth far convergence moved outside Lean.

OLD:
```
while \fn{(P3')} and the uniform window bounds yield smooth convergence $\gamma(t) \to \gamma(T)$ away from $p_\star$.
```
NEW:
```
for $t \in [t_1, T)$. Separately, \fn{(P3')} and the uniform window bounds yield smooth convergence $\gamma(t) \to \gamma(T)$ away from $p_\star$. That is a hand argument and not part of the Lean theorem (Proposition~\ref{prop:outside}\ref{out:far}); Lean proves only that the curvature is bounded away from $p_\star$.
```

### paper/hairclip.tex :: P6-trust
F-2/F-3/F-4 + stale citations: rewrote trust-boundary list field-for-field from Main/Statement.lean; removed SA_level_statement, SA_leaf_statement, Flux2.*, NumFlux2, ModM.NumNl, E02S.NumE0T/NumE0N/NumGard/NumE02T (now inside E02Num); labelled analytic fields; noted maxRecDepth; C-1 in Cert4; manifest v40; removed 'reduces exclusively' overclaim.

OLD:
```
\item \emph{Zero-gap deductive spine in Lean~4.} The top-level theorem \fn{CWFlow.Hairclip.hairclip_blowup} (\fn{lean/CWFlow/HairclipMain.lean}) stitches together the Curve PDE library, C-1 identification, Step-3 bootstrap, \fn{Flux2}, \fn{SA}, \fn{ModM}, \fn{Cells}, \fn{LemmaU}, \fn{Zone3}, \fn{H6/EndFace}, and \fn{M1Assemble} under the standard kernel axioms \fn{[propext, Classical.choice, Quot.sound]} alone, with zero \fn{sorry}, zero custom \fn{axiom}, and zero \fn{native_decide}. All structural implications---including gauge invariance, $L^2$-uniqueness, end-face separation, bootstrap first touch, and endgame blow-up---are kernel-checked.
\item \emph{Explicit external trust boundary (\fn{Cert1}--\fn{Cert4}).} Numerical constants, CAPD ODE enclosures, $3\times 3$ and $8\times 8$ Gram matrices, pointwise coefficient tables, branch-and-bound cell evaluations, and Step-4 slab enclosures enter strictly through four explicit hypothesis records:
\begin{itemize}[leftmargin=1.5em,itemsep=1pt]
\item \fn{Cert1_ShrinkerS1}: an abstract \fn{Shrinker} $S_1$, \fn{SlowData5} $D$ with continuous $f_3$, \fn{TipEncl}, and \fn{Num.TipS}.
\item \fn{Cert2_LinearCoercivity}: \fn{E02S.NumSpectral}, \fn{ModM.NumMod}, \fn{ModM.NumModE0}, and \fn{ModM.NumNl}.
\item \fn{Cert3_PointwiseTables}: \fn{EIS.NumEIW}, \fn{EIS.NumEIT}, \fn{E02S.NumE0T}, \fn{E02S.NumE0N}, \fn{E02S.NumGard}, \fn{E02S.NumE02T}, \fn{ModM.NumModFF}, \fn{SA_level_statement}, \fn{SA_leaf_statement}, \fn{Flux2.Flux2Consts}, \fn{Flux2.Flux2Arith}, \fn{Flux2.NumFlux2}, and \fn{Cells.CellsCert totS A15.table}.
\item \fn{Cert4_Step4Handoff}: hand-off time $0 < t_1 < T_*$, frame point $P_1$ with $\lambda_1 \le 6.75\times 10^{-5}$, and \fn{Step3.HandOff} at $(0, P_1)$.
\end{itemize}
\item \emph{Reproducible verification and polarity audit.} Every \fn{@cert}-tagged Lean constant is verified in exact rational arithmetic against SHA-256-pinned JSON/text outputs by \fn{numerics_table.py --strict --require-pin}, re-checked at the Lean \fn{Expr} AST level for inequality direction, negation, and downstream binder polarity, and backed by \fn{certificates/verify_all.py} (re-evaluating symbolic formulas through \fn{ArbPrinter} at 256-bit \fn{arb} precision and checking \fn{MANIFEST_addendum.json} + \fn{FINAL_manifest_v38/v39.json}). Thus, trusting Theorem~\ref{thm:main} reduces exclusively to trusting the Lean~4 kernel, \fn{python-flint}/\fn{arb}, and CAPD.

```
NEW:
```
\item \emph{Deductive spine in Lean~4.} The top-level theorem \fn{CWFlow.Hairclip.hairclip_blowup} (\fn{lean/CWFlow/HairclipMain.lean}) stitches together the following parts under the standard kernel axioms \fn{[propext, Classical.choice, Quot.sound]} alone:
\begin{itemize}[leftmargin=1.5em,itemsep=1pt]
\item the Curve PDE library;
\item the Lean parts of C-1;
\item the Step-3 bootstrap, with \fn{Flux3}/\fn{FluxM}, \fn{SA}/\fn{SAD1}, \fn{ModM}, \fn{Cells}, \fn{LemmaU} (\fn{PropU}), \fn{Zone3V2} and \fn{Z3D};
\item the endgame (\fn{Glue.endgame_handOff_8}).
\end{itemize}
There is no \fn{sorry}, no custom \fn{axiom}, no \fn{native_decide} and no \fn{maxHeartbeats} override. There are two pre-existing \fn{set_option maxRecDepth 100000} options, in \fn{LemmaU/ConvSweepData.lean} and \fn{LemmaU/ConvSweepLink.lean}; they do not affect soundness. The conclusion is exactly Theorem~\ref{thm:main}. Everything else claimed in this paper about the flow is outside the Lean theorem (Proposition~\ref{prop:outside}).
\item \emph{Explicit external trust boundary (\fn{Cert1}--\fn{Cert4}).} The hypotheses of \fn{hairclip_blowup} are exactly four records (\fn{Main/Statement.lean}, \fn{HairclipMain.lean}). No field of \fn{Cert1}--\fn{Cert3} mentions the flow. Fields are labelled [N] for fixed-number or table claims about fixed functions, and [A] for analytic or structural statements. The [A] fields are \textbf{hypotheses not yet proved in Lean}.
\begin{itemize}[leftmargin=1.5em,itemsep=1pt]
\item \fn{Cert1_ShrinkerS1 S D Bf}, 11 fields:
  \begin{itemize}[leftmargin=1.2em,itemsep=0pt]
  \item [N] \fn{TipEncl}, \fn{Num.TipS}, \fn{ArmEndS}, \fn{ArmRampS}, \fn{ArmCoreS}, \fn{GS2Cells}, \fn{GS2Sups}, \fn{ChartNum}, \fn{DProfFacts}, \fn{DProfFactsC};
  \item [A] \fn{F3Reg}: piecewise-$C^4$ regularity of $D.f_3$ off a finite set, true by construction of $D$, justified by hand.
  \end{itemize}
\item \fn{Cert2_LinearCoercivity S D}, 5 fields:
  \begin{itemize}[leftmargin=1.2em,itemsep=0pt]
  \item [N] \fn{E02S.NumSpectral}, \fn{ModM.NumMod}, \fn{ModM.NumModE0}, \fn{ModM.NumNl0};
  \item [N+A] \fn{HJW.HJWCert}: besides fixed numbers, it carries a statement quantified over an unbounded state set, the below-shell scaling, a radial change-of-variables lemma and a Sturm comparison (punchlist P6.1).
  \end{itemize}
\item \fn{Cert3_PointwiseTables S D}, 10 fields:
  \begin{itemize}[leftmargin=1.2em,itemsep=0pt]
  \item [N] \fn{EIS.NumEIW}, \fn{EIS.NumEIT}, \fn{E02S.E02Num}, \fn{ModM.NumModFF}, \fn{FluxM.ShellProfNum}, \fn{SA.D1.NumD1.NumD1}, \fn{SA.D1.NumD1L2.NumD1L2}, \fn{Cells.CellsCert Cells.totS Cells.A15.table};
  \item [N+A] \fn{Flux3.FluxShellNumW}: its field \fn{W57}, $W(x) \le W(57)$ on $[57,60]$, is elementary monotonicity, not a table (punchlist P2.2);
  \item [N+A] \fn{LemmaU.PU.NumUCanonOC}: its $74$ B\&B fields are [N], and its $24$ closed-form route-[L] scalar fields (\fn{exp}/\fn{log}/\fn{rpow} inequalities, punchlist P2.1) are Lean-provable but still assumed.
  \end{itemize}
\item \fn{Cert4_Step4Handoff S D}:
  \begin{itemize}[leftmargin=1.2em,itemsep=0pt]
  \item [N] \fn{signs}, i.e.\ \fn{Main.ClosureSigns}, the non-strict sign disjunction of $C$ at $b_{2,\mathrm{lo}}, b_{2,\mathrm{hi}}$;
  \item [N+H] \fn{handoff}: for every root $b_2$ in the interval and every maximal flow $\Phi$ from $\Gamma_0$, \fn{Main.Step4HandOff}. That is: a frame point $P_1$ with $0 < P_1.t < T_*$ and $P_1.\lambda \le 6.75\times 10^{-5}$, \fn{HandOffFar}, and \fn{(H6)} $\Rightarrow$ \fn{HandOffWith}, where \fn{(H6)} is discharged in Lean. This field is a statement about the Lean flow. It combines the Step-4 validated enclosures with the \textbf{hand-proved identification C-1} (Section~\ref{ss:c1}).
  \end{itemize}
\end{itemize}
The existence of a shrinker $S_1$ satisfying \fn{Cert1} is itself a hypothesis, through \fn{hairclip_blowup_exists}. Joint satisfiability of the four records is not machine-checked; it rests on the certificate stages for the actual $S_1$ and $D$.
\item \emph{Reproducible verification and polarity audit.} Every \fn{@cert}-tagged Lean constant is verified in exact rational arithmetic against SHA-256-pinned JSON/text outputs by \fn{numerics_table.py --strict --require-pin}, and backed by \fn{certificates/verify_all.py}. That script re-evaluates symbolic formulas through \fn{ArbPrinter} at 256-bit \fn{arb} precision and checks \fn{MANIFEST_addendum.json} and \fn{s1spec/step4/p2/out_v40/FINAL_manifest_v40.json}, which re-pins the v38 and v39 stages. The Lean \fn{Expr} AST polarity audit is in progress (punchlist P1.4).

Trusting Theorem~\ref{thm:main} therefore reduces to trusting four things:
  \begin{itemize}[leftmargin=1.2em,itemsep=0pt]
  \item the Lean~4 kernel;
  \item \fn{python-flint}/\fn{arb} and CAPD, for the [N] fields;
  \item the hand-justified [A] fields above;
  \item the hand-proved identification C-1 inside \fn{Cert4}.
  \end{itemize}
Some [N] fields still lack an independent verifier: \fn{ArmEndS}/\fn{ArmRampS}/\fn{ArmCoreS}, the \fn{GS2Sups} $k$ rows, and an evaluator for \fn{CellsCert} independent of the legacy B\&B code (punchlist P3.2--P3.4).

```

### paper/hairclip.tex :: P6-intro
F-4: 'cleanly separates' overstated.

OLD:
```
The proof cleanly separates logical/analytic deduction from finite interval-arithmetic enclosures:
```
NEW:
```
The proof separates logical and analytic deduction, which is done in Lean, from finite interval-arithmetic enclosures. A few analytic facts and the identification C-1 are still on the certificate side:
```

### paper/hairclip.tex :: P6-tab-EI
Stale citation: Flux2/Flux2.lean (flux2_I3p_holds) -> Flux3/FluxM.

OLD:
```
\fn{EIS/{EIStatement,KUDerive,NumW,NumT}.lean}; \fn{Flux2/{U1cKGuarded,Flux2}.lean} (\fn{flux2_I3p_holds}) & \fn{fix13_v37chain/flux/out/{flux2_cert.json,flux2_data.json}}, \fn{constants_v4.json} \\
```
NEW:
```
\fn{EIS/{EIStatement,KUDerive,NumW,NumT}.lean}; \fn{Flux2/{U1cKGuarded,ConstsR}.lean}; \fn{Flux3/*} (\fn{flux2_I3p_traj}); \fn{FluxM/*} (\fn{fluxObligation_bsCanon}) & \fn{s1spec/writeup/lean_wp/TAKEOVER/GATES/} (flux gate PF), \fn{fix13_v37chain/flux/out/{flux2_cert.json,flux2_data.json}}, \fn{constants_v4.json} \\
```

### paper/hairclip.tex :: P6-tab-EI-name
Stale citation.

OLD:
```
Intermediate $E_I$ \& \fn{Flux2} &
```
NEW:
```
Intermediate $E_I$ \& flux lemma &
```

### paper/hairclip.tex :: P6-tab-far
Stale citation: LemmaU/Closure, Zone3/Assemble, H6/EndFace -> actual chain modules; cite their pinned records.

OLD:
```
Far field, Zone III, \& H6 & \fn{LemmaU/Closure.lean}; \fn{Zone3/Assemble.lean}; \fn{H6/EndFace.lean} (\fn{endFaces_disjoint_of_common_pt}, \fn{h6Closure_B4_drift}); \fn{LemmaO/*} & \fn{U_cert_v36_pass2.json}, \fn{zone3_interface.json},
```
NEW:
```
Far field, Zone III, \& H6 & \fn{LemmaU/PropU.lean} (\fn{uCrude_holds}, \fn{uFine_holds}), \fn{LemmaU/PUQLinkC.lean}, \fn{Glue/PropUCanon.lean}; \fn{Z3D/*} (\fn{zoneIIICore_bsCanon}, \fn{lemmaR_h4_cone}); \fn{Glue/LemmaNCanon.lean}; \fn{Zone3V2/*} (\fn{h6GeomCone_v2_holds}, \fn{h6GeomFar_v2_holds}); \fn{LemmaO/*} & \fn{s1spec/step3nl_v4c_uexport/out/u_export.json}, \fn{s1spec/step3nl_v4c_uexport_outer/out/u_outer.json}, \fn{TAKEOVER/GZ_H6/out/gz_h6.json}, \fn{TAKEOVER/LU_PU/out/gpu_gate_run1_cells.json},
```

### paper/hairclip.tex :: P6-tab-boot
Cite the final glue theorem and the conclusion structure.

OLD:
```
\fn{Bootstrap.lean} (\fn{bootstrap_closure}); \fn{M1Assemble.lean} (\fn{endgame_of_BS}); \fn{Curve/Endgame.lean}; \fn{HandOff.lean} &
```
NEW:
```
\fn{Bootstrap.lean} (\fn{bootstrap_closure}); \fn{M1Assemble.lean} (\fn{hairclipConsts}); \fn{Z3D/Core.lean} (\fn{Glue.endgame_handOff_8}); \fn{Curve/Endgame.lean} (\fn{EndgameConclusion}); \fn{HandOff.lean} &
```

### paper/hairclip.tex :: P6-tab-s4
Stale citation: manifests v38/v39 -> v40 (+ closed step-4 manifest); F-3 C-1 hand proof listed.

OLD:
```
\fn{HandOff.lean}; \fn{Numerics.lean} (\fn{HandOffH1}, \fn{HandOffH2}, \fn{HandOffH2f}); \fn{HairclipGlue/{OfFlow,SymInst}.lean} & \fn{cert4_step4/verify_gamma0_and_curvjets.py}, \fn{FINAL_manifest_v38.json}, \fn{FINAL_manifest_v39.json} \\
```
NEW:
```
\fn{Main/Statement.lean} (\fn{Step4HandOff}, \fn{ClosureSigns}); \fn{HairclipMain.lean} (\fn{Cert4_Step4Handoff}); \fn{HandOff.lean}; \fn{Numerics.lean} (\fn{HandOffH1}, \fn{HandOffH2}, \fn{HandOffH2f}); \fn{HairclipGlue/{OfFlow,SymInst}.lean}; identification C-1: hand proof (\fn{C1_identification_v44.tex}) & \fn{cert4_step4/verify_gamma0_and_curvjets.py}, \fn{s1spec/step4/p2/out/FINAL_manifest.json}, \fn{s1spec/step4/p2/out_v40/FINAL_manifest_v40.json} \\
```

### paper/hairclip.tex :: P6-tab-C1
F-3 + manifest version.

OLD:
```
& \fn{s1spec/step4/p2/out_v38/iface/C1_ke.json},
```
NEW:
```
& \fn{s1spec/step4/p2/out_v38/iface/C1_ke.json} (pinned in \fn{FINAL_manifest_v40.json}); hand proof \fn{C1_identification_v44.tex};
```

### paper/hairclip.tex :: P6-tab-top
Point to the conclusion structure.

OLD:
```
\fn{certificates/verify_all.py}, \fn{arb_print.py}, \fn{MANIFEST_addendum.json}, \fn{numerics_table.py} \\
```
NEW:
```
\fn{certificates/verify_all.py}, \fn{arb_print.py}, \fn{MANIFEST_addendum.json}, \fn{numerics_table.py}; conclusion \fn{Curve/Endgame.lean} \fn{EndgameConclusion} \\
```

### paper/hairclip.tex :: P7-name-subscript (replace_all, 3 occurrences)
Lean name is endgame_handOff with subscript 8.

OLD:
```
\fn{Glue.endgame_handOff_8}
```
NEW:
```
\fn{Glue.endgame_handOff}$_8$
```

### paper/hairclip.tex :: P8-sec43-title
Stale citation in section title.

OLD:
```
\subsection{\texorpdfstring{Lemma U, Zone III, and end-face separation (\fn{LemmaU}, \fn{Zone3}, \fn{H6/EndFace})}{Lemma U, Zone III, and end-face separation (LemmaU, Zone3, H6/EndFace)}}
```
NEW:
```
\subsection{\texorpdfstring{Lemma U, Zone III, and the cylinder families (\fn{LemmaU}, \fn{Z3D}, \fn{Zone3V2})}{Lemma U, Zone III, and the cylinder families (LemmaU, Z3D, Zone3V2)}}
```

### paper/hairclip.tex :: P8-ufine
Stale citation: Lean route.

OLD:
```
converted to cylinder derivatives in \fn{H6.UFineStrip}.
```
NEW:
```
converted to cylinder derivatives (Lean: \fn{Zone3V2} \fn{ufineStrip2c_holds}; earlier route \fn{H6.UFineStrip}).
```

### STATUS_TAKEOVER.md :: S1-header
F-2: stale header ('No HairclipMain', 'No Lemma U theorem'); added current status and dated R_MAIN note.

OLD:
```
# Status for an outside reviewer: takeover work of Dec 8–9, 2026

Repo `main` at `2e66bc2`, plus about 36 untracked Lean files and directories (listed by `git status`) that are due to be
committed next. This file covers only the Dec 8–9 work.
```
NEW:
```
# Status for an outside reviewer (header refreshed Dec 17, 2026; §1–§7 are the Dec 8–9 snapshot)

## Current status (Dec 17, 2026, HEAD `1089a00`)

**Note, Dec 17, 2026:** the adversarial review `s1spec/writeup/lean_wp/TAKEOVER/R_MAIN/REVIEW_MAIN.md` (verdict SOUND WITH
FIXES, no blocking Lean finding) found that the paper and this file claimed more than the Lean theorem states. Text fix
round 1 is recorded in `s1spec/writeup/lean_wp/TAKEOVER/FIX_MAIN1/`.

What `CWFlow.Hairclip.hairclip_blowup` (`lean/CWFlow/HairclipMain.lean`) proves:
- **Statement.** Given the four hypothesis records `Cert1_ShrinkerS1`–`Cert4_Step4Handoff`
  (`lean/CWFlow/Hairclip/Main/Statement.lean`):
  - there is a closure root `b2` in the rational interval;
  - the maximal symmetric curve diffusion flow `Φ` from `Γ0 = F0 b2` has finite maximal time `T`;
  - there are `t₁ > 0`, `0 < λ₁ ≤ 6.75e-5` and `T − t₁ ≤ 2.1e-17`;
  - the full `EndgameConclusion` holds (`Curve/Endgame.lean`:112). Its rate, tip-energy and single-point clauses hold on
    `[t₁, T)` only.
- **Constants.** `M1.hairclipConsts`: `ā = 1e-6`, `Θ = 6.782`, `ℓ = 20.53`, `ρtip = 13.2`.
- **Axioms.** Only `[propext, Classical.choice, Quot.sound]`.
- **Not in the Lean theorem** (certified computation or hand proof, listed in `paper/hairclip.tex`, Proposition
  "Established outside the Lean theorem"):
  - embeddedness of `Γ0`;
  - uniqueness of `b2`;
  - `t₁ ∈ [4.5978574775, 4.5978586144]`;
  - `λ₁ ≥ 6.49e-5`;
  - `ā ≤ 2.14039e-7`;
  - the trapping numbers;
  - smooth convergence away from `p⋆`;
  - the self-intersection of `γ(t₁)`.
- **Trust boundary.**
  - `Cert4.handoff` is stated about the Lean flow. It therefore contains the hand-proved identification C-1 of the
    step-4 validated solution with `Φ`, so it is not pure numerics.
  - Some certificate fields are analysis, not numbers: `HJWCert` (radial/scaling/Sturm content),
    `FluxShellNumW.W57`, `F3Reg`, and the 24 closed-form `[L]` fields of `NumUCanonOC`. They are hypotheses not yet
    proved in Lean (punchlist P2.1, P2.2, P6.1).
  - The existence of S1 satisfying `Cert1` is a hypothesis (`hairclip_blowup_exists`).
- **Hygiene.** There is no `sorry`, `axiom`, `native_decide` or `maxHeartbeats`. There are two pre-existing
  `set_option maxRecDepth 100000` options, in `LemmaU/ConvSweepData.lean` and `LemmaU/ConvSweepLink.lean`.
- **Compile status.** The paper text was synced in FIX_MAIN1. Its LaTeX compile is pending: there is no LaTeX in WSL.

The sections below (§1–§7) describe the Dec 8–9 state. Their "not proved" list is superseded by §8 and by the block above.
For example, `HairclipMain` and Prop. U now exist.

## Dec 8–9 snapshot (historical)

Repo `main` at `2e66bc2`, plus about 36 untracked Lean files and directories (listed by `git status`) that are due to be
committed next. This section covers only the Dec 8–9 work.
```

### STATUS_TAKEOVER.md :: S2-1to1
F-2: '1-to-1 with paper' overclaim.

OLD:
```
  - Deduplicated external trust boundary matching Theorem 1.1 (`paper/hairclip.tex`) 1-to-1:
```
NEW:
```
  - Deduplicated external trust boundary, four records. Correction (Dec 17, R_MAIN F-1/F-2): this was claimed to match
    Theorem 1.1 of `paper/hairclip.tex` "1-to-1". It did not, because the paper's theorem stated more than Lean concludes.
    The paper was restated in FIX_MAIN1 (LaTeX compile pending). The records are:
```

### STATUS_TAKEOVER.md :: S3-forbidden
F-2: overrides list omitted maxRecDepth.

OLD:
```
standard `[propext, Classical.choice, Quot.sound]` axioms, `0` forbidden tokens, `0` stale `.olean`s).
```
NEW:
```
standard `[propext, Classical.choice, Quot.sound]` axioms, `0` forbidden tokens, `0` stale `.olean`s; note: the pre-existing `set_option maxRecDepth 100000` options in `LemmaU/ConvSweepData.lean` and `ConvSweepLink.lean` are not counted as forbidden, R_MAIN §4).
```

### STATUS_TAKEOVER.md :: S4-cert4
F-3.

OLD:
```
    - `Cert4_Step4Handoff S D` (`ClosureSigns` + `Step4HandOff` on maximal CDF flows from `F0 b2 hcl`; `(H6)` discharged automatically by `HairclipGlue.H6_at_time_of_maximal`).
```
NEW:
```
    - `Cert4_Step4Handoff S D` (`ClosureSigns` + `Step4HandOff` on maximal CDF flows from `F0 b2 hcl`; `(H6)` discharged automatically by `HairclipGlue.H6_at_time_of_maximal`). `Step4HandOff` is stated about the Lean flow. It thus also carries the hand-proved C-1 identification of the step-4 Galerkin/P2 solution with `Φ` (R_MAIN F-3).
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L1-header
F-2: dated note pointing to R_MAIN.

OLD:
```
Pinned: 2026-12-17 after ground-truth audit
```
NEW:
```
> **Note, 2026-12-17 (after R_MAIN):**
> - The review `TAKEOVER/R_MAIN/REVIEW_MAIN.md` (HEAD `1089a00`; verdict SOUND WITH FIXES, no blocking Lean finding)
>   found overclaims in this file and in the paper:
>   - F-1: the paper's Theorem 1.1 stated more than the Lean conclusion;
>   - F-2: the "1-to-1" claim, the "0 overrides" claim and the strict ClosureSigns wording;
>   - F-3: C-1 lives inside `Cert4`;
>   - F-4: some certificate fields are analysis.
> - Text fix round 1 is in `TAKEOVER/FIX_MAIN1/`. The corrections are marked inline below. The paper's LaTeX compile is
>   still pending.

Pinned: 2026-12-17 after ground-truth audit
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L2-overrides
F-2: '0 overrides' omitted maxRecDepth.

OLD:
```
`0` `native_decide`, and `0` `maxHeartbeats` overrides.
```
NEW:
```
`0` `native_decide`, and `0` `maxHeartbeats` overrides. **Correction (R_MAIN §4):** there are two pre-existing `set_option maxRecDepth 100000` options, in `LemmaU/ConvSweepData.lean` (15 occurrences) and `LemmaU/ConvSweepLink.lean` (5 occurrences). They are harmless for soundness, but this list omitted them.
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L3-item4
Status of §0 item 4.

OLD:
```
  4. **`paper/hairclip.tex` has 7 stale pre-takeover citations:**
```
NEW:
```
  4. **[Addressed in the paper text, FIX_MAIN1, 2026-12-17; compile pending]** **`paper/hairclip.tex` has 7 stale pre-takeover citations:**
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L4-P12
F-2: '1-to-1' overclaim.

OLD:
```
### `P1.2` — [DONE] Align top-level theorem signature 1-to-1 with `paper/hairclip.tex` (`Cert1`–`Cert4`)
```
NEW:
```
### `P1.2` — [DONE for the Lean side; paper side corrected in FIX_MAIN1] Align top-level theorem signature with `paper/hairclip.tex` (`Cert1`–`Cert4`)
- **Correction (R_MAIN F-1/F-2):** the original claim of a "1-to-1" match with Theorem 1.1 was wrong. The paper's
  theorem stated clauses that are not in the Lean conclusion:
  - embeddedness of `Γ0`;
  - `t₁ ∈ [4.5978574775, 4.5978586144]`;
  - `λ₁ ≥ 6.49e-5`;
  - `ā ≤ 2.14039e-7`, where Lean uses `ā = 1e-6`;
  - the rate on `[0, T)`, where Lean has it on `[t₁, T)` only;
  - the trapping numbers, smooth far convergence and the self-intersection.

  FIX_MAIN1 restates Theorem 1.1 as exactly the Lean conclusion and moves the rest to a labelled proposition. The Lean
  docstring of `HairclipMain.lean` still says "1-to-1". That is a Lean file and was not edited in this text round.
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L5-P35
F-2: ClosureSigns wording.

OLD:
```
  - *(Bonus)* Notice `ClosureSigns` (`0 < closureC b2_lo_q ∧ closureC b2_hi_q < 0`) is a statement
```
NEW:
```
  - *(Bonus)* Notice `ClosureSigns` is a statement. Correction (R_MAIN F-2): Lean's `Main.ClosureSigns` (`Main/Statement.lean`:168) is the weaker non-strict disjunction `(C(lo) ≤ 0 ∧ 0 ≤ C(hi)) ∨ (C(hi) ≤ 0 ∧ 0 ≤ C(lo))`; the arb check proves the strict form `C(lo) > 0 > C(hi)`, which implies it. The statement
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L6-P41
Status.

OLD:
```
### `P4.1` — Claude Code adversarial review of `Z3D/*`, `Main/Statement.lean`, and `CWFlow/HairclipMain.lean`
```
NEW:
```
### `P4.1` — [DONE 2026-12-17: `TAKEOVER/R_MAIN/REVIEW_MAIN.md`, SOUND WITH FIXES, 0 blocking Lean findings; text fixes F-1..F-4 in `TAKEOVER/FIX_MAIN1/`] Claude Code adversarial review of `Z3D/*`, `Main/Statement.lean`, and `CWFlow/HairclipMain.lean`
```

### s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md :: L7-P51
F-1 added to P5.1; status.

OLD:
```
- **Acceptance Gate:** `check_paper_refs.py` exits `0` with `0` missing/pending paths; `paper/hairclip.pdf` builds cleanly and matches `Main/Statement.lean` declaration-for-declaration.
```
NEW:
```
  7. **(R_MAIN F-1, added 2026-12-17)** Theorem 1.1 must state exactly the Lean conclusion of `hairclip_blowup`. Clauses outside Lean go in a separately labelled part. **Text done in FIX_MAIN1; compile pending.**
- **Acceptance Gate:** `check_paper_refs.py` exits `0` with `0` missing/pending paths; `paper/hairclip.pdf` builds cleanly and matches `Main/Statement.lean` declaration-for-declaration.
- **Status 2026-12-17 (FIX_MAIN1):** items 1–5 and 7 are edited in the text. Item 6 (checker run and LaTeX build) is still open, because there is no LaTeX in WSL. Only a brace/environment/ref balance check was run.
```

### STATUS_TAKEOVER.md :: S5-P41
Status of P4.1.

OLD:
```
- **`P4.1`:** Independent second-model (Claude Code Opus) adversarial review of the final 13 Lean files (`Z3D/{Box..Core}.lean`, `Main/Statement.lean`, `CWFlow/HairclipMain.lean`).
```
NEW:
```
- **`P4.1`:** Independent second-model (Claude Code Opus) adversarial review of the final 13 Lean files (`Z3D/{Box..Core}.lean`, `Main/Statement.lean`, `CWFlow/HairclipMain.lean`). **Done Dec 17: `TAKEOVER/R_MAIN/REVIEW_MAIN.md` (SOUND WITH FIXES); text fixes in `TAKEOVER/FIX_MAIN1/`.**
```
