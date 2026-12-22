"""Build C1_identification_v45.tex from C1_identification_v44.tex (unchanged): kept blocks by line range with once-only edits, new text in tools/new_*.tex."""
import hashlib, os
T=os.path.dirname(os.path.abspath(__file__)); SRC='/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/C1_identification_v44.tex'
raw=open(SRC,encoding='utf-8').read(); SHA=hashlib.sha256(raw.encode()).hexdigest(); print('source',SHA)
L=[None]+raw.split('\n')
def ed(l,o,n):
    assert L[l].count(o)==1,(l,L[l].count(o),o); L[l]=L[l].replace(o,n)
for i in range(1,len(L)):
    L[i]=L[i].replace(r'\fn{step4_proof.tex}',r'\fn{step4_proof_v4.tex}')
    for a in (' (text v42)',' (text v42; review W7 S3a)'): pass
def K(a,b): return '\n'.join(L[a:b+1])
def F(n): return open(f'{T}/{n}',encoding='utf-8').read().rstrip('\n')
# --- edits
ed(63,r'\begin{proof}\tL\ (text v42). \emph{The data on \fn{Circle}} \LeanSthree\ (review W7 S3a):',r'\begin{proof}\tL. \emph{The data on \fn{Circle}}:')
ed(63,r" (Text v41: the U-1 lemmas assembled by hand from (L1), (L2), gluing, and DKS (D1) with the C-4 completion.)",'')
ed(66,r"let $p_0=1\in\mathbb S^1$ (a fixed point of $\iota$; $\alpha=0$ of $\Gamma_0$)",r"let $p_0=1\in\mathbb S^1$ (a fixed point of $\iota$; $\alpha=0$ of $\Gamma_0$; it is only the base point of the gauge, the \emph{far} axis point of the clip)")
L[66]+=r" The other fixed point of $\iota$ is $p=-1$. By (b) below, $\alpha(t,-1)=\pi$ for all $t$. \emph{The tip, where the singularity forms, is $p=-1$, i.e.\ $\alpha=\pi$}; P2 measures arclength from it (\fn{switch.py}: $\alpha=\pi-sx$)."
ed(74,r"and $\alpha\circ\iota=-\alpha$;",r"and $\alpha\circ\iota=-\alpha$ (mod $2\pi$), in particular $\alpha(t,-1)=\pi$;")
ed(76,r" plus \tS\ (the algebra); review fix15 C1-2.",r" plus \tS\ (the algebra).")
ed(87,r"(the argument of step~6 of the Galerkin-limit proof, \fn{step4_proof_v4.tex} l.829, written for the whole class: the lemma's statement claims uniqueness only among solutions staying in its isolating set $W$, while its proof does not use $W$.)",r"(the argument of step~6 of the Galerkin-limit proof in \fn{step4_proof_v4.tex}, written for the whole class; the isolating set $W$ is not used.)")
ed(106,r"Its initial datum is the P1 state at $t_{96}$ (switch lemma), which is $\gamma(t_{96})$ by Proposition~\ref{C1:prop:P1}.",r"Its initial datum is a curve in the P1 enclosure at $\sigma_{96}$ (switch lemma), and $\gamma(t_{96})$ lies in it by Proposition~\ref{C1:prop:P1}.")
ed(111,r"(\fn{sup_ke} $\le1.7429\cdot10^{-3}$ at slab 180 (text v38 printed $=1.7428\cdot10^{-3}$, the 5-digit truncation; pinned as stage 22 of \fn{FINAL_manifest_v38.json} (29 stages, \fn{be909bbf...}), \fn{out_v38/iface/C1_ke.json}, equal to this file apart from args), $x\approx3.6\cdot10^5$; box $|e|\le32.3$ there)",r"(\fn{sup_ke} $\le1.7429\cdot10^{-3}$ at slab 180, $x\approx3.6\cdot10^5$, where the box is $|e|\le32.3$; pinned as stage 22 of \fn{FINAL_manifest_v38.json}. The bound uses only the level-0 amplitudes $a_F,b_F$; with those of stage v43 it is the same to the printed digits)")
ed(118,r"with $\gamma(t_{96})$ the P1 curve at $\sigma_{96}$.",r"with $\gamma(t_{96})$ in the P1 enclosure at $\sigma_{96}$.")
ed(125,r"Steps 2--6 of the proof of Theorem~P2 and the pointwise bounds of its \S``boxes'' are used as stated in step~4 (constants \textup{[C]}, analytic steps \textup{[D]}, written out in \fn{LEMMA_F.md}, \fn{T7_REPORT.md}) \tI; the switch lemma (\fn{step4_proof_v4.tex} \S``Switch'') gives the decomposition at $\tau_a$ \tI;",r"Steps 1--6 of the proof of Theorem~P2, Proposition ``far field without a ramp box for $e'''$'' and the pointwise bounds of the \S``boxes'' are used as stated in \fn{step4_proof_v4.tex} (constants certified, analytic steps hand proofs) \tI; the switch lemma and the lemma ``change of base'' there give the decomposition at $\tau_a$ over the corrected base \tI;")
ed(129,r"Such a $p$ is unique:",r"The boxes are those of \fn{step4_proof_v4.tex}: there is no condition on $e'''$ for $y<22$. Such a $p$ is unique:")
ed(131,r"Steps 2--6 give on",r"Steps 1--6 give on")
ed(131,r"$|x|\le C_xA+x_r+x_{\rm NL}$ (Step 2)",r"$|x|\le C_xA+x_{\rm st}+x_r+x_{\rm NL}\le C_xA+0.0177\,\bar Y$ (Step 2)")
ed(69,r"$\mathrm{th}^\gamma\in\mathcal C([0,\sigma^\gamma(T)])$",r"$\mathrm{th}^\gamma$ is jointly $C^\infty$ in $(\sigma,\alpha)$ on $[0,\sigma^\gamma(T)]\times\mathbb S^1$")
ed(80,L[80],r"(d) \tH\ $L$ is smooth and positive, so $\sigma^\gamma$ is a $C^\infty$ diffeomorphism of $[0,T]$ onto $[0,\sigma^\gamma(T)]$; compose (a) with its inverse.")
RM=r'''\begin{remark}[regularity in $\tau$]\label{C1:rem:C1}
$\lambda,c,t$ are $C^1$ on each base slab and continuous across slab ends, where the base is only continuous in $\tau$. This is enough. Every use of $\tau$-derivatives is of one of two kinds: $\ln\lambda$, $c$, $t$ are Lipschitz and $t$ is strictly increasing (parts (d)--(f), Lemma~\ref{C1:lem:kP2}, the clock); or a differential inequality for an energy holds a.e.\ and is integrated, the energy being continuous across slab ends (Steps 4--6 of P2). The point left open in text v44 is thereby settled \tH.
\end{remark}'''
for o,n in ((r"$x\le31.25$, i.e.\ $y\le29$, where $\chi=1$",r"$x\le31.249$, where $\chi=1$ (the cut-off starts to decrease at $x=31.24907\ldots$)"),(r"\int_0^{31.25}e''^2",r"\int_0^{31.249}e''^2"),(r"(In $x$, with $y=x-X_0$, $X_0=2.2490776515$.) ",r"(Here $x$ is base arclength and $y=x-X_0$, $X_0=2.2490776515$.) "),(r" (review fix15 C1-3: the v14 text mixed $x$ and $y$; the conclusion is unchanged)",""),(r"(Step~2: $|x|\le C_xA+x_r+x_{\rm NL}$)",r"(Step~2)")): ed(148,o,n)
ed(146,r'In the situation of Lemma~\ref{C1:lem:P2a}, $\sup',r'In the situation of Lemma~\ref{C1:lem:P2a} we have \[\sup')
ed(146,r'ds<\infty$.',r'ds<\infty.\]')
L[148]=L[148].replace(r"\rho(31.25)^{-1}",r"\rho(31.249)^{-1}")
ed(148,r"On $x\ge30.25$, i.e.\ $y\ge28$, the box",r"On $x\ge30.25$, where $y\ge28$, the box")
ed(154,r"$\gamma(t_{96})$ is the P1 curve by",r"$\gamma(t_{96})$ is in the P1 enclosure by")
ed(154,r"on $[0,t_{96}]$ (Lemma~\ref{C1:lem:kP1} and Proposition~\ref{C1:prop:P1})",r"on $[0,t_{96}]$ (there $\gamma$ is smooth on a compact set)")
ed(163,L[163],r"\item on $[0,t_{96}]$, the tangent angle of $\gamma$ in normalised-arclength gauge, $L$, $X_0$ and the clock lie in step~4's P1 enclosures (Proposition~\ref{C1:prop:P1});")
ed(165,L[165],r"\item hence every hand-off item of Theorem~4(c) of \fn{step4_proof_v4.tex} is a statement about $\gamma(t_1)$, and (H6) holds: $\gamma(t_1)$ is a smooth closed immersed curve, symmetric about the real axis, with the tip at the fixed point $p=-1$. In the notation of \fn{U1_regularity_v44.tex}, (S4.1) and (S4.2) hold, the latter with $\iota(z)=\bar z$;")
ed(169,r"(v) \LeanSthree\ (review W7 S3b; text v42):",r"(v) \tL:")
ed(169,r"(text v43, delta check fix23 W-4)",'') if L[169].count(r"(text v43, delta check fix23 W-4)") else None
ed(169,r" (Text v41 cited (L2) and an endpoint gluing lemma with a hand proof.)",'')
ed(172,L[172],r"No parabolic smoothing is used: smoothness holds on the closed interval from $t=0$, because $\Gamma_0$ is a trigonometric curve. The theorem does not use step~4's (H6), nor anything of step~3, so there is no circularity.")
out='\n'.join([F('new_head.tex').replace('@SHA@',SHA),K(38,45),F('new_inputs.tex'),'',K(58,82),'',F('new_P1.tex'),'',K(104,140),RM,'',K(145,155),'',K(157,173),'',F('new_tail.tex'),r'\end{document}',''])
g={}; exec(compile(open(f'{T}/edits_C.py',encoding='utf-8').read(),'edits_C.py','exec'),g); nb=0
for a,b,c in g['R2']:
    if out.count(a)!=c: print('BAD2',out.count(a),c,a[:110]); nb+=1; continue
    out=out.replace(a,b)
if nb: raise SystemExit(1)
open(f'{T}/../C1_identification_v45.tex','w',encoding='utf-8').write(out); print('ok',len(out))
