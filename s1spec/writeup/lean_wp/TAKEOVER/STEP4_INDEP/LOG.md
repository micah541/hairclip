# STEP4_INDEP log (independent non-validated float check of step 4). Everything [float].
Scratch: /home/claude/s1spec/step4_indep_scratch/ . Step-4 solver code NOT read. Only read before the run: INDEP_SOLVER.md, Lean definitions
(Gamma0, HandOff, Shrinker, Defs*), first lines of STEP4_RESULT.md (summary table: t96, k96, k range).
Formulation: k(sigma,t) on half curve, s = sigma*l(t)/l0; Galerkin B-splines (deg p), nested dyadic knot refinement; Radau IIA(5) quasi-Newton; tip/far-end x by own ODE.
- Clock: first runs used the label t=0.001 for Gamma_0; stored t96 then differs by exactly 0.001. Now t=0 at Gamma_0 (as Lean F0).
- Main run M2 (p7 c.12 h0.04 tol1e-9) done, k_tip 2.4e4 in 92 s. Own S1 (Taylor, 60 digits) D=2.5008062766198515, k0=1.5398206378719681, sigma_tip=-2.24907765112106.
- Fixed: duplicate-dof assembly bug in frame.py linop (did not touch cdf.py). Replay changed to rescaled steps h*k_tip^4 (physical-step replay overshoots the blow-up time).
- LADDER: ./ladder.sh in background, one process, .ok files in scratch; restart = run it again.
- OWN RESULTS LOGGED BEFORE OPENING STORED STEP-4 OUTPUTS: out/conv_partial.txt (t,l,x_tip,x_far,k_far at fixed k_tip), out/frame_M2.json (lambda, xi, alpha, sqrt Lambda, shells,
  windows, slopes, Lemma O). Loss of embeddedness t=0.00191558 (label 0.0029156). |t96-like: t(k=29.3528745453)=4.5978505396.
  (Seen earlier in STEP4_RESULT.md header: t96, k96, k-range of slab 180, |alpha| and sqrt Lambda margins.)
- DONE: ladder2 (T5 time ladder added), conv, frame_res, handx, embed on 4 runs (post.sh); comparison with stored outputs (cmp_alpha.py); REPORT.md written.
  Open: 1.9e-7 relative alpha offset of M2x2/M3x2 entering between k=1000 and 1e4 (alph2.py, alph3.py); cause not found.
