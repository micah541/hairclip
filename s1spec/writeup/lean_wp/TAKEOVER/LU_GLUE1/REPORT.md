# LU_GLUE1 report
File: lean/CWFlow/Hairclip/LemmaU/PUGlue1.lean (sha 73eeef56), rc=0 via lq_hc.sh, 0 warnings, guards std. No new literals, no existing file edited.

Theorems (namespace ...LemmaU.PU.OC):
- deriv_Vsl_eq_fD (h1 hl hsm hτ, s in Ioo (ln14)(ln Ymax)): deriv (Vsl B τ) s = B.fD τ (exp s). Proved by chain rule from smooth_input (fexp_contDiffOn), not via B3bcStrict.fD_eq (not needed).
- outerBox_of_inputs (h1 hl hle hα hsm hZ ht): exactly the hbox premise of outerCoefPt_of_box. Uses zoneIIIBox_input, U1s_abs_le, supp_subset.
- innerPtHyp_of_inputs (hBS hIn ht hL): InnerPtHyp B ρ t, from uBox_core, rho_ge56_of_launched (+ lam_antitoneOn), vexp_contDiffOn.
- innerHyps_of_inputs (hBS hIn hτρ hL): InnerHyps B ρ τρ σ.

Remaining premises: for outer: 0<lam1, 0<lam t, lam t<=lam1, |alpha tau1|<=alpha1, smooth_input, zoneIIIBox_input, t in Icc tau1 sigma (all UInputs fields / lam_le_lam1). For inner: BS S Ds γ θ₀ B K σ, UInputs B K σ, tau1<=τρ, and Launched B.lam1 B.lam B.τ₁ t ρ for every t in Ioo τρ σ. Outer lemma is per time t; quantification over t is left to the caller.
