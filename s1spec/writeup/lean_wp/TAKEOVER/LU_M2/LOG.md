# LU_M2 log (units M2 v-equation, M3 forcing, M10 box)

- Dec 10 17:45: read LU_PLAN.md, Spec.lean, Profile, SAD1/UEq, EnergyId, Jets, B3bcStrict, WindowSob, QHDefs/QHLink, g_ghat.py/u_export.py.
- 17:57: LemmaU/VEqJets.lean rc=0 (generic: d_tau d_s^j = d_s^j d_tau on open sets; mixed partials). First run rc=1 only for guard line wrap -> whitespace := lax.
- 17:57: LemmaU/VEq.lean rc=0 (U1s, U1s_eq, iteratedDeriv_U1s, slopeG_U1s, Rhat, vRHS, v_equation).
- (usage limit interruption; resumed, both oleans present and rc=0.)
- VEqZ.lean rc=0 after fixes (dq composition kept abstract: comp2U, else whnf timeout unfolding U1s rpow; ContinuousAt.comp form).
- Forcing.lean rc=0 (section name `calc` is a keyword -> dcalc).
- ForcingNorm.lean rc=0 (integral_sub_right_eq_self not in import closure -> intervalIntegral.integral_comp_sub_right + setIntegral_le_integral).
- UBox.lean rc=0 (imports QOuterConsumer for pU1_3795_le).
- M2Print.lean rc=0: statements.txt. Forbidden-token scan: 0 hits. 19 axiom guards, all [propext, Classical.choice, Quot.sound].
- tools/gk_coeff_list.py: C1-C6 PASS, peak RSS 85 MB (logs_gk.txt, out/gk_coeff_list.json). Tables (i,r) used at levels 0-2: r <= 3.
- No commit; nothing outside LemmaU/{VEqJets,VEq,VEqZ,Forcing,ForcingNorm,UBox,M2Print}.lean written in the repo.
