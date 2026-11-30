# WP-14 log (rescaled frame), resumable

Repo: /mnt/c/Users/micahw/agents/lean/CWFlow, files CWFlow/Hairclip/RescaledFrameStatement.lean, RescaledFrame.lean (new, mine only).

## 2026-11-24
- Read PLAN §1, K5 table; sources U1_regularity_v44.tex:122-140, step3_proof_v32.tex:39-44.
- Sign check by hand: Γ_τ = λ³γ_t + b e₁ + (¼−a)Γ (from t'=λ⁴, ξ'=−λb, λ'=−(¼−a)λ); κ_ss[Γ] = λ³κ_ss[γ], ν[Γ]=N[γ]; matches text formula.
- RescaledFrameStatement.lean: lint heavy=[] (4132 modules, 2874 MB); lq.sh rc=0, 20 s; sha256 0fef5e4e73c9a5ebcb10e62a6cde15b4487c6eb7ee92bb73b3035c1c69e7769c.
- RescaledFrame.lean (proof): 4 compile iterations (Pi.sub_apply in simp; kss_rescale rewrite order). Final: lint heavy=[] (2874 MB), lq.sh rc=0, 20 s, #guard_msgs axioms [propext, Classical.choice, Quot.sound]; sha256 a1ae642c4c5643665403a36ba9179b79c083759401decbff2aee77a1add69338. Grep: no sorry/axiom/native_decide/maxHeartbeats/implemented_by.
- Final raw logs logs/raw_{RescaledFrameStatement,RescaledFrame}.log; snapshot snap/ + SHA256SUMS. DONE.
