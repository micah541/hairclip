# F3DEF log (route F-a: concrete f3, discharge F3Reg)

- Dec 17: read SCOPE_CERTA §2. Fidelity source: step3nl_v4c/agent_mod/lemma/lyap_copy.py:64-99,201-203 and
  agent_mod/ibp/ibp_boxes.py:1-75 (both: f3 = chi F - a eta1 - b eta3, F = e^phi w*, eta from sympy with LB=4,
  s = X/(c LB), c = (8 - st)/T0, T0 = gen_hs3.T0 = 8.0 - ST_MID as a double = 2884857583980813/2^48).
  X = sigma - st = Lean x; chi = S7((32-sigma)/3) = Lean S.chi.
  a = c ws1, b = c^3 (ws3+ws1) + c ws1 24/LB^2 (lyap_copy:203). sympy (scratch jet.py): at X=0,
  F' = ws1, F''' = ws3 + ws1 exactly (phi even); eta1'(0)=1/c, eta1'''(0)=-3/(2c^3), eta3'(0)=0, eta3'''(0)=1/c^3.
  So a = c F'(0), b = c^3 F'''(0) + (3/2) c F'(0) cancel f3'(0), f3'''(0) exactly.
- Bf: free parameter of hairclip_blowup (only used in F3Reg); choose {0, ±4c, ±xChi0, ±xChi1} (0 already in BU1).
- Compiled (lq_hc.sh, one at a time, rc=0): EvenExt.lean (3 fix rounds), Bump.lean (first try), Def.lean
  (2 fix rounds: chi=1 rewrite; omit/linter), Plug.lean (namespace fix). Guards in Plug.lean: 6, all std axioms.
- F-b assessed, not done (see REPORT §4). SlowData psi3/h2 fields not attempted (SCOPE: float Chebyshev pieces).
- jet_check.py (copy of scratch sympy check; python3 -I, seconds, tiny RSS).
