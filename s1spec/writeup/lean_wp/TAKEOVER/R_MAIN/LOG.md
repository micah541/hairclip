# R_MAIN running log (Opus adversarial review, 2026-12-17, HEAD 1089a00)

- Read HairclipMain.lean, Main/Statement.lean, C1/Gamma0.lean, HairclipGlue/C1Main.lean, Shrinker.lean, HandOff.lean
  (HandOffWith, H6), Curve/Endgame.lean (IsMaximalCDF, EndgameConclusion), M1Assemble.hairclipConsts.
- Gamma0: concrete term (sinSum over gamma0Modes, 3761 dyadic modes + b2 sin 2a), closure root b2 by IVT from
  ClosureSigns. F0 = circleOfPeriodic(X0Curve b2). Not a structure field.
- Shrinker: real ODE structure (smooth, unit speed, sym, tip tangent, k'' = <G,nu>/4, q-asymptote, ray limit).
- Z3D/Reduce.lean and Box.lean: git diff 2f38cbf..1089a00 empty. ZoneIIICore defined only in Reduce.lean.
- endgame_handOff₈ (Core.lean:105) = endgame_handOff₇ (Reduce.lean:84) minus hZc; other binders identical (read both).
- Edits to previously committed Lean files 2f38cbf..1089a00: LemmaU/Spec.lean, TipRay/ChartNum.lean,
  TipRay/RampBoxDefs.lean -- docstring/@cert tag lines only (diff read). No statement change.
- Forbidden-token grep over all lean/CWFlow: only maxRecDepth in LemmaU/ConvSweepData, ConvSweepLink (pre-existing);
  none in Z3D, Main, HairclipMain. No @cert in Z3D/Main (all Z3D numbers kernel-checked by norm_num).
- olean timestamps (Dec 17 12:58/13:09) newer than sources (11:24) for Statement, HairclipMain, Z3D/Core.
- r4_check.py: Lemma R cone instance R4(1.6001e-7) = 0.366034354..., literal 0.366035, rel room 1.76e-6 (Lean proves it).
  Horizon: (T-t1)/L^4 <= 1/(50^4 (1-4e-6)) = 1.6000064e-7 < 1.6001e-7.
- Started one compile: lean/CWFlow/Hairclip/Main/RMainPrint.lean (untracked, prints only) -> rmainprint.log.
- Compile rc=0 465 s; outputs in rmainprint.log; RMainPrint.lean deleted.
