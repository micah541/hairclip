# SDDEF log (resumable)

- Dec 21: SCOPE.md written (estimate ~1.0-1.5k lines; C^4 matching structural; no new numbers; no premise left for psi3/h2).
- Generator tools/gen_sddef.py -> SDDef/Basis.lean (Hermite basis), SDDef/Data.lean (exact doubles). Not yet compiled.
- Plan files: Basis, Data (generated); Herm (poly-in-affine derivatives, correction jets); Glue; Spline (generic); Cheb+Ext; Def (constructors).
- All 9 SDDef files written and compiled rc=0 (Basis, Data, BasisFacts, Herm, Glue, Spline, Pieces, Def, Plug).
- check_sddef.py: FAILS 0 (literals exact; Lean object jets inside c4fun arb enclosures). Output check_sddef.out.
- Final in-order recompile -> logs/. REPORT.md written. Done; nothing committed.
