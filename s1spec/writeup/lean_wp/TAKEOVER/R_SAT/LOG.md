# R_SAT LOG
- Definitions of all six premises printed with scripts/defs.py and read to the bottom; INDEP_CHECK programs read for their domains
  (eiw, eit, eit2, nd1, cells, e02, chart, shell, cert1, theta complete; nl0 first 150 lines).
- scripts/base_scalar.py -> out/base_scalar.txt: scalar clauses of BaseCertH on the exact base (arb), 179 rows, bad = [].
- scripts/lemmaU.py -> out/lemmaU.txt: 136 quantities of NumUCanonOLR at endpoints and huge parameters (float), none above 1.
- scripts/sliver.py -> out/sliver.txt: NumSliver at c = 26..60 and sampled sup on the true sliver.
- ThetaL/Table.lean parsed: Y 70 x 15, C 69 x 15 x 5.
- scripts/closure.py: unused helper.
- L/RSat/Cert3False.lean: `not_cert3 : not Cert3_PointwiseTablesLM S1 DF3`; compile via lq_hc.sh, output out/lean_cert3false.log.
  Result: rc=0, 315 s, 1 thread, lowest free commit 317 MB. Nothing outside T/R_SAT and L/RSat written; no commit; nothing left running.
