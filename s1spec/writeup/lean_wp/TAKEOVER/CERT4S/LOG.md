# CERT4S log (UTC dates; resumable)
- 2026-12-23 start. Read CERT4_SPLIT, C1_AUDIT, C1_identification_v45, step4_proof_v4 (P1, switch, P2), t3/{run_p1,slab}.py, p2/switch.py, Lean C1/*, HandOff, MaxCDF, HairclipMainPi.
- Design: end set = C^4 sup-ball about the explicit 2800-mode centre + L ball (this is all switch.py uses); P2 premise in a-priori dichotomy form on (0,T), no maximality;
  EnclosureCert on closed interval [0,s], sigma clock; link A2 split in ArcInverse / AngleLift / Kinematics / TimeChange; A4, A5 to be proved light.
- Lean files written: Hairclip/Cert4Split/{End96Data(gen),Statements,Glue}.lean, HairclipGlue/Cert4Split.lean; compile one at a time (4000/4000/4000/6000). tools/{probe,ode_check,gen_modes}.py. Only open link = GaugeLink (A2).
- ALL files compiled rc=0 incl. heavy; cert4Pi_of_links proved from GaugeLink only. REPORT.md written. Done; next = review, then A2.
