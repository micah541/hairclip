# P2KA log (resumable)
Rules: write only here; python3 -I -B, nice 19, one process, <800 MB, no Lean/git.
- P2NEW/FORMS.md did not exist at the start (10:27); own derivation of the form used.
- [float] scripts/jets.py (base jets, all slabs), wopt.py (weight: -w'/w piecewise linear, nodes 0,1.5,3,4.5,6,8,10,12 values (0,14,13,17,23,18,23)/32, then 3.5/x), ric.py (state (a,b,V,G), backward Riccati), design.py (table knots).
- [float] result: 12 table knots over slabs 2..180, W interpolated linearly between two knots with a free parameter t: rate >= 0.0425 on all sampled slabs, reserve theta=0.1, K=8.
- PLAN section 5 slip: u is odd, so a(0)=0 and the end condition at the tip is W_bb(0)>=0 (not W_aa(0)>=0).
- selftest.py (known answer, non-local state and mode removal): agrees. cert.py written, cross-checked (xcheck.py). First pass with own weight: slabs 2,20,80,180 certify at rate 0.04, theta=0.1.
- P2NEW/FORMS.md v1 appeared (10:38): weight, theta=1/20, rate 3/50, K=8 fixed there. Switched everything to it (ric.py, design.py, cert.py read the same constants).
- full run: bash scripts/all.sh out (inner then outer, slabs 2-180, rate 0.06, theta 1/20).
- Full run 1 (FORMS v1): 179/179 slabs ok, inner and outer (out/*.jsonl, now superseded). FORMS v2 appeared: outer zone to 1.9 ell with reserve 1/2 for x>=40. Adapting outer.py (nu grows like x; X1=1.9 ell; Rc=1/2 on x>=35) and the E values of the tables; everything is rerun after that.
- FORMS v2 version: tables sha 3aee5f75; samples pass. Full run 1, extra, full run 2 (byte compare), frozen.py started 11:0x (second.sh in scratch).
- FORMS v2 runs 1 and 2 done, 179/179 ok, byte-identical; extra, xcheck, frozen (38 tables without mixing, float) done. REPORT.md final. FINISHED.
