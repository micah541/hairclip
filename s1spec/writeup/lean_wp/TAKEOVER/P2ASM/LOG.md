# P2ASM log (resumable). Assembly BaseCert -> Cert4P2. Lean: Hairclip/P2A/ (new files only), compile with lq_hc.sh only (scratch queue q.sh)
Files: Gauge (P1End -> angle jets of the flow at t_s, proved here), Rhs (feedback as right side of the clock system), BaseCert (premise), Run (p2_bounds on a truncated
grid), Assembly (cert4P2_of_base; what does not exist yet is an explicit hypothesis). Interfaces and mismatches: INTERFACES.md.
Conventions: slab index i < 179 is D (i+2); tau starts at 0; s = sOf i tau = sA + 2 tau/dt - 2 i; theta := -scJ gamma pi (base angle goes 0 -> -pi), E = -pi.

## Dec 25, 2026 — Step 2 & Step 5.1 compilation complete (`rc=0`, `#print axioms` clean)
- All `P2/`, `P2T/Link.lean`, `P2A/` (`Gauge`, `Rhs`, `BaseCert`, `Start`, `Run`, `Assembly`), and `Main/Final.lean` compiled one at a time via `lq_hc.sh` with `rc=0` and standard `[propext, Classical.choice, Quot.sound]` guards:
  - `P2A.cert4P2_of_base (HB : BaseCert) : Cert4P2 S1Ex.S1 Main.DF3` (`L/P2A/Assembly.lean`)
  - `hairclip_blowupF3SP` and `hairclip_blowup_finite` (`L/Main/Final.lean`)
- `P2CERT/scripts/c6err.py` and `c6cyl.py` aligned with exact rational `BaseCert.nF = [1.1e-12, 4.14564e-11, 1.48725e-9, 4.96702e-8, 1.5e-6]` and `BaseCert.nW = 5e-5`.
