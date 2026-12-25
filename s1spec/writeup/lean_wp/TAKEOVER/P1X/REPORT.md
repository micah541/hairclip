# P1X report (Dec 24, 2026; unreviewed)

- Route: energy method for the angle difference on the closed curve (levels 0 and 5), Riccati matrix for the rate. Details, gate table, run plan, old-proof gaps: DESIGN.md.
- Lean: `lean/CWFlow/Hairclip/P1X/` Jets, Level0, Level5, Step, Time, Chain, Sol, Main; each compiled alone rc=0; hashes out/SHA256.txt; logs out/raw_*.log.
  `P1X.enclosure_of_data : P1Data ... -> Cert4Split.EnclosureCert`, axioms propext, Classical.choice, Quot.sound. No aggregator, no lake build, not committed.
- No analysis is left for Lean. `P1Data` is an unproved premise: no data for it exist yet, only four slabs of the gate.
- Gate [cert]: first slab, 47, 48, 95 close for their stated start values; the chain between them is a forecast [float]. Thinnest: fourth derivative at the end, x1.38.
- Open: driver and run (15-22 h [est]), budget actually propagated from slab to slab, independent checker, review of `P1Data`/`Rate`.
