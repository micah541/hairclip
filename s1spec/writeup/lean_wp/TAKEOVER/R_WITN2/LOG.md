# R_WITN2 log (Dec 26, 2026)
1. Read: P2W2 (Cells, TimeM, TimeC to the zone theorem, Wt, Row, RowData, CertM, Main, Refl), c1, c3, c4l, c1x, c1k, c4n2, wt2, rows, lean_link.
2. scripts/rowcheck.py -> out/rowcheck.txt [exact].
3. scripts/timem.py -> out/timem_{002,003,025,080,130,174,180}.txt [float], summary out/timem_summary.txt; negative control out/negative_slab2_s0_outside.txt (a time before the start of slab 2: 7 clauses fail, as they should). An early version printed l'=0 (ball radii in the difference quotient); fixed by using midpoints before any result was used.
4. scripts/wt.py -> out/wt.txt [float maxima; cert adaptive check].
5. scripts/dO16.py -> out/dO16.txt [cert, with the programs' Taylor models].
6. sha256 of the 9 Lean files = WITN2/snap/SHA256SUMS; tokens; text diff of CertForN/CertForM and of the main theorem.
Nothing written outside R_WITN2; no Lean compile; no commit.
