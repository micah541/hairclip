# LOG R_WITN5 (Dec 27, 2026)
Scripts (all read only outside this directory; run with scripts/py.sh: nice 19, PID file, RSS limit 700 MB):
- lb.py, s1.py: own evaluators of round 3; lb.py now uses the centres of the loader's balls, 320 bits. chain.py: own checker of `PosD`.
- mk.py: makes tipg.py, raycylg.py, c7g.py from my round-4 scripts by listed replacements (each must hit). Results out/{tipg,raycylg,c7g}.json, logs out/*.log.
- posray.py: gP against the position integral; breaks of psi3, h2. finite.py: explicit form of LamG.foot (REVIEW M-1). neg_*.py: negative tests (mutated tables were deleted after the run). dr350.py: room of Dr. jcdbg.py: radius of the base enclosure (L-1). premise_list.py: lists premise structures with integrals, derivatives, function quantifiers.
Course: first run of tipg failed jc on 905 cells (enclosure of the base 2e-31 wide by the 128-bit loader) and posind on 804 (NaN from sqrt of a ball with 0, own bug); with the centres and |re|+|im| all pass.
A file scripts/struct.py of mine shadowed the standard module; renamed premise_list.py.
