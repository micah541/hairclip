# S1EX_T report (Dec 23, 2026): far-field part of the S1 existence proof

**Proved** (Hairclip/S1Ex/TailMain.lean, namespace CWFlow.Hairclip.S1Ex.Tail):

    theorem tailHyp : TailHyp TailSet

the frozen interface of S1Ex/Sys.lean (sha b93da7f6...), unchanged. Threshold L0 = Sx = 3375/128, so for every L >= Sx and
all eps in [em, ep] the truncated solution on [Sx, L] exists, its value at Sx is continuous in eps and lies in the start enclosure eS, and
the four exponential bounds hold with constants independent of L.
TailSet = {(eps, sigma, u) | Tube eps (max (15/8) (mu sigma)) u}: closed enclosure around the rational 23-term ansatz (`isClosed_TailSet`, `tube_of_mem`).

**Method.** Truncation from sigma = L, first-exit barriers; no improper integrals, no Gronwall estimate for the tube. Hand proof: LOG.md sections 1-2.

**Files and status.** Compiled one by one with lq_hc.sh in this order, final sources, all rc=0, no warnings or errors (logs/, SOURCES_SHA256.txt):
TailAnsatz, TailAlg, TailCore, TailTube, TailMain. Each ends with #guard_msgs axiom checks: [propext, Classical.choice, Quot.sound].
No forbidden tokens. New number checks are exact rational (`decide +kernel`, `norm_num`).

**Margins (value / allowed).** Exact, tools/pre.py: V barrier 0.985, A barrier 0.902, r barrier 0.997, H 0.99900.
Float, quotients of the literals: start errors eS 0.8411 (k, m, p), 0.99507 (q); hk 0.9963, hm 0.9975, hp 0.9953, hq 0.9894.
All thin ones are exact inequalities checked in Lean, but any change of a literal in Sys.lean needs a rerun.

**Interface.** No issue found.

**Open.** Not independently reviewed; not in an All*.lean; no lake build; not committed. The final per-file compile rebuilt the Tail
oleans, so files importing them (see S1Ex/Exists.lean, other agent) must be compiled after them. S1 existence itself also needs the finite part (S1EX_L).
