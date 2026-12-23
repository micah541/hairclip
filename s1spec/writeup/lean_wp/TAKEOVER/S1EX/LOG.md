# S1EX log (design of a kernel proof that S1 exists)
- Read Shrinker.lean, s1_proof.tex, prof/s1link/proflink, TipS, TipEncl. Note: `Shrinker` alone is inhabited by the line (ShrinkerSanity), so all content is in the enclosures.
- Route: tail fixed point in s=3(sigma/4)^{4/3} centred at an exact asymptotic ansatz (rational coefs) -> one-parameter family eps;
  integrate BACKWARD from S=4 mu0^3 with piecewise polynomials and a componentwise rational error recursion; two runs eps-,eps+; 1-D IVT on m at the zero of q.
- explore.py (reference values), loss.py (growth of the comparison recursion), gen.py/check.py/tailgate.py (gate), neg.py, tailcheck.py, xcheck.py, mklean.py (kernel measurement).
- Gate closes: out/gate.txt (mu0=7/4), out/gate_mu15_8.txt (mu0=15/8, recommended). mu0=2 fails only because the tip lies 0.0009 from a grid joint.
- Kernel: full certificate 55 s / 105 s wall, no axioms (out/kernel_mu15_8.txt). Scratch Lean files + their oleans deleted.
- DESIGN.md written. DONE. Next if approved: units U0, then U1,U2+U4,U3,U6 in parallel.
