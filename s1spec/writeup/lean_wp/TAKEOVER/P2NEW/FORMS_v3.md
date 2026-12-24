# P2NEW: fixed weights, cut-off, forms. Version 3 (Dec 23)

Unchanged from FORMS.md: w, theta0 = 1/20, r0 = 3/50, K = 8, the form F and the required inequality C2. Changed: feedback constant in the flow, test function, no saturation, no level 3.
Notation: k = kap~(tau,.), c~ (one definition: the tip formula), Q~ = int_0^x k'^2, V[u] = int_0^x k'''u, R[u] = 2(k'u' - k''u + V[u]) = 2 int_0^x k'u''.

**Weight.** w = e^{-phi}, phi(0)=0, phi' continuous and piecewise linear, nodes x = 0,2,4,6,8,10,13,16 with values 0, 9/20, 1/2, 7/10, 3/5, 13/20, 3/5, 5/32; phi' = 5/(2x) for x >= 16.
**Second weight.** W = w sigma^4, sigma = 1 + x^2/64, all x.
**Cut-off.** zeta(tau,x) = Z(x/l~), Z = 1 on [0,1.02], Z = 0 on [1.9,inf), Z = 1 - (10z^3-15z^4+6z^5), z = (x/l~ - 1.02)/0.88. omega = W zeta^8.
**Base beyond l~.** k(x) = k(2l~-x) for l~ <= x <= 1.9 l~.

**Form** (z = zeta u; z(0) = z''(0) = 0, z = z' = 0 at 1.9 l~):
F_w(z) = int [ -w z''^2 - 2w'z'z'' - w''zz'' + w k^2 z'^2 + (w k^2)'zz' + 1/2 (w(c~x - Q~))'z^2 - 2wkk''z^2 + 2wkzV[z] ] dx = <Lz,z>_w,   g_w(z) = int w x k z.

**C2 (unchanged; made by P2KA):**  F_w(z) + (1/20)|z''|_w^2 + (3/50)|z|_w^2 <= 8 g_w(z)^2  for every base time in slabs 2..180, for all z with z(0)=0, z = z' = 0 at 1.9 l~, z'' piecewise continuous.
It is applied to z = zeta u, never to u.

**Feedback in the flow:** c = c~ + 8.1 g,  g = int w zeta^2 x k u.  With e := int w zeta(1-zeta) x k u: g = g_w(z) - e, and 8 g_w(z)^2 - 8.1 g^2 <= 648 e^2.

**Energies.** N0^2 = |z|_w^2, B^2 = |z''|_w^2, N4^2 = int omega u''''^2, D^2 = int omega (u^{(6)})^2.
