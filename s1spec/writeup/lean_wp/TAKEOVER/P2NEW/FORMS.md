# P2NEW: fixed weight and quadratic form (for K-A). Version 2, Dec 23 (weight, theta0, r0, K unchanged). All numbers here [float] unless stated.

Notation: k = κ̃(τ,·) base curvature (even in x), c̃(τ) = −d ln λ̃/dτ, Q̃(x) = ∫₀ˣ k'², u = θ − θ̃ odd in x, V(x) = ∫₀ˣ k''' u.

    L u = −u'''' − k² u'' + (Q̃ − c̃ x) u' − 2 k k'' u + 2 k V            (identity checked with sympy, scripts/sym_p2.py)

## Weight (independent of τ, exact rational data)
w = e^{−φ}, φ(0) = 0, φ' continuous, piecewise linear with nodes
x   : 0,  2,    4,   6,    8,   10,    13,  16
φ'  : 0,  9/20, 1/2, 7/10, 3/5, 13/20, 3/5, 5/32
and for x ≥ 16: φ' = (5/2)/x, that is w = w(16) (16/x)^{5/2}. So w ∈ C^{1,1}, w'' piecewise continuous.
(φ' continuous at 16: (5/2)/16 = 5/32.) The rate does not depend on the tail exponent between 2.5 and 3.5 [float]; 5/2 is chosen because the far hand-off gains.

## Form (half line, no boundary terms: u(0) = u''(0) = 0, w'(0) = 0)
F(u) = ∫₀^∞ [ −w u''² − 2 w' u' u'' − w'' u u'' + w k² u'² + (w k²)' u u' + ½ (w (c̃ x − Q̃))' u² − 2 w k k'' u² + 2 w k u V ] dx
g(u) = ∫₀^∞ w x k u dx.      F(u) = ⟨Lu, u⟩_w.

## Feedback
c = c̃ + K g(u), K = 8.  (SIGN: plus. P2PLAN wrote c = c̃ − K g; with the equation term −(c − c̃) x k the plus sign is the one
that contributes −K g².)

## REQUIRED INEQUALITY (certificate CoerCert), for every base time τ in slabs 2..180
    F(u) + θ₀ ‖u''‖²_w + r₀ ‖u‖²_w ≤ K g(u)²       with θ₀ = 1/20, r₀ = 3/50, K = 8.
Float value of the best r₀ at θ₀ = 1/20, K = 8: worst 0.0716 (slab 180 end), 0.081 (slab 2); so room 0.0116 for cell boxes.
Second choice if tables get too long: r₀ = 1/20 (the budget closes also with that; see BUDGET.md).
‖xk‖²_w between 3.00 and 3.54.

Riccati states: a = u, b = u', V, G = ∫₀ˣ w x k u; control u''. End condition in G: ≤ K G².
Outer zone (x >= 16): 1/2 (w(c~x - Q~))' = -w[ (3/4) c~ - (5/4) Q~/x ] - (1/2) w k'^2 (q = 5/2). So the damping is about 3/16 minus small terms.
The certificate must hold for u on [0, 1.9 l~] with the REFLECTED base there: k(x) = k(2 l~ - x) for x > l~ (so y = 2 l~ - x runs down to 0.1 l~ >= 44).
(Version 1 said 1.25 l~. The level-0 cut-off zone is now [1.02, 1.9] l~, because on the short zone the cut-off costs 0.044 |u'||u''|; on the long one 0.020.)

EXTRA (version 2, wanted by the cut-off): for x >= 40 the reserve in u'' should be 1/2 instead of 1/20:
    F(u) + (1/20) int_0^40 w u''^2 + (1/2) int_40^inf w u''^2 + r0 |u|^2 <= K g^2.
Float: the worst rate stays 0.0716 (scripts/rates2.py, out/rates2.txt). In the outer zone the density is -w u''^2 + small, so this only changes one number there.
