# R_W4LU checks (read-only review). nice -n 19 python3 -I check_w4lu.py
from mpmath import mp, mpf, exp, log, sqrt, quad, diff
mp.dps = 40
# (a) R_ratio closed form from L_max literal
L = mpf('3.43119'); R = exp(L*log(2))
print('exp(3.43119 ln2) =', R, ' literal 10.7868 room rel =', (mpf('10.7868')-R)/R)
# (b) Hoelder (4/3,4) vs Cauchy-Schwarz twice on random nonneg step data: identical closed form
import random
random.seed(1)
worst = 0
for trial in range(2000):
    n = random.randint(1, 6)
    A = [mpf(random.random()) for _ in range(n)]; B = [mpf(random.random())*5 for _ in range(n)]
    h = mpf(1)/n
    lhs = sum(a**mpf(0.75)*b**mpf(0.25) for a, b in zip(A, B))*h
    JF = sum(A)*h; JG = sum(B)*h
    holder = JF**mpf(0.75)*JG**mpf(0.25)
    cs1 = sqrt(JF)*sqrt(sum(sqrt(a)*sqrt(b) for a, b in zip(A, B))*h)
    cs2 = sqrt(JF)*sqrt(sqrt(JF)*sqrt(JG))
    assert lhs <= cs1*(1+mpf(10)**-30) and cs1 <= cs2*(1+mpf(10)**-30)
    assert abs(cs2 - holder) <= holder*mpf(10)**-30
print('CS-twice final bound == Hoelder(4/3,4) bound (identity sqrt J sqrt(sqrt J sqrt G) = J^(3/4) G^(1/4)); 2000 random checks ok')
# (c) L = Xi'/Xi sanity on inner ramp at g=361147: compare with literal 3.43119 (sampling, informational only)
g = mpf(361147); Kb = mpf(1)/1000; l1 = log(mpf(3)/2)
def W(s): return 1/(exp(-4*(s+mpf(3)/10)) + 1 + exp(4*(s-l1-mpf(3)/10)))
def Xi(w, s): return exp(-4*s)*W(s-log(56)-w)*(1+g*exp(-4*s))*exp(Kb*exp(-s))
mx = 0
for i in range(41):
    s = log(28) + log(2)*i/40
    for w in [0, mpf('0.01'), mpf('0.1'), 1, 4, 16, 100]:
        Lv = abs(diff(lambda x: log(Xi(w, x)), s)); mx = max(mx, Lv)
print('sampled max |Xi\'/Xi| =', mx, '(informational; certified 3.4311881)')
# (d) ratio sup/inf sampled
mr = 0
for w in [0, mpf('0.1'), 1, 16, 100]:
    vals = [Xi(w, log(28)+log(2)*i/80) for i in range(81)]
    mr = max(mr, max(vals)/min(vals))
print('sampled max sup/inf Xi =', mr, '<= 10.7868')
# (e) omega = 28/e^s >= 1/2 on I; D28pL >= 1
print('omega min =', 28/exp(log(56)), ' D28pL =', mpf('1.58762'))
