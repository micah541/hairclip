"""clauses beta_mem, close, slope of DataF.OK; also closureInt at the two end points (Main.ClosureSigns) by the same rule."""
from fcore import *
LD = lean(); beta, e = init(); out = {}; N, tau = 32768, Fr(1, 80)
C, Z, R, B = rect(LD, beta, tau, N)
ok = dict(beta_mem=LD['b2_lo_q'] <= beta <= LD['b2_hi_q'], close=le(abs(C) + R, A(e)), slope=le(A(Fr(3, 2)) + R, Z))
out = dict(Nq=N, tau=str(tau), C=C.str(6), slope=Z.str(15), rerr=R.str(4), B=B.str(8), e=A(e).str(4), ok=ok)
for nm in ('b2_lo_q', 'b2_hi_q'):
    c, _, r, _ = rect(LD, LD[nm], tau, N); out[nm] = dict(C=c.str(8), rerr=r.str(4), sign=1 if lt(r, c) else -1 if lt(c, -r) else 0)
print(json.dumps(out, indent=1)); json.dump(out, open(T + 'P1FIN/out/closure.json', 'w'), indent=1)
