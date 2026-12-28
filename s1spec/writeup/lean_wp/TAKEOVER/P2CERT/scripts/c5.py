"""[cert] C5 clock of the base alone: I = sum over slabs 2..180 of int lam~^4 dtau (slab 2 from tau_a), min lam~, |c~ + (ln lam~)_tau|, joints of ln lam~ and l~.
lam~ = exp(ln lam~), ln lam~ = the stored polynomial of degree 8 in tc.  exp(4 p) as a Taylor polynomial with rigorous tail; its integral is exact.
usage: c5.py OUTFILE [--shift q]   (--shift: negative test, ln lam~ replaced by ln lam~ + q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
sh = arb(sys.argv[3]) if len(sys.argv) > 3 else arb(0)
NEED = dict(I=arb('8.074e-6'), lam=arb('6.4e-5'), c=arb('1e-19'), j=arb('1e-30'))
tot = arb(0); oldsum = arb(0); lmin = None; lmax = None; cm = arb(0); jl = arb(0); je = arb(0); per = []; prev = None; tau = arb(0); emin = emax = None
for i in range(2, 181):
    B = base(i); p = B.lnlam + T.tconst(sh); a = TCA if i == 2 else arb(-1)
    E = T.texp(p * 4, 30); P = E.integral(); I = (P(arb(1)) - P(a)) * B.dt / 2; tot += I; tau += B.dt * (1 - a) / 2
    # monotone: derivative of ln lam~ < 0 on the slab, so the extrema are the end values
    r = arb(0, 1); dp = p.derivative(); mono = bool(dp(r) < 0)
    if not mono: raise SystemExit(f'slab {i}: not monotone')
    v0, v1 = p(a), p(arb(1)); oldsum += (4 * v0).exp() * B.dt * (1 - a) / 2
    lmin = amax(None if lmin is None else -lmin, -v1); lmin = -lmin; lmax = amax(lmax, v0)
    d = T.tsup_sub(B.c + B.Yd[B.n + 1], a, 1, 32); cm = amax(cm, d)
    el0, el1 = B.ell(arb(-1)), B.ell(arb(1))
    if prev: jl = amax(jl, abs(p(arb(-1)) - prev[0]).upper()); je = amax(je, (abs(el0 - prev[1]) / el0).upper())
    prev = (v1, el1); emin = -amax(-emin if emin is not None else None, -B.ell(a)); emax = amax(emax, el1)
    per.append(dict(slab=i, I_up=up(I), I_lo=dn(I), lam_end_lo=dn(v1.exp()), c_def_up=up(d, 4)))
lm = lmin.exp()
ok = dict(I=bool(tot <= NEED['I']), lam=bool(lm >= NEED['lam']), c=bool(cm <= NEED['c']), jumps=bool(jl <= NEED['j'] and je <= NEED['j']))
res = dict(cert='C5', shift=str(sh), I=[dn(tot), up(tot)], need_I='8.074e-6', room_I=dn(NEED['I'] / tot, 6), start_value_sum=up(oldsum), lam_min=dn(lm), lam_max=up(lmax.exp()), need_lam='6.4e-5',
           room_lam=dn(lm / NEED['lam'], 6), sup_c_plus_dlnlam=up(cm, 5), need_c='1e-19', room_c=dn(NEED['c'] / cm, 4), jump_lnlam=up(jl, 4), jump_ell_rel=up(je, 4), tau_length=[dn(tau, 18), up(tau, 18)], ok=ok, per_slab=per)
json.dump(res, open(sys.argv[1], 'w'), indent=0); res.pop('per_slab'); print(json.dumps(res, indent=0))
