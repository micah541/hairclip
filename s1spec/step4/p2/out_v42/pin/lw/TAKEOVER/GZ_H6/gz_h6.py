#!/usr/bin/env python3
"""GZ-H6 (Python gate, track Z): Lean-shaped certified replay of the restated H6 closure (Z0_REVIEW.md §2-§3), with every
input that Z0 typed as [est] redone from pinned files / Lean literals, the final choices fixed (R_lo, route, piece lengths,
side-member offset), the covering arithmetic certified, the far end checked against the step-4 far-family certificate,
and D4 quantified.  Two independent backends evaluate the same formulas:
  * ARB : python-flint arb (prec 192), true functions (tan, atan, exp, log, rpow);
  * RI  : exact outward rational intervals (ri.py), transcendental functions replaced by the Lean-shaped bounds
          (tanAdd_bounds: tan(atan s + d) <= (s+d)/(1 - d^2/2 - s d); atan A <= A; cos >= 1 - A^2/2; sin <= A;
          y^p by the exact check q^5000 >= y^5123; e^{-6/5} <= 1/3.3201 (Lean LemmaU/Weight); ln 1.5 >= 0.4054 by an exact
          Taylor check; ln x <= (x-1)/sqrt x).
Every Lean literal proposed in out/LITERAL_TABLE.json must dominate the RI enclosure (exact Fraction comparison); that is
the exact-rational pre-check of the norm_num targets.  Any failing check raises (STOP).
usage: nice -n 19 python3 -I -B gz_h6.py OUTDIR        (RSS watchdog 800 MB, polled every 0.5 s; no ulimit -v)"""
import os, sys, json, hashlib, threading, time, re, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ri as RIm
from ri import RI, rmax, rmin
from flint import arb, ctx
ctx.prec = 192


# ---------------------------------------------------------------- watchdog (VmRSS polled every 0.5 s)
def _wd():
    while True:
        try:
            with open('/proc/self/status') as f:
                for ln in f:
                    if ln.startswith('VmRSS:') and int(ln.split()[1]) > 800 * 1024:
                        sys.stderr.write('watchdog: RSS > 800 MB, abort\n'); os._exit(99)
        except Exception:
            pass
        time.sleep(0.5)


threading.Thread(target=_wd, daemon=True).start()
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()

# ---------------------------------------------------------------- pinned inputs (asserted against FINAL_manifest_v39)
P2 = '/home/claude/s1spec/step4/p2'
MAN = f'{P2}/out_v39/FINAL_manifest_v39.json'
MAN_SHA = '3a59de04'
PINNED = {
    'zone3_interface': '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t5_zone3/out/zone3_interface.json',
    'h3_arb': f'{P2}/out_v33/h3_arb.json',
    'h2f_result_arb': f'{P2}/out_v33/h2f_result_arb.json',
    't9_cone_v33': f'{P2}/out_v33/t9_cone_v33.json',
    't9_far_v32': f'{P2}/out/t9_far_v32.json',
    't9_lemmaO_far': f'{P2}/out/t9_lemmaO_far.json',
    'h4far_v38': f'{P2}/out_v38/h4far_v38.json',
    'notes_v38': f'{P2}/out_v38/notes_v38.json',
    'constants_b1': f'{P2}/t8se/constants/constants_b1.json',
    'h4_true': '/home/claude/s1spec/writeup/lean_wp/AUDIT_H4/h4_true.json',
}
RETUNE = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
RETUNE_SUMS = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/SHA256SUMS'
LEAN = '/tmp/claude-1000/s/232534144914/scratchpad/lean8043/lean/CWFlow/Hairclip'
Z0 = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/Z0'


def manifest_pins():
    assert sha(MAN).startswith(MAN_SHA), 'manifest v39 hash'
    m = json.load(open(MAN)); pins = {}
    for s in m['stages']:
        for k in ('inputs', 'outputs'):
            for e in s.get(k, []):
                p = e['path']; ap = p if p.startswith('/') else os.path.normpath(os.path.join('/home/claude/s1spec/step4', p))
                pins.setdefault(ap, set()).add(e['sha256'])
    return pins


def check_inputs():
    pins = manifest_pins(); rec = {}
    for nm, p in PINNED.items():
        h = sha(p)
        assert p in pins, ('not pinned in v39', p)
        assert h in pins[p], ('pinned hash mismatch', p)
        rec[nm] = dict(path=p, sha256=h, pinned_v39=True)
    h = sha(RETUNE)
    assert any(ln.split()[0] == h and ln.split()[1].endswith('lemmaU_bhat101_cert.json') for ln in open(RETUNE_SUMS) if ln.strip())
    rec['retune_cert'] = dict(path=RETUNE, sha256=h, pinned_v39=False, note='unpinned re-tune stage; hash matches its own SHA256SUMS')
    return rec


# ---------------------------------------------------------------- Lean literals (read-only; each asserted to occur)
LEAN_LITS = [  # (file, regex that must match, meaning)
    ('Defs2Families.lean', r'def coneFam : OFamily := ⟨50, 3, 12 / 100, 18 / 100, 8 / 100, 3 / 100, 4 / 1000⟩', 'coneFam'),
    ('Defs2Families.lean', r'def farFam : OFamily := ⟨113, 2, 15 / 100, 3 / 10, 8 / 100, 4 / 100, 4 / 1000⟩', 'farFam'),
    ('Defs2Families.lean', r'def coneR0 : ℝ := 300', 'cone centres from 300'),
    ('Defs2Families.lean', r'def coneR1 : ℝ := 380', 'cone centres to 380'),
    ('Defs2Families.lean', r'def farR0 : ℝ := 490', 'far centres from 490'),
    ('Defs2Families.lean', r'def farCentres \(ϑ₁ : ℝ → ℝ\) \(θend : ℝ\) : Set ℝ := uIcc \(ϑ₁ farR0\) θend', 'farCentres'),
    ('H6/Arc.lean', r'def devC : Dev := ⟨0\.007481, 0\.03956, 0\.023915⟩', 'devC'),
    ('H6/Arc.lean', r'def devF : Dev := ⟨0\.0043727, 0\.038095, 0\.028771⟩', 'devF'),
    ('H6/EndFace.lean', r'theorem cone_C0_dev : coneP\.C0 1\.6001e-7 \* √1\.6001e-7 ≤ 0\.00227', 'cone C0 dev'),
    ('H6/EndFace.lean', r'theorem far_C0_dev : farP\.C0 6\.134e-9 \* √6\.134e-9 ≤ 0\.00093', 'far C0 dev'),
    ('H6/EndFace.lean', r'sCovDrift devC devF 1\.6e-5', 'drift angle 1.6e-5'),
    ('H6/EndFace.lean', r'kCovCDrift devC devF 8e-5', 'drift curvature 8e-5'),
    ('H6/Defs.lean', r'def piece \(Lx sx kx Lm n3m g3m sm len : ℝ\) : ℝ :=\s*sq1 sx \^ 2 \* \(√\(√\(sq1 sm\)\) \* p32 \(Lx / Lm\) \* \(n3m \+ g3m\) \+ 3 \* \(sx \+ sm\) \* kx \^ 2 \* √\(len / Lx\)\)', 'piece formula'),
    ('H6/Defs.lean', r'150 ≤ rayY .*< 253', 'present stripSet [150,253)'),
    ('LemmaU/Closure.lean', r'\| 0 => 4\.87165e-6\s*\| 1 => 2\.62614e-4\s*\| _ => 0\.02582', 'Bfine (re-tune)'),
    ('HandOff.lean', r'def alpha1 : ℝ := 3 / 20000', 'alpha1'),
    ('HandOff.lean', r'\| 0 => 2e-7\s*\| _ => 1e-5', 'H3thr'),
    ('HandOff.lean', r'\| 0 => 1e-6\s*\| 1 => 5e-6\s*\| _ => 1e-5', 'H2fthr'),
    ('HandOff.lean', r'def yWin0 : ℝ := 50', 'yWin0'),
    ('HandOff.lean', r'def yWin1 : ℝ := 2025 / 8', 'yWin1'),
    ('HandOff.lean', r'h2f : ∀ j < 3, shellE \(fun y => slopeOf 700 h y - Uprof P₁\.alpha y\) j 60 700', 'h2f window [60,700]'),
    ('Defs2Far.lean', r'def pExp : ℝ := 5123 / 5000', 'pExp'),
    ('Defs2Far.lean', r'def cU : ℝ := 816 / 625', 'cU'),
    ('Defs2Far.lean', r'def Uprof \(α y : ℝ\) : ℝ := cU \* α \* y \^ pExp', 'Uprof'),
    ('Defs2Far.lean', r'Real\.exp \(-\(4 \* \(σ \+ 3 / 10\)\)\) \+ 1 \+ Real\.exp \(4 \* \(σ - ell1 - 3 / 10\)\)', 'W profile'),
    ('Defs2Far.lean', r'def ell1 : ℝ := Real\.log \(3 / 2\)', 'ell1'),
    ('Defs2Far.lean', r'def shellE \(v : ℝ → ℝ\) \(j : ℕ\) \(y₀ y₁ : ℝ\) : ℝ :=\s*∫ s in Real\.log y₀\.\.Real\.log y₁, 28 / Real\.exp s \* sDer j v s \^ 2', 'shellE weight 28/y'),
    ('Defs2Far.lean', r'def rChi : ℝ := 253', 'rChi'),
    ('LemmaU/Weight.lean', r'3\.3201', 'e^{6/5} >= 3.3201'),
    ('LemmaU/WindowSob.lean', r'def S0U \(B : ℕ → ℝ\) : ℝ := √\(B 0 / \(wminU \* ell1\) \+ 2 \* √\(B 0 \* B 1\) / wminU\)', 'S0U formula'),
    ('Glue/Zone3CoverLate.lean', r'\|\(B\.P τ\)\.xi - \(B\.P B\.τ₁\)\.xi\| ≤ 1 / 100000 \* B\.lam1', 'frame drift 1e-5'),
    ('Glue/Zone3CoverLate.lean', r'0\.00227 \+ 3/4\)·50λ₁', 'cone arc height (0.00227+3/4)*50'),
    ('Glue/Zone3CoverLate.lean', r'0\.00093 \+ 2/4\)·113λ₁ ≤ 56\.606', 'far arc height (0.00093+2/4)*113'),
    ('LemmaU/Spec.lean', r'\|B\.f τ y\| ≤ 0\.10032', 'Z1 box (zone III, OPEN in Lean)'),
    ('Glue/RegOpenZone3.lean', r'≤ 0\.182 \* \(C\.e', 'crude axis angle 0.182'),
]


def check_lean():
    rec = {}; files = sorted(set(f for f, _, _ in LEAN_LITS))
    for f in files:
        rec[f] = sha(os.path.join(LEAN, f))
    for f, rx, what in LEAN_LITS:
        txt = open(os.path.join(LEAN, f), encoding='utf-8').read()
        assert re.search(rx, txt), ('Lean literal not found', f, what)
    head = open('/mnt/c/Users/micahw/hairclip/.git/HEAD').read().strip()
    return dict(files_sha256=rec, git_HEAD_ref=head, literals=[dict(file=f, what=w) for f, _, w in LEAN_LITS],
                note='working tree has uncommitted re-tune edits (Bfine); per-file sha256 recorded')


# ---------------------------------------------------------------- backends
class ArbB:
    name = 'arb'

    @staticmethod
    def c(s): return arb(str(s)) if not isinstance(s, Fr) else arb(s.numerator) / s.denominator

    sqrt = staticmethod(lambda x: x.sqrt())
    @staticmethod
    def tanadd(s, d): return (s.atan() + d).tan()
    @staticmethod
    def tansum(a, b): return (a + b) / (1 - a * b)          # tan(atan a + atan b), a b < 1
    @staticmethod
    def cos_lo(A): return 1 / (1 + A * A).sqrt()          # cos a for tan a = A (worst case)
    @staticmethod
    def sin_hi(A): return A / (1 + A * A).sqrt()
    @staticmethod
    def powp(y): return y ** (arb(5123) / 5000)
    @staticmethod
    def expm12(): return (-arb(6) / 5).exp()
    @staticmethod
    def ell(): return (arb(3) / 2).log()
    @staticmethod
    def lnx(x): return x.log()
    @staticmethod
    def hi(x): return Fr(math.nextafter(float(x.upper()), math.inf))
    @staticmethod
    def lo(x): return Fr(math.nextafter(float(x.lower()), -math.inf))
    @staticmethod
    def mx(a, b): return a if a.upper() >= b.upper() else b   # used only for upper bounds
    @staticmethod
    def mnu(a, b): return a if a.upper() <= b.upper() else b  # min of two valid upper bounds


class RIB:
    name = 'ri'
    c = staticmethod(lambda s: RI.c(Fr(str(s))) if not isinstance(s, Fr) else RI.c(s))
    sqrt = staticmethod(lambda x: x.sqrt())

    @staticmethod
    def tanadd(s, d):
        """tanAdd_bounds (H6/Numbers.lean:34): 0 <= s, 0 <= d <= 1, 0 < 1 - d^2/2 - s d."""
        sh, dh = s.hi, d.hi
        den = 1 - dh * dh / 2 - sh * dh
        assert s.lo >= 0 and d.lo >= 0 and dh <= 1 and den > 0
        return RI(s.lo, (sh + dh) / den)

    @staticmethod
    def tansum(a, b): return RIB.tanadd(a, b)          # atan b <= b
    @staticmethod
    def cos_lo(A): return RI(1 - A.hi * A.hi / 2, 1)
    @staticmethod
    def sin_hi(A): return RI(0, A.hi)

    @staticmethod
    def powp(y): return RI(RIm.powp_lo(y.lo), RIm.powp_hi(y.hi), exact=True)

    @staticmethod
    def expm12():
        lo12, hi12 = RIm.exp_taylor(Fr(6, 5))
        assert Fr('3.3201') <= lo12            # Lean: e^{6/5} >= 3.3201
        return RI(1 / hi12, 1 / Fr('3.3201'))

    @staticmethod
    def ell():
        a, b = Fr('0.4054'), Fr('0.4055')
        assert RIm.exp_taylor(a)[1] <= Fr(3, 2) <= RIm.exp_taylor(b)[0]   # e^0.4054 <= 1.5 <= e^0.4055
        return RI(a, b)

    @staticmethod
    def lnx(x):
        assert x.lo >= 1
        return RI(0, ((x - 1) / x.sqrt()).hi)        # ln x <= (x - 1)/sqrt x for x >= 1

    hi = staticmethod(lambda x: x.hi)
    lo = staticmethod(lambda x: x.lo)
    mx = staticmethod(lambda a, b: rmax(a, b))
    mnu = staticmethod(lambda a, b: a if a.hi <= b.hi else b)


# ---------------------------------------------------------------- the model
S0F, D1C, D1F = '0.08', '0.007481', '0.0043727'
D2C, D2F, D3C, D3F = '0.03956', '0.038095', '0.023915', '0.028771'
D0C, D0F = '0.00227', '0.00093'
DANG, DCURV = '1.6e-5', '8e-5'
BF = ('4.87165e-6', '2.62614e-4', '0.02582')
ALPHA1 = Fr(3, 20000); CU = Fr(816, 625); PE = Fr(5123, 5000)
H3T = ('2e-7', '1e-5'); H2FT = ('1e-6', '5e-6'); YW1 = Fr(2025, 8); YTOP3 = Fr(3, 2) * YW1   # 379.6875
DRIFT = Fr(1, 100000)
SIDE = Fr(145)          # side-member offset sigma_s (far bases), see D1 block
YSTAR = Fr(640)         # far centres below YSTAR use cone 300/380 + far 490 for the lower half of the base


class Model:
    def __init__(self, E, R_lo, slope_253='member', side=SIDE, ystar=YSTAR):
        self.E = E; self.R = Fr(R_lo); self.slope_253 = slope_253; self.side = Fr(side); self.ystar = Fr(ystar)
        c = E.c; self.q = {}
        self.ellv = E.ell()

    # -- profile and t1 axis angles ---------------------------------------------------------------
    def U(self, y):
        E = self.E; return E.c(CU) * E.c(ALPHA1) * E.powp(E.c(Fr(y)))

    def sob(self, E0, E1):
        E = self.E; return E.sqrt(E0 / self.ellv + 2 * E.sqrt(E0 * E1))

    def V_H3(self, y):
        """(H3) window [yw, 1.5 yw] with yw = max(50, y/1.5) <= 253.125 contains y; weight 28/y >= 28/top on it."""
        E = self.E; y = Fr(y); assert y <= YTOP3
        top = max(Fr(75), y); w = E.c(top) / 28
        return self.sob(w * E.c(H3T[0]), w * E.c(H3T[1]))

    def V_H2f(self, y):
        """(H2f) on [60, 700]: sub-window [y/1.5, y], weight <= y/28."""
        E = self.E; y = Fr(y); assert 90 <= y <= 700
        w = E.c(y) / 28
        return self.sob(w * E.c(H2FT[0]), w * E.c(H2FT[1]))

    def V_inc(self, y):
        """|v(y)| <= |v(379.6875)| + sqrt(ln(y/379.6875)) * sqrt((y/28) G_1), G_1 <= 5e-6 on [60, 700] (Cauchy-Schwarz)."""
        E = self.E; y = Fr(y); assert YTOP3 < y <= 700
        return self.V_H3(YTOP3) + E.sqrt(E.lnx(E.c(y / YTOP3))) * E.sqrt(E.c(y) / 28 * E.c(H2FT[1]))

    def V(self, y):
        y = Fr(y); E = self.E; opts = []
        if y <= YTOP3: opts.append(self.V_H3(y))
        if 90 <= y <= 700: opts.append(self.V_H2f(y))
        if YTOP3 < y <= 700: opts.append(self.V_inc(y))
        b = opts[0]
        for o in opts[1:]: b = E.mnu(b, o)
        return b

    def A(self, y):
        """tan(axis angle) of the member with centre at hand-off ray coordinate y: |f(t1, y)| <= U(alpha1, y) + sup|v|
        (Glue/RegOpenZone3.axis_angle_handOff; monotone in y, so A(top) bounds a cell of centres)."""
        key = ('A', Fr(y))
        if key not in self.q: self.q[key] = self.U(y) + self.V(y)
        return self.q[key]

    # -- U-fine strip (present time) ---------------------------------------------------------------
    def strip(self, A_cone):
        E = self.E; R = self.R; e12 = E.expm12()
        r1 = E.c(Fr(150) / R) ** 4; r2 = E.c(R / 225) ** 4
        inv_eps = 1 + e12 * (r1 + r2)                       # 1/W(-ln(150/R))
        inv_ell = 1 + e12 * (1 + E.c(Fr(16, 81)))           # 1/W(ell) = 1/W(0)
        wm = 1 / E.mx(inv_eps, inv_ell)
        Eu = [E.c(b) / wm for b in BF]
        S0 = self.sob(Eu[0], Eu[1]); S1 = self.sob(Eu[1], Eu[2])
        WIN = [(Fr(225), R, Fr(253) / Fr(3, 2)), (Fr(253), Fr(253) / Fr(3, 2), Fr(253))]
        ws = []
        for yb, y0, y1 in WIN:
            U1 = self.U(yb)
            ws.append(dict(yb=yb, y0=y0, y1=y1, U1=U1, F0=U1 + S0, D1=E.c(PE) * U1 + S1))
        F0s = E.mx(ws[0]['F0'], ws[1]['F0'])
        sS = E.tansum(F0s, A_cone)                                       # route B
        sq = lambda s: 1 + s * s
        p32 = lambda x: x * E.sqrt(x)
        kmax = E.mx(*[E.c(50) * w['D1'] / E.c(w['y0']) for w in ws])
        kS = p32(sq(sS)) * kmax
        acc = None
        for w in ws:
            y0, y1 = E.c(w['y0']), E.c(w['y1'])
            pw = E.sqrt((1 / y0 ** 3 - 1 / y1 ** 3) / 3)
            nw = (E.sqrt(Eu[2]) + E.sqrt(Eu[1])) / (y0 * E.sqrt(y0)) + \
                ((E.c(PE) * E.c(PE) - E.c(PE)) * w['U1'] + 3 * (w['F0'] + sS) * w['D1'] ** 2) * pw
            acc = nw * nw if acc is None else acc + nw * nw
        nS = sq(sS) ** 2 * E.sqrt(E.sqrt(sq(F0s))) * p32(E.c(50)) * E.sqrt(acc)
        return dict(wminExt=wm, inv_eps=inv_eps, inv_ell=inv_ell, S0=S0, S1=S1, U1_225=ws[0]['U1'], U1_253=ws[1]['U1'],
                    F0_1=ws[0]['F0'], F0_2=ws[1]['F0'], F0s=F0s, D1_1=ws[0]['D1'], D1_2=ws[1]['D1'], sS=sS, kS=kS, nS=nS)

    # -- closure (Lean formulas of H6/EndFace with restated pieces) -----------------------------------
    def closure(self, sS, kS, nS, lens):
        E = self.E; c = E.c; sq = lambda s: 1 + s * s; p32 = lambda x: x * E.sqrt(x)
        s0 = c(S0F)
        s_cov = E.tanadd(s0, E.mx(c(D1C), c(D1F)) + c(DANG))
        sm_c, sm_f = E.tanadd(s0, c(D1C)), E.tanadd(s0, c(D1F))
        k_cov = p32(sq(s0)) * c('0.03') + E.mx(c(D2C), c(50) / 113 * c(D2F)) + c(DCURV)
        kf_cov = p32(sq(s0)) * c('0.04') + E.mx(c(D2F), c(113) / 50 * c(D2C)) + c(113) / 50 * c(DCURV)

        def piece(Lx, sx, kx, Lm, n3m, g3m, sm, ln):
            Lx, Lm = c(Lx), c(Lm)
            return sq(sx) ** 2 * (E.sqrt(E.sqrt(sq(sm))) * p32(Lx / Lm) * (c(n3m) + c(g3m)) + 3 * (sx + sm) * kx ** 2 * E.sqrt(c(ln) / Lx))
        pc = lambda Lm, ln: piece(50, s_cov, k_cov, Lm, '0.004', D3C if Lm == 50 else D3F, sm_c if Lm == 50 else sm_f, ln)
        pf = lambda Lm, ln: piece(113, s_cov, kf_cov, Lm, '0.004', D3C if Lm == 50 else D3F, sm_c if Lm == 50 else sm_f, ln)
        coneK3 = E.sqrt(nS ** 2 + pc(50, lens['C300']) ** 2 + pc(50, lens['C380']) ** 2 + pc(113, lens['C490']) ** 2)
        farK3 = E.sqrt(pf(50, lens['F300']) ** 2 + pf(50, lens['F380']) ** 2 + pf(113, lens['FOWN']) ** 2 + 2 * pf(113, lens['FSIDE']) ** 2)
        return dict(s_cov=s_cov, sm_c=sm_c, sm_f=sm_f, k_cov=k_cov, kf_cov=kf_cov,
                    cone_slope=E.mx(s_cov, sS), cone_K2=E.mx(p32(sq(s_cov)) * k_cov, kS), cone_K3=coneK3,
                    far_slope=s_cov, far_K2=p32(sq(s_cov)) * kf_cov, far_K3=farK3)

    # -- geometry in the hand-off frame (lambda_1 units, ray coordinate Y, height H) ------------------
    def slope_member(self, y_m, far=False):
        """present ray slope inside the conclusion region |x_m| <= 1 of the member with centre y_m:
        angle <= atan(s0 + d1) + atan A(y_m)  (memberDev slope + t1 axis angle)."""
        E = self.E; return E.tansum(E.c(S0F) + E.c(D1F if far else D1C), self.A(y_m))

    def region(self, y_m, far=False):
        """ray-coordinate interval certainly covered by the present arc points |x_m| <= 1 of member y_m:
        Y(+-1) = y_m +- L (cos a -+ eta sin a), |eta| <= s0 + d0 (graph through the centre at t1, slope <= s0, plus C0 dev)."""
        E = self.E; L = E.c(113 if far else 50); A = self.A(y_m)
        h = L * (E.cos_lo(A) - (E.c(S0F) + E.c(D0F if far else D0C)) * E.sin_hi(A))
        yc = E.c(Fr(y_m))
        return yc - h, yc + h, h

    def build_regions(self, strip):
        self.reg = {300: self.region(300), 380: self.region(380), 490: self.region(490, far=True)}
        E = self.E
        self.sl = {300: self.slope_member(300), 380: self.slope_member(380), 490: self.slope_member(490, far=True)}
        # segments of present ray slope (upper bounds), hand-off ray coordinate
        self.F0s = strip['F0s']
        r3, r38, r49 = self.reg[300], self.reg[380], self.reg[490]
        assert E.hi(r3[0]) <= Fr(253) - DRIFT and E.lo(r3[1]) >= 340 and E.hi(r38[0]) <= 340 and E.lo(r38[1]) >= 420 and E.hi(r49[0]) <= 420
        self.Y490hi = E.lo(r49[1])
        seg = [(self.R + DRIFT, Fr(253) - DRIFT, strip['F0s'])]
        if self.slope_253 == 'Z1':
            seg += [(Fr(253) - DRIFT, Fr(253), self.sl[300]), (Fr(253), Fr('379.5'), E.c('0.10032')), (Fr('379.5'), Fr(420), self.sl[380])]
        else:
            seg += [(Fr(253) - DRIFT, Fr(340), self.sl[300]), (Fr(340), Fr(420), self.sl[380])]
        seg += [(Fr(420), self.Y490hi, self.sl[490])]
        self.seg = seg

    def slope_int(self, a, b, extra=None):
        """upper bound of int_a^b |slope| dY over the segments (and an extra segment (lo, hi, slope))."""
        E = self.E; a, b = Fr(a), Fr(b); assert a <= b
        segs = list(self.seg) + ([extra] if extra else [])
        tot = E.c(0); cov = []
        for lo, hi, s in segs:
            l, h = max(lo, a), min(hi, b)
            if l < h:
                tot = tot + E.c(h - l) * s; cov.append((l, h))
        cov.sort(); x = a
        for l, h in cov:
            assert l <= x, ('slope gap', float(x), float(l)); x = max(x, h)
        assert x >= b, ('slope segments do not reach', float(x), float(b))
        return tot

    # -- low-end lemma (A3) / D4 --------------------------------------------------------------------
    def low_end(self, ya, yb, Yq):
        """xi_C of the present ray-chart point at hand-off ray coordinate Yq, for every cone member with centre in [ya, yb]:
        xi <= -(y_c - Yq) cos a + dH sin a,  dH = int_Yq^{y_c} |slope| + 50 d0c sqrt(1 + s_c^2)."""
        E = self.E; A = self.A(yb); sc = self.slope_member(yb)
        dH = self.slope_int(Yq, yb) + E.c(50) * E.c(D0C) * E.sqrt(1 + sc * sc)
        xi = -(E.c(Fr(ya) - Fr(Yq))) * E.cos_lo(A) + dH * E.sin_hi(A)
        return xi, dH

    # -- cone target pieces ------------------------------------------------------------------------
    def cone_target(self, ya, yb):
        E = self.E; A = self.A(yb); sn, cs = E.sin_hi(A), E.cos_lo(A); sc = self.slope_member(yb)
        out = {}
        out['C300'] = E.c(88) + self.slope_int(252, 340) * sn
        out['C380'] = E.c(80) + self.slope_int(340, 420) * sn
        dH420 = self.slope_int(ya, 420) + E.c(50) * E.c(D0C) * E.sqrt(1 + sc * sc)
        out['C490'] = E.c(150) - (E.c(420 - Fr(yb)) * cs - dH420 * sn)
        out['base_hi'] = E.c(Fr(yb)) + 150 + (E.c(D0C) + E.c('0.75')) * 50 * sn      # base end x = +3 (arc height, B4 slope 1/4)
        return out

    # -- far target pieces (regime R1: centre in [490, YSTAR)) --------------------------------------
    def far_target_R1(self, ya, yb):
        E = self.E; A = self.A(yb); sn, cs = E.sin_hi(A), E.cos_lo(A); sF = self.slope_member(yb, far=True)
        hF = E.lo(self.region(yb, far=True)[2]); assert Fr(yb) - Fr(ya) <= hF
        own = (Fr(yb) - hF, Fr(yb), sF)             # every y_F in [ya,yb]: own region [y_F - hF, y_F + hF] contains [yb - hF, yb]
        out = {}
        assert Fr(yb) - hF <= self.Y490hi, 'own region of F must meet far 490 region'
        cen = E.c(113) * E.c(D0F) * E.sqrt(1 + sF * sF)
        out['Ylo'] = E.c(Fr(ya)) - 226 - (E.c(D0F) + E.c('0.5')) * 113 * sn       # base end x = -2 (arc height 56.606)
        out['Ym113'] = E.c(Fr(yb)) - 113 * cs + (E.c(S0F) + E.c(D0F)) * 113 * sn  # own conclusion end x = -1
        dH340 = self.slope_int(340, yb, extra=own) + cen
        out['F300'] = E.c(226) + (E.c(340 - Fr(ya)) * cs + dH340 * sn)
        out['F380'] = E.c(80) + self.slope_int(340, 420) * sn
        dH420 = self.slope_int(420, yb, extra=own) + cen
        out['F490'] = E.c(Fr(yb) - 420) - 113 + dH420 * sn
        return out

    def far_target_R2(self, ya, yb):
        """lower side member at xi_F = -side exists in farCentres: its t1 ray coordinate >= y_F - side - s0 side sin a."""
        E = self.E; A = self.A(yb)
        return dict(Yside=E.c(Fr(ya)) - E.c(self.side) - E.c(S0F) * E.c(self.side) * E.sin_hi(A))

    def side_cover(self):
        """side member at xi_F = +-side on F's t1 arc: axis angle to F's axis <= atan s0 (F's t1 graph slope), present arc
        points x_m = +-1 at height <= (s0 + d0f) L_f: its region in xi_F contains [side - h, side + h]."""
        E = self.E; s0 = E.c(S0F)
        h = E.c(113) * (E.cos_lo(s0) - (s0 + E.c(D0F)) * E.sin_hi(s0))
        return dict(h_side=h, lo=E.c(self.side) - h, hi=E.c(self.side) + h)


# ---------------------------------------------------------------- run
def up_lit(x, sig):
    """smallest decimal with `sig` significant digits that is >= x (x Fraction > 0)."""
    e = math.floor(math.log10(float(x))) - sig + 1
    q = Fr(10) ** e if e >= 0 else Fr(1, 10 ** (-e))
    return Fr(math.ceil(x / q)) * q


def dn_lit(x, sig):
    e = math.floor(math.log10(float(x))) - sig + 1
    q = Fr(10) ** e if e >= 0 else Fr(1, 10 ** (-e))
    return Fr(math.floor(x / q)) * q


def fs(x):
    """exact decimal string of a Fraction with power-of-ten denominator"""
    x = Fr(x); s = '-' if x < 0 else ''; x = abs(x)
    d = x.denominator; k = 0
    while d % 10 == 0 or d % 2 == 0 or d % 5 == 0:
        if d == 1: break
        x *= 10; d = x.denominator; k += 1
    assert x.denominator == 1, 'not a decimal'
    n = str(x.numerator)
    if k == 0: return s + n
    n = n.rjust(k + 1, '0')
    return s + n[:-k] + '.' + n[-k:]


def main():
    outdir = os.path.abspath(sys.argv[1]); os.makedirs(outdir, exist_ok=True)
    rec_in = check_inputs(); rec_lean = check_lean()
    Z = {k: json.load(open(p)) for k, p in PINNED.items()}
    checks = []                        # (name, ok, detail)

    def chk(name, ok, **det):
        checks.append(dict(name=name, ok=bool(ok), **{k: (float(v) if isinstance(v, Fr) else v) for k, v in det.items()}))
        if not ok:
            raise SystemExit('STOP: check failed: %s %s' % (name, det))

    # pinned certificates the hypotheses rest on
    chk('h3_arb certifies (H3) at the HandOffWith thresholds', Z['h3_arb']['all_ok'] and
        [r['threshold'] for r in Z['h3_arb']['rows']['win']] == [2e-7, 1e-5, 1e-5, 1e-5] and
        all(r['margin_arb'] > 1 for r in Z['h3_arb']['rows']['win']))
    chk('h2f_result_arb certifies (H2f) at the HandOffWith thresholds', Z['h2f_result_arb']['all_ok'] and
        Z['h2f_result_arb']['thresholds'] == [1e-6, 5e-6, 1e-5])
    b3 = Z['zone3_interface']['box_III_380']
    chk('zone3 box_III_380 (Z1) b0 <= 0.10032 on [253, 379.5]', b3['region'] == [253, 379.5] and arb(b3['b0']['arb'].replace('+/-', '+/-')).upper() <= arb('0.10032'))

    MB = {'arb': ArbB, 'ri': RIB}
    res = {}
    for R_lo in (145, 141):
        for nmB, E in MB.items():
            M = Model(E, R_lo)
            A_cone = M.A(380)
            st = M.strip(A_cone)
            M.build_regions(st)
            res[(R_lo, nmB)] = (M, st)

    # ---------- axis angles (redo of the [est] 0.0928) ----------
    AX = {}
    for nmB, E in MB.items():
        M = res[(145, nmB)][0]
        AX[nmB] = {str(y): dict(U=M.U(y), V_H3=(M.V_H3(y) if Fr(y) <= YTOP3 else None), V_H2f=(M.V_H2f(y) if 90 <= Fr(y) <= 700 else None),
                                V_inc=(M.V_inc(y) if YTOP3 < Fr(y) <= 700 else None), A=M.A(y))
                   for y in (300, 340, '379.6875', 380, 420, 490, 560, 640, 700)}

    # ---------- choose R_lo: low-end lemma for every cone centre cell ----------
    def low_end_table(R_lo, nmB, Yq=None, mode='member'):
        M = Model(MB[nmB], R_lo, slope_253=mode); st = M.strip(M.A(380)); M.build_regions(st)
        Yq = Fr(R_lo) + 1 if Yq is None else Fr(Yq)
        rows = []
        for k in range(16):
            ya, yb = Fr(300 + 5 * k), Fr(305 + 5 * k)
            xi, dH = M.low_end(ya, yb, Yq)
            rows.append(dict(cell=[float(ya), float(yb)], xi_hi=MB[nmB].hi(xi), dH_hi=MB[nmB].hi(dH)))
        worst = max(rows, key=lambda r: r['xi_hi'])
        return dict(R_lo=R_lo, Yq=Yq, mode=mode, rows=rows, xi_hi=worst['xi_hi'], margin=Fr(-150) - worst['xi_hi'], worst_cell=worst['cell'])

    LE = {}
    for R_lo in (145, 141):
        for mode in ('member', 'Z1'):
            for nmB in MB:
                LE[(R_lo, mode, nmB)] = low_end_table(R_lo, nmB, mode=mode)
    # D4: the present design (strip [150, 253), point at hand-off 150), certified bound
    for mode in ('member', 'Z1'):
        for nmB in MB:
            LE[('design150', mode, nmB)] = low_end_table(150, nmB, Yq=Fr(150) + DRIFT, mode=mode)
    # decision: R_lo = 145 if its certified (RI, member route, no Z1) margin >= 1 lambda_1, else 141
    R_CH = 145 if LE[(145, 'member', 'ri')]['margin'] >= 1 else 141
    chk('low-end lemma (A3), R_lo=%d, member route, RI (Lean-shaped)' % R_CH, LE[(R_CH, 'member', 'ri')]['margin'] > 0,
        margin=LE[(R_CH, 'member', 'ri')]['margin'], xi_hi=LE[(R_CH, 'member', 'ri')]['xi_hi'])
    chk('low-end lemma (A3), R_lo=%d, member route, arb' % R_CH, LE[(R_CH, 'member', 'arb')]['margin'] > 0, margin=LE[(R_CH, 'member', 'arb')]['margin'])

    # ---------- literals: strip constants (route B) ----------
    lits = {}

    def lit(name, val_by_backend, sig=None, dirn='up', fixed=None, meaning='', lean='', thr=None):
        a, r = val_by_backend['arb'], val_by_backend['ri']
        if dirn == 'up':
            ah, rh = ArbB.hi(a), RIB.hi(r)
            L = Fr(fixed) if fixed is not None else up_lit(max(ah, rh), sig)
            chk('literal %s >= RI enclosure (exact) and >= arb' % name, L >= rh and L >= ah * (1 - Fr(1, 10 ** 15)), lit=L, ri_hi=rh, arb_hi=ah)
            raw = ah
        else:
            al, rl = ArbB.lo(a), RIB.lo(r)
            L = Fr(fixed) if fixed is not None else dn_lit(min(al, rl), sig)
            chk('literal %s <= RI enclosure (exact) and <= arb' % name, L <= rl and L <= al * (1 + Fr(1, 10 ** 15)), lit=L, ri_lo=rl, arb_lo=al)
            raw = al
        if thr is not None:
            chk('literal %s against threshold %s' % (name, thr), (L < Fr(thr)) if dirn == 'up' else (L > Fr(thr)), lit=L)
        lits[name] = dict(lit=fs(L), raw=float(raw), dir=dirn, arb=str(a), ri=[float(RIB.lo(r)), float(RIB.hi(r))],
                          ri_hi_exact=str(RIB.hi(r)) if dirn == 'up' else str(RIB.lo(r)),
                          room=float((L / raw) if dirn == 'up' else (raw / L)), meaning=meaning, lean=lean,
                          thr=thr)
        return L

    def both(fn):
        return {nmB: fn(res[(R_CH, nmB)]) for nmB in MB}

    Acone = lit('AX_cone', both(lambda t: t[0].A(380)), 4, meaning='tan(axis angle) at t1, every cone centre y in [300,380] (U(alpha1,380) + sup|v|; (H3) to 379.6875, then (H2f) increment)',
                lean='Z4a: |f(t1,y)| <= AX_cone on [300,380] (replaces est 0.0928)')
    lit('AX_300', both(lambda t: t[0].A(300)), 4, meaning='axis angle, cone centre 300 ((H3) window [200,300])', lean='low-end lemma (A3)')
    lit('AX_490', both(lambda t: t[0].A(490)), 4, meaning='axis angle, far centre 490 ((H2f))', lean='far 490 region, far-base low end')
    lit('AX_640', both(lambda t: t[0].A(640)), 4, meaning='axis angle, far centres [490,640]', lean='regime R1 targets')
    lit('AX_700', both(lambda t: t[0].A(700)), 4, meaning='axis angle, far centres [640,700]', lean='regime R2 lower-side existence')
    lit('wminExt', both(lambda t: t[1]['wminExt']), 6, dirn='down', meaning='min W on [-ln(150/%d), ln 1.5] (convexity of 1/W; e^{6/5} >= 3.3201)' % R_CH, lean='N2 wminExt')
    for k, sig, mean in (('S0', 6, 'S0 = (B0/(wminExt l1) + 2 sqrt(B0 B1)/wminExt)^1/2'), ('S1', 6, 'S1'), ('U1_225', 6, 'U(alpha1, 225)'),
                         ('U1_253', 6, 'U(alpha1, 253)'), ('F0s', 6, 'sup|f| on the strip windows = U1(253) + S0'),
                         ('D1_1', 6, '|r f_r| window rho=150'), ('D1_2', 6, '|r f_r| window rho=253/1.5')):
        lit(k, both(lambda t, k=k: t[1][k]), sig, meaning=mean, lean='N3')
    sS = lit('sS', both(lambda t: t[1]['sS']), 3, meaning='strip slope, route B: tan(atan F0 + atan AX_cone)', lean='ufineStrip2_of_ufine', thr='0.25')
    kS = lit('kS', both(lambda t: t[1]['kS']), 3, meaning='strip L_c|k| (1+sS^2)^{3/2} 50 D1/y0', lean='ufineStrip2_of_ufine', thr='0.18')
    nS = lit('nS', both(lambda t: t[1]['nS']), 3, meaning='strip ||h_xxx||_L2 (zone3.py strip_part)', lean='ufineStrip2_of_ufine', thr='0.18')

    # ---------- covering: cone targets ----------
    cone_rows = {nmB: [] for nmB in MB}
    for nmB, E in MB.items():
        M = res[(R_CH, nmB)][0]
        for k in range(16):
            ya, yb = Fr(300 + 5 * k), Fr(305 + 5 * k)
            o = M.cone_target(ya, yb)
            cone_rows[nmB].append(dict(cell=[float(ya), float(yb)], **{kk: E.hi(v) for kk, v in o.items()}))
    LENS = dict(C300=Fr(100), C380=Fr(85), C490=Fr(115), F300=Fr(100), F380=Fr(85), FOWN=Fr(232), FSIDE=Fr(120))
    for nmB in MB:
        for k in ('C300', 'C380', 'C490'):
            w = max(r[k] for r in cone_rows[nmB])
            chk('cone piece %s x_c-length <= %s (%s)' % (k, LENS[k], nmB), w <= LENS[k], worst=w)
        w = max(r['base_hi'] for r in cone_rows[nmB])
        chk('cone base upper end inside far-490 region (%s)' % nmB, w <= res[(R_CH, nmB)][0].Y490hi, base_hi=w, reg490_hi=res[(R_CH, nmB)][0].Y490hi)

    # regions and cut points
    REG = {}
    for nmB, E in MB.items():
        M = res[(R_CH, nmB)][0]
        REG[nmB] = {str(m): dict(lo=E.hi(v[0]), hi=E.lo(v[1]), half=E.lo(v[2])) for m, v in M.reg.items()}
        r3, r38, r49 = REG[nmB]['300'], REG[nmB]['380'], REG[nmB]['490']
        chk('cut 252 inside cone-300 region (%s)' % nmB, r3['lo'] <= 252 <= r3['hi'], lo=r3['lo'], margin=Fr(252) - r3['lo'])
        chk('cut 340 inside cone-300 and cone-380 regions (%s)' % nmB, r38['lo'] <= 340 <= r3['hi'], m1=Fr(340) - r38['lo'], m2=r3['hi'] - 340)
        chk('cut 420 inside cone-380 and far-490 regions (%s)' % nmB, r49['lo'] <= 420 <= r38['hi'], m1=Fr(420) - r49['lo'], m2=r38['hi'] - 420)

    # ---------- covering: far targets ----------
    far_rows = {nmB: [] for nmB in MB}; far_R2 = {nmB: [] for nmB in MB}
    for nmB, E in MB.items():
        M = res[(R_CH, nmB)][0]
        y = Fr(490)
        while y < YSTAR:
            yb = min(y + 5, YSTAR)
            o = M.far_target_R1(y, yb)
            far_rows[nmB].append(dict(cell=[float(y), float(yb)], **{kk: E.hi(v) if kk != 'Ylo' else E.lo(v) for kk, v in o.items()}))
            y = yb
        y = YSTAR
        while y < 700:
            yb = min(y + 7, Fr(700))
            far_R2[nmB].append(dict(cell=[float(y), float(yb)], Yside=E.lo(M.far_target_R2(y, yb)['Yside']))); y = yb
        sc = M.side_cover()
        chk('side member region covers [113, 226] in xi_F (%s)' % nmB, E.hi(sc['lo']) <= 113 and E.lo(sc['hi']) >= 226,
            lo=E.hi(sc['lo']), hi=E.lo(sc['hi']))
        w = min(r['Ylo'] for r in far_rows[nmB])
        chk('far base lower end (ray) > 252 for every far centre in [490,%s] (%s)' % (YSTAR, nmB), w > 252, Ylo_min=w, margin=w - 252)
        for k in ('F300', 'F380'):
            ww = max(r[k] for r in far_rows[nmB])
            chk('far piece %s x_F-length <= %s (%s)' % (k, LENS[k], nmB), ww <= LENS[k], worst=ww)
        ww = max(r['F490'] for r in far_rows[nmB])
        chk('far piece far-490 (as lower side) x_F-length <= FSIDE %s (%s)' % (LENS['FSIDE'], nmB), ww <= LENS['FSIDE'], worst=ww)
        ww = max(r['Ym113'] for r in far_rows[nmB])
        chk('own region lower end of F inside far-490 region, centres < %s (%s)' % (YSTAR, nmB), ww <= M.Y490hi, Ym113=ww, reg490_hi=M.Y490hi)
        ww = min(r['Yside'] for r in far_R2[nmB])
        chk('lower side member centre ray >= 490 for centres in [%s,700] (%s)' % (YSTAR, nmB), ww >= 490, Yside_min=ww, margin=ww - 490)

    # far beyond 700 / far end: step-4 certificate
    lo_far = Z['t9_lemmaO_far']; h4 = Z['h4far_v38']; t9f = Z['t9_far_v32']; cb = [p for p in Z['constants_b1']['per_slab'] if p['slab'] == 180][0]
    ell = cb['scalars']['ell']; arcd = lo_far['arc']
    side_arc = SIDE * Fr(repr(arcd['Jmax'])) / Fr(repr(arcd['xi_dot_min']))
    FE = dict(XSTART_490=h4['XSTART'], ell=ell, rows=len(h4['rows']), first_row=h4['rows'][0]['centres'], last_row=h4['rows'][-1]['centres'],
              last_row_mirror=h4['rows'][-1]['mirror'], h4_all_ok=h4['all_ok'], h4_min_margin=h4['min_margin'],
              t9_far_v32_margins=t9f['margins'], t9_far_region='base arclength x >= 148 (all slab-180 cells to the far end; mirror by reflection)',
              lemmaO_far=dict(G=arcd['G'], XL=arcd['XL'], xi_end_min=arcd['xi_end_min'], checks=lo_far['checks'], ok=lo_far['ok']),
              side_arclength_offset_hi=float(side_arc), lowest_far_base_arclength=h4['XSTART'] - 229)
    chk('far end: H4 rows cover every centre from XSTART(490) through the far end (ceil ELLHI >= ell_hi)',
        h4['all_ok'] and h4['rows'][0]['centres'][0] <= h4['XSTART'] and h4['rows'][-1]['centres'][1] >= ell[1] and h4['rows'][-1]['mirror'] is True
        and all(h4['rows'][i]['centres'][1] == h4['rows'][i + 1]['centres'][0] for i in range(len(h4['rows']) - 1)),
        XSTART=h4['XSTART'], ell_hi=ell[1], last=h4['rows'][-1]['centres'][1])
    chk('far end: Lean far centres (ray >= 490 => radius >= 490 => base arclength >= XSTART) lie in the t9_far/t9_lemmaO_far region (x_c - G >= XK)',
        h4['XSTART'] - arcd['G'] >= lo_far['data']['XK'] and lo_far['ok'] and all(lo_far['checks'].values()) and all(v > 1 for v in t9f['margins'].values()),
        x_c_minus_G=h4['XSTART'] - arcd['G'], XK=lo_far['data']['XK'])
    chk('far end: member arc covers the whole base (G Jmin cos >= X L: xi_end_min >= 226)', arcd['xi_end_min'] >= arcd['XL'] == 226.0, xi_end_min=arcd['xi_end_min'])
    chk('far end: side member (xi_F = +-145) base-arclength offset < 210 (ray 490..700 arclength) and << ell - XSTART',
        side_arc < 210 and Fr(repr(ell[0])) - side_arc > Fr(repr(h4['XSTART'])), offset=side_arc)
    chk('far end: notes_v38 far family subset of v3.2 and base min r 264 >= 252', Z['notes_v38']['far_family']['subset'] and
        Z['notes_v38']['far_family']['cylinder_base_min_r'] >= 252 and Z['notes_v38']['far_family']['t9_lemmaO_far_ok'])

    # ---------- closure with the literal strip values (N1) ----------
    CL = {}
    for nmB, E in MB.items():
        M = res[(R_CH, nmB)][0]
        CL[nmB] = M.closure(E.c(sS), E.c(kS), E.c(nS), LENS)
    THR = dict(cone_slope='0.25', cone_K2='0.18', cone_K3='0.18', far_slope='0.25', far_K2='0.3', far_K3='0.3')
    OUT = {}
    for k, thr in THR.items():
        OUT[k] = lit(k, {nmB: CL[nmB][k] for nmB in MB}, 4, fixed=(sS if k == 'cone_slope' else None),
                     meaning='H6 closure output (restated, %s)' % k, lean='h6_numbers_v2', thr=thr)
    for k in ('s_cov', 'k_cov', 'kf_cov'):
        lit(k, {nmB: CL[nmB][k] for nmB in MB}, 6, meaning='closure ingredient', lean='h6_numbers_v2')
    # N5 margins (exact)
    N5 = {}
    for k, thr in THR.items():
        m = dn_lit(Fr(thr) / OUT[k], 3)
        chk('N5 margin %s: %s * %s <= %s' % (k, fs(OUT[k]), fs(m), thr), OUT[k] * m <= Fr(thr))
        N5[k] = dict(lit=fs(OUT[k]), factor=fs(m), thr=thr)

    # ---------- comparison with the chain (fidelity) and Z0 replica ----------
    zi = Z['zone3_interface']['cone_family']['H6']['at_Bhat_ref']
    fid = dict(chain_far_K3_two_pieces=zi['far']['K3']['bound'], chain_min_margin=Z['zone3_interface']['cone_family']['H6']['at_Bhat_ref']['min_margin'],
               chain_e_cone=Z['zone3_interface']['cone_family']['covering']['e_cone'], chain_e_far=Z['zone3_interface']['cone_family']['covering']['e_far'],
               chain_far_covers_from=Z['zone3_interface']['cone_family']['covering']['far_covers_from'])

    # ---------- write ----------
    tag_file = os.path.join('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out', 'gz_h6.json')
    for k, v in lits.items():
        v['cert_tag'] = '@cert file=%s key=literals/%s/raw raw=%r lit=%s dir=%s kind=%s' % (
            tag_file.replace('/home/claude/', ''), k, v['raw'], v['lit'], v['dir'], 'a' if k.startswith(('cone_', 'far_')) else 'c')
    ser = lambda E, x: [float(E.lo(x)), float(E.hi(x))]
    out = dict(
        item='GZ-H6: Lean-shaped certified replay of the restated H6 closure and the ray->cylinder step (Z0_REVIEW.md), all [est] inputs redone',
        label='certified (arb, and exact outward rational intervals with Lean-shaped bounds)',
        decisions=dict(R_lo=R_CH, strip='hand-off ray [R_lo+1, 252) inside present radius [R_lo, 253] (drift 1e-5)', route='B (ray angle + t1 axis angle)',
                       pieces={k: fs(v) for k, v in LENS.items()}, side_offset=fs(SIDE), regime_split=fs(YSTAR),
                       low_end_slope_on_253_300='member route (cone-300 conclusion region; no Z1 needed)'),
        literals=lits, N5=N5,
        axis_angles={nmB: {y: {k: (ser(MB[nmB], v) if v is not None else None) for k, v in d.items()} for y, d in AX[nmB].items()} for nmB in MB},
        low_end={'%s/%s/%s' % k: dict(R_lo=v['R_lo'] if not isinstance(v['R_lo'], Fr) else float(v['R_lo']), Yq=float(v['Yq']), mode=v['mode'],
                                      xi_hi=float(v['xi_hi']), margin=float(v['margin']), worst_cell=v['worst_cell'],
                                      rows=[dict(cell=r['cell'], xi_hi=float(r['xi_hi']), dH_hi=float(r['dH_hi'])) for r in v['rows']]) for k, v in LE.items()},
        regions={nmB: {m: {kk: float(vv) for kk, vv in d.items()} for m, d in REG[nmB].items()} for nmB in MB},
        cone_targets={nmB: [{k: (float(v) if isinstance(v, Fr) else v) for k, v in r.items()} for r in cone_rows[nmB]] for nmB in MB},
        far_targets_R1={nmB: [{k: (float(v) if isinstance(v, Fr) else v) for k, v in r.items()} for r in far_rows[nmB]] for nmB in MB},
        far_targets_R2={nmB: [{k: (float(v) if isinstance(v, Fr) else v) for k, v in r.items()} for r in far_R2[nmB]] for nmB in MB},
        far_end=FE, fidelity_chain=fid, checks=checks, n_checks=len(checks), all_ok=all(c['ok'] for c in checks),
        args=dict(argv=[sys.argv[0], '<OUTDIR>'], outdir_note='OUTDIR (argv[1]) is recorded in args_run.json next to this file, so that two runs into different directories are byte-identical', cwd=os.getcwd(), env={k: os.environ.get(k) for k in ('PATH', 'PYTHONHASHSEED', 'LC_ALL')},
                  python=sys.version.split()[0], flint=__import__('flint').__version__, arb_prec=ctx.prec, ri_grid=RIm.GRID,
                  scripts={p: sha(p) for p in (os.path.abspath(__file__), os.path.join(HERE, 'ri.py'))},
                  inputs=rec_in, lean=rec_lean, z0_review_sha256=sha(os.path.join(Z0, 'Z0_REVIEW.md'))))
    fo = os.path.join(outdir, 'gz_h6.json')
    json.dump(out, open(fo + '.tmp', 'w'), indent=1, sort_keys=True); os.replace(fo + '.tmp', fo)
    json.dump(dict(argv=sys.argv, outdir=outdir, cwd=os.getcwd()), open(os.path.join(outdir, 'args_run.json'), 'w'), indent=1)
    # human summary
    print('R_lo =', R_CH, '; low-end margins (member, RI):', {r: float(LE[(r, 'member', 'ri')]['margin']) for r in (145, 141)},
          '; design150 (member, RI):', float(LE[('design150', 'member', 'ri')]['margin']))
    for k, v in lits.items():
        print('  %-12s lit %-12s raw(arb) %.10g  RI %s  room x%.5f' % (k, v['lit'], v['raw'], v['ri'], v['room']))
    for k, v in LE.items():
        print('  low-end %-24s Yq %-10.5f xi_hi %.6f margin %.6f worst %s' % ('/'.join(map(str, k)), float(v['Yq']), float(v['xi_hi']), float(v['margin']), v['worst_cell']))
    for nmB in MB:
        print('  [%s] regions' % nmB, {m: (round(float(d['lo']), 4), round(float(d['hi']), 4)) for m, d in REG[nmB].items()})
        print('  [%s] cone pieces max' % nmB, {k: round(float(max(r[k] for r in cone_rows[nmB])), 4) for k in ('C300', 'C380', 'C490', 'base_hi')})
        print('  [%s] far R1 max' % nmB, {k: round(float(max(r[k] for r in far_rows[nmB])), 4) for k in ('F300', 'F380', 'F490', 'Ym113')},
              'Ylo min', round(float(min(r['Ylo'] for r in far_rows[nmB])), 4), 'R2 Yside min', round(float(min(r['Yside'] for r in far_R2[nmB])), 4))
    print('  far end', json.dumps(FE)[:600])
    print('checks:', len(checks), 'all ok' if out['all_ok'] else 'FAIL')


if __name__ == '__main__':
    main()
