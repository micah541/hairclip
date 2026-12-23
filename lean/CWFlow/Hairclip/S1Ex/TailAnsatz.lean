import CWFlow.Hairclip.Prelude

/-!
# S1Ex, far field (1): the rational ansatz

Records: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_T/` (`LOG.md` §1; generator `tools/gen_ansatz.py`). With `t = 1/s`,
`Y_j(t) = Σ_{n ≤ 22} a_{n,j} tⁿ` satisfies the linear part of the far-field system up to the single power `t²³`
(`anz0`–`anz2`). The coefficients are exact rationals; the identities are checked by the kernel on lists.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.S1Ex.Tail

/-- Horner evaluation of a list of rational coefficients. -/
def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => (a : ℝ) + t * ev l t

/-- The derivative of `ev`. -/
def dv : List ℚ → ℝ → ℝ
  | [], _ => 0
  | _ :: l, t => ev l t + t * dv l t

theorem hasDerivAt_ev (l : List ℚ) (t : ℝ) : HasDerivAt (ev l) (dv l t) t := by
  induction l with
  | nil => simpa [ev, dv] using hasDerivAt_const t (0 : ℝ)
  | cons a l ih =>
    have h := ((hasDerivAt_id t).mul ih).const_add (a : ℝ)
    simpa [ev, dv] using h

theorem continuous_ev (l : List ℚ) : Continuous (ev l) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ev l t).continuousAt

/-- `c + t d/dt` on coefficients. -/
def tD : ℚ → List ℚ → List ℚ
  | _, [] => []
  | c, a :: l => c * a :: tD (c + 1) l

theorem ev_tD (l : List ℚ) (t : ℝ) : ∀ c : ℚ, ev (tD c l) t = c * ev l t + t * dv l t := by
  induction l with
  | nil => intro c; simp [tD, ev, dv]
  | cons a l ih => intro c; simp only [tD, ev, dv, ih]; push_cast; ring

/-- `x + c y` on coefficients. -/
def lc : List ℚ → ℚ → List ℚ → List ℚ
  | [], c, y => y.map (c * ·)
  | x, _, [] => x
  | a :: x, c, b :: y => (a + c * b) :: lc x c y

theorem ev_map (c : ℚ) (t : ℝ) (l : List ℚ) : ev (l.map (c * ·)) t = c * ev l t := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ev_lc (c : ℚ) (t : ℝ) : ∀ x y : List ℚ, ev (lc x c y) t = ev x t + c * ev y t := by
  intro x
  induction x with
  | nil => intro y; simp [lc, ev, ev_map]
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp [lc, ev]
    | cons b y => simp only [lc, ev, ih]; push_cast; ring

/-- Rational evaluation. -/
def evq : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: l, t => a + t * evq l t

theorem ev_cast (l : List ℚ) (t : ℚ) : ev l (t : ℝ) = (evq l t : ℚ) := by
  induction l with
  | nil => simp [ev, evq]
  | cons a l ih => simp only [ev, evq, ih]; push_cast; ring

theorem abs_ev_le (l : List ℚ) {t : ℝ} {T : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ T) :
    |ev l t| ≤ (evq (l.map abs) T : ℚ) := by
  induction l with
  | nil => simp [ev, evq]
  | cons a l ih =>
    simp only [ev, evq, List.map_cons]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    gcongr
    exact h0.trans h1

/-- `t^n` as a coefficient list times `r`. -/
def mono (r : ℚ) : ℕ → List ℚ
  | 0 => [r]
  | n + 1 => 0 :: mono r n

theorem ev_mono (r : ℚ) (t : ℝ) : ∀ n, ev (mono r n) t = r * t ^ n
  | 0 => by simp [mono, ev]
  | n + 1 => by simp only [mono, ev, ev_mono r t n]; push_cast; ring

/-- Equality of coefficient lists, decided by `≤` in both directions (the kernel evaluates `≤` on `ℚ`). -/
def eqL : List ℚ → List ℚ → Bool
  | [], [] => true
  | a :: x, b :: y => decide (a ≤ b) && decide (b ≤ a) && eqL x y
  | _, _ => false

theorem ev_congr (t : ℝ) : ∀ x y : List ℚ, eqL x y = true → ev x t = ev y t := by
  intro x
  induction x with
  | nil => intro y h; cases y with
    | nil => rfl
    | cons b y => simp [eqL] at h
  | cons a x ih => intro y h; cases y with
    | nil => simp [eqL] at h
    | cons b y =>
      simp only [eqL, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ev, ev, le_antisymm h.1.1 h.1.2, ih y h.2]

/-- coefficients `a_{n,0}`, `n ≤ 22`, of the ansatz -/
def a0 : List ℚ := [1, (-7 / 48), 385 / 4608, (-39655 / 663552), 665665 / 127401984, 1375739365 / 6115295232, (-2053160864755 / 1761205026816), 400804002473875 / 84537841287168, (-545523697484891125 / 32462531054272512), 639409620356437805875 / 14023813415445725184, (-7400680096069804168625 / 1346286087882789617664), (-85225571098153435685610875 / 64621732218373901647872), 548115663843414041224022298125 / 37222117757783367349174272, (-212014635165656643273521106914375 / 1786661652373601632760365056), 133126972240163358184968745634504375 / 171519518627865756744995045376, (-90364081190288921441174372687896958125 / 24698810682412668971279286534144), 9019416081298899889215820334616981356875 / 18968686604092929769942492058222592, 260021114680943473566117212676037766397671875 / 910496956996460628957239618794684416, (-3854975958092062993212896945123288990286762353125 / 786669370844941983419055030638607335424), 2230702885075796330282978287686945999335191018440625 / 37760129800557215204114641470653152100352, (-4085674814497803591523660096191996942460008554035146875 / 7249944921706985319190011162365405203267584), 3950163281723236276913965498761725473238051748803902146875 / 1043992068725805885963361607380618349270532096, (-50928983194736370595780452789780795764389525103005901734375 / 100223238597677365052482714308539361529971081216)]
/-- coefficients `a_{n,1}`, `n ≤ 22`, of the ansatz -/
def a1 : List ℚ := [(-1), (-5 / 48), 455 / 4608, (-85085 / 663552), 24079055 / 127401984, (-1511535025 / 6115295232), (-26957055125 / 1761205026816), 215144256952625 / 84537841287168, (-570314645402376875 / 32462531054272512), 1304836837479714163625 / 14023813415445725184, (-560395062780446967448375 / 1346286087882789617664), 88866705705419779336574375 / 64621732218373901647872, 4146036872620222018736171875 / 37222117757783367349174272, (-110277375174270812966204004383125 / 1786661652373601632760365056), 136555643690551892058950102360580625 / 171519518627865756744995045376, (-182812465846526289554381493354106019375 / 24698810682412668971279286534144), 1049324702819364948029818432586032192203125 / 18968686604092929769942492058222592, (-267056259224356615479705552537039011856034375 / 910496956996460628957239618794684416), (-20378735112718536816513992600377880104139271875 / 786669370844941983419055030638607335424), 1146256054212850851771519436241055156156012802896875 / 37760129800557215204114641470653152100352, (-4159003048742339645202227655098955471082857450121403125 / 7249944921706985319190011162365405203267584), 7963664477352358995969027341734137610975333194762586140625 / 1043992068725805885963361607380618349270532096, (-8007404111520665634308709164684139169641236042456954477890625 / 100223238597677365052482714308539361529971081216)]
/-- coefficients `a_{n,2}`, `n ≤ 22`, of the ansatz -/
def a2 : List ℚ := [1, 5 / 48, 25 / 4608, (-45955 / 663552), 24929905 / 127401984, (-3111643535 / 6115295232), 2203567491125 / 1761205026816, (-207380625076625 / 84537841287168), (-7993117286279125 / 32462531054272512), 666170577030900316375 / 14023813415445725184, (-566983964802026069923625 / 1346286087882789617664), 180122924429194765038645625 / 64621732218373901647872, (-567205484222159943895271411875 / 37222117757783367349174272), 107889257935641565083411969383125 / 1786661652373601632760365056, 1070520526938082522872495109559375 / 171519518627865756744995045376, (-92483711833626324836461913004824520625 / 24698810682412668971279286534144), 1056674903732617907636656370853269150996875 / 18968686604092929769942492058222592, (-538825112540915664607195003689033711755965625 / 910496956996460628957239618794684416), 3942901070600068504982429148264406886245572171875 / 786669370844941983419055030638607335424, (-1128648827075462035962051346634328667746036471996875 / 37760129800557215204114641470653152100352), (-22539037026140262060275248308413738574277254846396875 / 7249944921706985319190011162365405203267584), 4014264303025579182213388304950854145743296261587054859375 / 1043992068725805885963361607380618349270532096, (-8047343474821690101564849956251882254085035678184419181609375 / 100223238597677365052482714308539361529971081216)]
def r0 : ℚ := -4532679504331536983024460298290490823030667734167525254359375 / 400892954390709460209930857234157446119884324864
def r1 : ℚ := -88081445226727321977395800811525530866053596467026499256796875 / 50111619298838682526241357154269680764985540608
def r2 : ℚ := -233372960769829012945380648731304585368466034667348156266671875 / 133630984796903153403310285744719148706628108288

theorem id0 : eqL (lc (lc a0 1 a1) 1 (0 :: tD (1 / 4) a0)) (mono r0 23) = true := by decide +kernel
theorem id1 : eqL (lc (lc a1 1 a2) 1 (0 :: tD 0 a1)) (mono r1 23) = true := by decide +kernel
theorem id2 : eqL (lc (lc a2 (-1) a0) 1 (0 :: tD (-1 / 4) a2)) (mono r2 23) = true := by decide +kernel

theorem anz0 (t : ℝ) : ev a0 t + ev a1 t + t * (ev a0 t / 4 + t * dv a0 t) = r0 * t ^ 23 := by
  have h := ev_congr t _ _ id0
  simp only [ev_lc, ev_mono, ev, ev_tD] at h
  push_cast at h
  linarith

theorem anz1 (t : ℝ) : ev a1 t + ev a2 t + t * (t * dv a1 t) = r1 * t ^ 23 := by
  have h := ev_congr t _ _ id1
  simp only [ev_lc, ev_mono, ev, ev_tD] at h
  push_cast at h
  linarith

theorem anz2 (t : ℝ) : ev a2 t - ev a0 t + t * (-(ev a2 t / 4) + t * dv a2 t) = r2 * t ^ 23 := by
  have h := ev_congr t _ _ id2
  simp only [ev_lc, ev_mono, ev, ev_tD] at h
  push_cast at h
  linarith

/-- `t₀ = 1/s₀ = 1/(3 (15/8)⁴)`. -/
def t0 : ℚ := 4096 / 151875

/-- The bound of `|Y_j|` on `[0, t₀]`. -/
def Yb : ℚ := 10039951 / 10000000

theorem Yb0 : evq (a0.map abs) t0 ≤ Yb := by decide +kernel
theorem Yb1 : evq (a1.map abs) t0 ≤ Yb := by decide +kernel
theorem Yb2 : evq (a2.map abs) t0 ≤ Yb := by decide +kernel

theorem abs_Y0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ t0) : |ev a0 t| ≤ Yb :=
  (abs_ev_le a0 h0 h1).trans (by exact_mod_cast Yb0)
theorem abs_Y1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ t0) : |ev a1 t| ≤ Yb :=
  (abs_ev_le a1 h0 h1).trans (by exact_mod_cast Yb1)
theorem abs_Y2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ t0) : |ev a2 t| ≤ Yb :=
  (abs_ev_le a2 h0 h1).trans (by exact_mod_cast Yb2)

/-- The residual is orthogonal to `(1, −1, 1)`. -/
theorem r_perp : r0 - r1 + r2 = 0 :=
  le_antisymm (by decide +kernel) (by decide +kernel)

/-- A bound of the length of the residual vector. -/
def B : ℚ := 2477814111020053

theorem r_sq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 ≤ B ^ 2 := by decide +kernel

end CWFlow.Hairclip.S1Ex.Tail

/-- info: 'CWFlow.Hairclip.S1Ex.Tail.anz0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.anz0
/-- info: 'CWFlow.Hairclip.S1Ex.Tail.abs_Y2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.abs_Y2
