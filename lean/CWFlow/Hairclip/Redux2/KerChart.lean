import CWFlow.Hairclip.Redux2.KerSys

/-!
# REDUX2: the Lemma U kernel bounds on compact boxes

The premises `PwLe (kK cs Y) InnerDom c`, `PwLe (kKO cs Y) OuterDom c`, `PwLe kCeta ..`, `PwLe kCxi ..`, `PwLe (kGamThetaPhi m) WtDom c`,
`PwLe kKapXi ..`, `PwLe kKap2Xi ..`, `PwLe kGam1Theta ..` are stated with `iteratedDeriv` of explicit functions on unbounded sets.
Here each follows from one inequality for elementary expressions on a compact box
(`u = e^{−4w} ∈ [0,1]`, `c = e^{−v} ∈ [0,1]`; for the weights the two charts `q = e^{4σ} ∈ [0, 1/16]` and `r = e^{−σ} ∈ [0, 2]`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU CWFlow.Hairclip.Step3.LemmaU.NumUHair

/-! ### Kernel expressions -/

/-- `rem_m` from the cutoff values and `P, Q, R, F`. -/
def remV (m : ℕ) (a b c d P Q R F : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * sqk l a b c d * rk (m - l) P Q R F

def rhoV (a b c d P Q R F : ℝ) : ℝ := (sqk 2 a b c d + 2 * (r1 P Q R F - 4) * sqk 1 a b c d) / 2

def kerV (cs : UComps) (Y a b c d P Q R F : ℝ) : ℝ :=
  (cs.map fun mc => mc.2 * |remV mc.1 a b c d P Q R F|).sum + Y * |rhoV a b c d P Q R F|

/-- `L h h' + h'² + h h''`. -/
def cxV (a b c P Q R F : ℝ) : ℝ := (r1 P Q R F - 4) * a * b + b ^ 2 + a * c

theorem map_sum_congr (cs : UComps) (F G : ℕ → ℝ) (h : ∀ mc ∈ cs, F mc.1 = G mc.1) :
    (cs.map fun mc => mc.2 * |F mc.1|).sum = (cs.map fun mc => mc.2 * |G mc.1|).sum := by
  congr 1
  exact List.map_congr_left fun mc hmc => by rw [h mc hmc]

/-! ### Inner kernels -/

/-- `y`-independent chart of the inner ramp, `t = (s − ln 28)/ln 2`. -/
def iA (t : ℝ) : ℝ := Real.exp (-(4 * ((t - 1) * Real.log 2 + 3 / 10)))
def iB (t : ℝ) : ℝ := Real.exp (4 * ((t - 1) * Real.log 2 - ell1 - 3 / 10))
def iE (t : ℝ) : ℝ := Real.exp (-(4 * (Real.log 28 + t * Real.log 2)))
def iF (t : ℝ) : ℝ := Kb * Real.exp (-(Real.log 28 + t * Real.log 2))
def iP (t u : ℝ) : ℝ := iA t / (iA t + u + iB t * u ^ 2)
def iQ (t u : ℝ) : ℝ := iB t * u ^ 2 / (iA t + u + iB t * u ^ 2)
def iR (t g : ℝ) : ℝ := g * iE t / (1 + g * iE t)

/-- The premise: a bound on `[0,1]² × [3·10⁵, 6.4·10⁵]`. -/
def InnerTab (cs : UComps) (Y c : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (300000 : ℝ) 640000,
    kerV cs Y (uS t) (uS1 t / Real.log 2) (uS2 t / Real.log 2 ^ 2) (uS3 t / Real.log 2 ^ 3) (iP t u) (iQ t u) (iR t g) (iF t) ≤ c

def CetaTab (c : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (300000 : ℝ) 640000,
    |cxV (uS t) (uS1 t / Real.log 2) (uS2 t / Real.log 2 ^ 2) (iP t u) (iQ t u) (iR t g) (iF t)| ≤ c

theorem log56' : Real.log 56 = Real.log 28 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem frac_scale {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    A / u / (A / u + 1 + B * u) = A / (A + u + B * u ^ 2) ∧ B * u / (A / u + 1 + B * u) = B * u ^ 2 / (A + u + B * u ^ 2) := by
  have h1 : A / u + 1 + B * u ≠ 0 := by positivity
  have h2 : A + u + B * u ^ 2 ≠ 0 := by positivity
  constructor
  · rw [div_eq_div_iff h1 h2]; field_simp
  · rw [div_eq_div_iff h1 h2]; field_simp

theorem inner_vals {w s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) (hw : 0 ≤ w) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, (s - Real.log 28) / Real.log 2 = t ∧
      wP (Real.log 56 + w) s = iP t u ∧ wQ (Real.log 56 + w) s = iQ t u ∧ (∀ g, wR g s = iR t g) ∧ wF s = iF t := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h56 := log56'
  refine ⟨(s - Real.log 28) / Real.log 2, ⟨div_nonneg (by linarith [hs.1]) l2.le, (div_le_one l2).2 (by linarith [hs.2])⟩,
    Real.exp (-(4 * w)), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, rfl, ?_⟩
  set t := (s - Real.log 28) / Real.log 2 with ht
  have hst : s = Real.log 28 + t * Real.log 2 := by rw [ht]; field_simp; ring
  have eA : wA (Real.log 56 + w) s = iA t / Real.exp (-(4 * w)) := by
    unfold wA iA; rw [← Real.exp_sub]; congr 1; rw [hst, h56]; ring
  have eB : wB (Real.log 56 + w) s = iB t * Real.exp (-(4 * w)) := by
    unfold wB iB; rw [← Real.exp_add]; congr 1; rw [hst, h56]; ring
  have := frac_scale (A := iA t) (B := iB t) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos (-(4 * w)))
  refine ⟨?_, ?_, fun g => ?_, ?_⟩
  · unfold wP iP; rw [eA, eB]; exact this.1
  · unfold wQ iQ; rw [eA, eB]; exact this.2
  · unfold wR iR iE; rw [← hst]
  · unfold wF iF; rw [← hst]

theorem ThPhiIn_eq (w g : ℝ) : ThPhiIn w g = fun s => WU (s - (Real.log 56 + w)) * (1 + g * Real.exp (-(4 * s))) * phiU s := by
  funext s; unfold ThPhiIn DUg; rw [sub_sub]

theorem etaP_cut : CutJ etaP (fun s => uS1 ((s - Real.log 28) / Real.log 2) / Real.log 2)
    (fun s => uS2 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 2) (fun s => uS3 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 3) :=
  cutJ_step (Real.log 28) (Real.log 2)

theorem wts_ne (a : ℝ) {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    WU (s - a) * (1 + g * Real.exp (-(4 * s))) * phiU s ≠ 0 ∧ WU (s - a) * (1 + g * Real.exp (-(4 * s))) ≠ 0 := by
  have h1 : 0 < WU (s - a) := by unfold WU; positivity
  have h2 : 0 < 1 + g * Real.exp (-(4 * s)) := by positivity
  have h3 : 0 < phiU s := Real.exp_pos _
  exact ⟨by positivity, by positivity⟩

theorem xi_ratio {f P Q R F : ℝ → ℝ} (h : LSys f P Q R F) {s : ℝ} (h0 : f s ≠ 0) :
    deriv (fun s => Real.exp (-(4 * s)) * f s) s / (Real.exp (-(4 * s)) * f s) = r1 (P s) (Q s) (R s) (F s) - 4 := by
  rw [(h.xi s).1, mul_div_cancel_left₀ _ (mul_ne_zero (Real.exp_ne_zero _) h0)]

theorem kerK_eq (cs : UComps) (hcs : ∀ mc ∈ cs, mc.1 ≤ 3) (Y w : ℝ) {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    kerK cs Y w g s = kerV cs Y (etaP s) (uS1 ((s - Real.log 28) / Real.log 2) / Real.log 2)
      (uS2 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 2) (uS3 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 3)
      (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR g s) (wF s) := by
  have H := (lsys_W (Real.log 56 + w) hg).1
  have h0 := (wts_ne (Real.log 56 + w) hg s).1
  have H' := H
  rw [← ThPhiIn_eq] at H'
  have h0' : ThPhiIn w g s ≠ 0 := by rw [ThPhiIn_eq]; exact h0
  have e1 : ∀ m ≤ 3, remIn m w g s = remV m (etaP s) (uS1 ((s - Real.log 28) / Real.log 2) / Real.log 2)
      (uS2 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 2) (uS3 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 3)
      (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR g s) (wF s) := fun m hm => by
    unfold remIn remV
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Icc.1 hl
    rw [show RPIn (m - l) w g s = _ from H'.ratio (by omega) h0',
      show iteratedDeriv l etaSqP s = _ from etaP_cut.sq (by omega) s]
  have e2 : LIn w g s = r1 (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR g s) (wF s) - 4 := by
    unfold LIn XiIn; rw [ThPhiIn_eq]; exact xi_ratio H h0
  have e3 : rhoIn w g s = rhoV (etaP s) (uS1 ((s - Real.log 28) / Real.log 2) / Real.log 2)
      (uS2 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 2) (uS3 ((s - Real.log 28) / Real.log 2) / Real.log 2 ^ 3)
      (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR g s) (wF s) := by
    unfold rhoIn rhoV
    rw [e2, show iteratedDeriv 2 etaSqP s = _ from etaP_cut.sq (by norm_num) s, ← iteratedDeriv_one,
      show iteratedDeriv 1 etaSqP s = _ from etaP_cut.sq (by norm_num) s]
  unfold kerK kerV
  rw [e3]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun mc hmc => by simp only [e1 _ (hcs mc hmc)])

theorem kK_of_tab {cs : UComps} {Y c : ℝ} (hcs : ∀ mc ∈ cs, mc.1 ≤ 3) (h : InnerTab cs Y c) : PwLe (kK cs Y) InnerDom c := by
  rintro ⟨s, w, g⟩ ⟨hs, hw, hg⟩
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg.1
  obtain ⟨t, ht, u, hu, e, eP, eQ, eR, eF⟩ := inner_vals (w := w) hs hw
  have := h t ht u hu g hg
  change kerK cs Y w g s ≤ c
  rw [kerK_eq cs hcs Y w hg0 s, eP, eQ, eR, eF, e, show etaP s = uS t from by unfold etaP; rw [e]]
  exact this

theorem kCeta_of_tab {c : ℝ} (h : CetaTab c) : PwLe kCeta InnerDom c := by
  rintro ⟨s, w, g⟩ ⟨hs, hw, hg⟩
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg.1
  obtain ⟨t, ht, u, hu, e, eP, eQ, eR, eF⟩ := inner_vals (w := w) hs hw
  have := h t ht u hu g hg
  have H := (lsys_W (Real.log 56 + w) hg0).1
  have h0 := (wts_ne (Real.log 56 + w) hg0 s).1
  change |cetaIn w g s| ≤ c
  have e2 : LIn w g s = r1 (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR g s) (wF s) - 4 := by
    unfold LIn XiIn; rw [ThPhiIn_eq]; exact xi_ratio H h0
  unfold cetaIn
  rw [(etaP_cut.iter2 s).1, (etaP_cut.iter2 s).2, e2, eP, eQ, eR, eF, e, show etaP s = uS t from by unfold etaP; rw [e]]
  exact this

/-! ### Outer kernels -/

def oA (t : ℝ) : ℝ := Real.exp (-(4 * (t * ell1 + 3 / 10)))
def oB (t : ℝ) : ℝ := Real.exp (4 * ((t - 1) * ell1 - 3 / 10))
def oE (t : ℝ) : ℝ := Real.exp (-(4 * (Real.log 253 + t * ell1)))
def oF (t : ℝ) : ℝ := Kb * Real.exp (-(Real.log 253 + t * ell1))
def oP (t u : ℝ) : ℝ := oA t * u ^ 2 / (oB t + u + oA t * u ^ 2)
def oQ (t u : ℝ) : ℝ := oB t / (oB t + u + oA t * u ^ 2)
def oR (t g c : ℝ) : ℝ := g * (oE t * c ^ 4) / (1 + g * (oE t * c ^ 4))
def oD (t : ℝ) : ℝ := Real.exp (-(4 * (t * ell1)))

def OuterTab (cs : UComps) (Y C : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (300000 : ℝ) 600000, ∀ c ∈ Icc (0 : ℝ) 1,
    oD t * kerV cs Y (1 - uS t) (-(uS1 t / ell1)) (-(uS2 t / ell1 ^ 2)) (-(uS3 t / ell1 ^ 3)) (oP t u) (oQ t u) (oR t g c) (oF t * c) ≤ C

def CxiTab (C : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (300000 : ℝ) 600000, ∀ c ∈ Icc (0 : ℝ) 1,
    oD t * |cxV (1 - uS t) (-(uS1 t / ell1)) (-(uS2 t / ell1 ^ 2)) (oP t u) (oQ t u) (oR t g c) (oF t * c)| ≤ C

theorem ell1_pos' : 0 < ell1 := Real.log_pos (by norm_num)

theorem outer_vals {w v s : ℝ} (hs : s - Real.log 253 - v ∈ Icc 0 ell1) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc (0 : ℝ) 1, (s - Real.log 253 - v) / ell1 = t ∧
      wP (Real.log 253 + v - w) s = oP t u ∧ wQ (Real.log 253 + v - w) s = oQ t u ∧ (∀ g, wR g s = oR t g c) ∧ wF s = oF t * c ∧
      decO v s = oD t := by
  have l2 := ell1_pos'
  refine ⟨(s - Real.log 253 - v) / ell1, ⟨div_nonneg hs.1 l2.le, (div_le_one l2).2 hs.2⟩,
    Real.exp (-(4 * w)), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩,
    Real.exp (-v), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, rfl, ?_⟩
  set t := (s - Real.log 253 - v) / ell1 with ht
  have hst : s = Real.log 253 + v + t * ell1 := by rw [ht]; field_simp; ring
  have eA : wA (Real.log 253 + v - w) s = oA t * Real.exp (-(4 * w)) := by
    unfold wA oA; rw [← Real.exp_add]; congr 1; rw [hst]; ring
  have eB : wB (Real.log 253 + v - w) s = oB t / Real.exp (-(4 * w)) := by
    unfold wB oB; rw [← Real.exp_sub]; congr 1; rw [hst]; ring
  have := frac_scale (A := oB t) (B := oA t) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos (-(4 * w)))
  have cc : wA (Real.log 253 + v - w) s + 1 + wB (Real.log 253 + v - w) s
      = oB t / Real.exp (-(4 * w)) + 1 + oA t * Real.exp (-(4 * w)) := by rw [eA, eB]; ring
  have e4 : Real.exp (-(4 * s)) = oE t * Real.exp (-v) ^ 4 := by
    unfold oE; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [hst]; push_cast; ring
  refine ⟨?_, ?_, fun g => ?_, ?_, ?_⟩
  · unfold wP oP; rw [cc, eA]; exact this.2
  · unfold wQ oQ; rw [cc, eB]; exact this.1
  · unfold wR oR; rw [e4]
  · unfold wF oF; rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hst]; ring
  · unfold decO oD; congr 1; rw [hst]; ring

theorem ThPhiOut_eq (w g v : ℝ) :
    ThPhiOut w g v = fun s => WU (s - (Real.log 253 + v - w)) * (1 + g * Real.exp (-(4 * s))) * phiU s := by
  funext s; unfold ThPhiOut DUg; congr 3; ring

theorem chiO_cut (v : ℝ) : CutJ (chiO v) (fun s => -(uS1 ((s - Real.log 253 - v) / ell1) / ell1))
    (fun s => -(uS2 ((s - Real.log 253 - v) / ell1) / ell1 ^ 2)) (fun s => -(uS3 ((s - Real.log 253 - v) / ell1) / ell1 ^ 3)) := by
  have := (cutJ_step (Real.log 253 + v) ell1).oneSub
  simp only [← sub_sub] at this
  exact this

theorem kerKO_eq (cs : UComps) (hcs : ∀ mc ∈ cs, mc.1 ≤ 3) (Y w v : ℝ) {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    kerKO cs Y w g v s = decO v s * kerV cs Y (chiO v s) (-(uS1 ((s - Real.log 253 - v) / ell1) / ell1))
      (-(uS2 ((s - Real.log 253 - v) / ell1) / ell1 ^ 2)) (-(uS3 ((s - Real.log 253 - v) / ell1) / ell1 ^ 3))
      (wP (Real.log 253 + v - w) s) (wQ (Real.log 253 + v - w) s) (wR g s) (wF s) := by
  have H := (lsys_W (Real.log 253 + v - w) hg).1
  have h0 := (wts_ne (Real.log 253 + v - w) hg s).1
  have H' := H
  rw [← ThPhiOut_eq] at H'
  have h0' : ThPhiOut w g v s ≠ 0 := by rw [ThPhiOut_eq]; exact h0
  have e1 : ∀ m ≤ 3, remOut m w g v s = remV m (chiO v s) (-(uS1 ((s - Real.log 253 - v) / ell1) / ell1))
      (-(uS2 ((s - Real.log 253 - v) / ell1) / ell1 ^ 2)) (-(uS3 ((s - Real.log 253 - v) / ell1) / ell1 ^ 3))
      (wP (Real.log 253 + v - w) s) (wQ (Real.log 253 + v - w) s) (wR g s) (wF s) := fun m hm => by
    unfold remOut remV
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Icc.1 hl
    rw [show RPOut (m - l) w g v s = _ from H'.ratio (by omega) h0',
      show iteratedDeriv l (chiSqO v) s = _ from (chiO_cut v).sq (by omega) s]
  have e2 : LOut w g v s = r1 (wP (Real.log 253 + v - w) s) (wQ (Real.log 253 + v - w) s) (wR g s) (wF s) - 4 := by
    unfold LOut XiOut; rw [ThPhiOut_eq]; exact xi_ratio H h0
  have e3 : rhoOut w g v s = rhoV (chiO v s) (-(uS1 ((s - Real.log 253 - v) / ell1) / ell1))
      (-(uS2 ((s - Real.log 253 - v) / ell1) / ell1 ^ 2)) (-(uS3 ((s - Real.log 253 - v) / ell1) / ell1 ^ 3))
      (wP (Real.log 253 + v - w) s) (wQ (Real.log 253 + v - w) s) (wR g s) (wF s) := by
    unfold rhoOut rhoV
    rw [e2, show iteratedDeriv 2 (chiSqO v) s = _ from (chiO_cut v).sq (by norm_num) s, ← iteratedDeriv_one,
      show iteratedDeriv 1 (chiSqO v) s = _ from (chiO_cut v).sq (by norm_num) s]
  unfold kerKO kerV
  rw [e3]
  congr 2
  exact congrArg List.sum (List.map_congr_left fun mc hmc => by simp only [e1 _ (hcs mc hmc)])

theorem kKO_of_tab {cs : UComps} {Y C : ℝ} (hcs : ∀ mc ∈ cs, mc.1 ≤ 3) (h : OuterTab cs Y C) : PwLe (kKO cs Y) OuterDom C := by
  rintro ⟨s, w, g, v⟩ ⟨hs, hw, hg, hv⟩
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg.1
  obtain ⟨t, ht, u, hu, c, hc, e, eP, eQ, eR, eF, eD⟩ := outer_vals (w := w) hs hw hv
  have := h t ht u hu g hg c hc
  change kerKO cs Y w g v s ≤ C
  rw [kerKO_eq cs hcs Y w v hg0 s, eP, eQ, eR, eF, eD, e, show chiO v s = 1 - uS t from by unfold chiO; rw [e]]
  exact this

theorem kCxi_of_tab {C : ℝ} (h : CxiTab C) : PwLe kCxi OuterDom C := by
  rintro ⟨s, w, g, v⟩ ⟨hs, hw, hg, hv⟩
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg.1
  obtain ⟨t, ht, u, hu, c, hc, e, eP, eQ, eR, eF, eD⟩ := outer_vals (w := w) hs hw hv
  have := h t ht u hu g hg c hc
  have H := (lsys_W (Real.log 253 + v - w) hg0).1
  have h0 := (wts_ne (Real.log 253 + v - w) hg0 s).1
  have e2 : LOut w g v s = r1 (wP (Real.log 253 + v - w) s) (wQ (Real.log 253 + v - w) s) (wR g s) (wF s) - 4 := by
    unfold LOut XiOut; rw [ThPhiOut_eq]; exact xi_ratio H h0
  have eX : cxiOut w g v s = cxV (1 - uS t) (-(uS1 t / ell1)) (-(uS2 t / ell1 ^ 2)) (oP t u) (oQ t u) (oR t g c) (oF t * c) := by
    unfold cxiOut
    rw [((chiO_cut v).iter2 s).1, ((chiO_cut v).iter2 s).2, e2, eP, eQ, eR, eF, e, show chiO v s = 1 - uS t from by unfold chiO; rw [e]]
    rfl
  unfold kCxi
  show decO v s * |cxiOut w g v s| ≤ C
  rw [eX, eD]
  exact this

/-! ### The weight constants on `WtDom` -/

def EE : ℝ := Real.exp (-(6 / 5))
def BB : ℝ := Real.exp (-(4 * ell1) - 6 / 5)

/-- `V(P, Q, R, F) ≤ c` on the two charts of `{s ≥ ln 28, s_ρ ≥ ln 56}`. -/
def WtTab (V : ℝ → ℝ → ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ q ∈ Icc (0 : ℝ) (1 / 16), ∀ e ∈ Icc (0 : ℝ) (1 / 28),
    V (EE / (EE + q + BB * q ^ 2)) (BB * q ^ 2 / (EE + q + BB * q ^ 2)) (gU * e ^ 4 / (1 + gU * e ^ 4)) (Kb * e) ≤ c) ∧
  ∀ r ∈ Icc (0 : ℝ) 2, ∀ m ∈ Icc (0 : ℝ) 1,
    V (EE * r ^ 8 / (BB + r ^ 4 + EE * r ^ 8)) (BB / (BB + r ^ 4 + EE * r ^ 8)) (gU * (m * r / 56) ^ 4 / (1 + gU * (m * r / 56) ^ 4))
      (Kb * (m * r / 56)) ≤ c

theorem wt_of_tab {V : ℝ → ℝ → ℝ → ℝ → ℝ} {c : ℝ} (h : WtTab V c) {s a : ℝ} (hs : Real.log 28 ≤ s) (ha : Real.log 56 ≤ a) :
    V (wP a s) (wQ a s) (wR gU s) (wF s) ≤ c := by
  have e4 : Real.exp (-(4 * s)) = Real.exp (-s) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR : wR gU s = gU * Real.exp (-s) ^ 4 / (1 + gU * Real.exp (-s) ^ 4) := by unfold wR; rw [e4]
  have hF : wF s = Kb * Real.exp (-s) := rfl
  rcases le_total (Real.exp (4 * (s - a))) (1 / 16) with hq | hq
  · have he : Real.exp (-s) ≤ 1 / 28 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) ((Real.log_le_iff_le_exp (by norm_num)).1 hs)
    have eA : wA a s = EE / Real.exp (4 * (s - a)) := by unfold wA EE; rw [← Real.exp_sub]; congr 1; ring
    have eB : wB a s = BB * Real.exp (4 * (s - a)) := by unfold wB BB; rw [← Real.exp_add]; congr 1; ring
    have := frac_scale (A := EE) (B := BB) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos (4 * (s - a)))
    have h1 := h.1 _ ⟨(Real.exp_pos _).le, hq⟩ _ ⟨(Real.exp_pos _).le, he⟩
    have p1 : wP a s = EE / (EE + Real.exp (4 * (s - a)) + BB * Real.exp (4 * (s - a)) ^ 2) := by unfold wP; rw [eA, eB]; exact this.1
    have p2 : wQ a s = BB * Real.exp (4 * (s - a)) ^ 2 / (EE + Real.exp (4 * (s - a)) + BB * Real.exp (4 * (s - a)) ^ 2) := by
      unfold wQ; rw [eA, eB]; exact this.2
    rw [hR, hF, p1, p2]
    exact h1
  · set r := Real.exp (a - s) with hr
    have r0 : 0 < r := Real.exp_pos _
    have r4 : r ^ 4 * Real.exp (4 * (s - a)) = 1 := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
    have r4p : 0 < r ^ 4 := by positivity
    have r2 : r ≤ 2 := by
      by_contra hc
      push Not at hc
      have : (2 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
      nlinarith
    have ea : Real.exp a ≥ 56 := (Real.log_le_iff_le_exp (by norm_num)).1 ha
    have hm : Real.exp (-s) = 56 * Real.exp (-a) * r / 56 := by
      rw [hr, mul_assoc, ← Real.exp_add]; rw [show -a + (a - s) = -s by ring]; ring
    have m1 : 56 * Real.exp (-a) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).2 ea
    have eA : wA a s = EE * r ^ 4 := by
      unfold wA EE; rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have eB : wB a s = BB / r ^ 4 := by
      unfold wB BB; rw [hr, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    have := frac_scale (A := BB) (B := EE) (Real.exp_pos _) (Real.exp_pos _) r4p
    have cc : wA a s + 1 + wB a s = BB / r ^ 4 + 1 + EE * r ^ 4 := by rw [eA, eB]; ring
    have e8 : (r ^ 4) ^ 2 = r ^ 8 := by ring
    rw [e8] at this
    have h1 := h.2 r ⟨r0.le, r2⟩ _ ⟨by positivity, m1⟩
    have p1 : wP a s = EE * r ^ 8 / (BB + r ^ 4 + EE * r ^ 8) := by unfold wP; rw [cc, eA]; exact this.2
    have p2 : wQ a s = BB / (BB + r ^ 4 + EE * r ^ 8) := by unfold wQ; rw [cc, eB]; exact this.1
    rw [hR, hF, hm, p1, p2]
    exact h1

theorem kGamThetaPhi_of_tab {m : ℕ} (hm : m ≤ 3) {c : ℝ} (h : WtTab (fun P Q R F => |rk m P Q R F|) c) :
    PwLe (kGamThetaPhi m) WtDom c := by
  rintro ⟨s, a⟩ ⟨hs, ha⟩
  have g0 : (0 : ℝ) ≤ gU := by unfold gU; norm_num
  have := wt_of_tab h hs ha
  change |iteratedDeriv m (ThetaPhiW a) s / ThetaPhiW a s| ≤ c
  rw [show iteratedDeriv m (ThetaPhiW a) s / ThetaPhiW a s = _ from ((lsys_W a g0).1).ratio hm (wts_ne a g0 s).1]
  exact this

theorem kGam1Theta_of_tab {c : ℝ} (h : WtTab (fun P Q R _ => |r1 P Q R 0|) c) : PwLe kGam1Theta WtDom c := by
  rintro ⟨s, a⟩ ⟨hs, ha⟩
  have g0 : (0 : ℝ) ≤ gU := by unfold gU; norm_num
  have := wt_of_tab h hs ha
  change |deriv (ThetaW a) s / ThetaW a s| ≤ c
  rw [← iteratedDeriv_one, show iteratedDeriv 1 (ThetaW a) s / ThetaW a s = _ from ((lsys_W a g0).2).ratio (by norm_num) (wts_ne a g0 s).2]
  exact this

theorem kKapXi_of_tab {c : ℝ} (h : WtTab (fun P Q R F => |r1 P Q R F - 4|) c) : PwLe kKapXi WtDom c := by
  rintro ⟨s, a⟩ ⟨hs, ha⟩
  have g0 : (0 : ℝ) ≤ gU := by unfold gU; norm_num
  have := wt_of_tab h hs ha
  change |deriv (XiW a) s / XiW a s| ≤ c
  rw [show deriv (XiW a) s / XiW a s = _ from xi_ratio (lsys_W a g0).1 (wts_ne a g0 s).1]
  exact this

theorem kKap2Xi_of_tab {c : ℝ} (h : WtTab (fun P Q R F => max 0 (r2 P Q R F - 8 * r1 P Q R F + 16)) c) : PwLe kKap2Xi WtDom c := by
  rintro ⟨s, a⟩ ⟨hs, ha⟩
  have g0 : (0 : ℝ) ≤ gU := by unfold gU; norm_num
  have := wt_of_tab h hs ha
  change max 0 (iteratedDeriv 2 (XiW a) s / XiW a s) ≤ c
  have q : iteratedDeriv 2 (XiW a) s / XiW a s = r2 (wP a s) (wQ a s) (wR gU s) (wF s) - 8 * r1 (wP a s) (wQ a s) (wR gU s) (wF s) + 16 := by
    rw [show iteratedDeriv 2 (XiW a) s = _ from ((lsys_W a g0).1.xi s).2]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (Real.exp_ne_zero _) (wts_ne a g0 s).1)
  rw [q]
  exact this

/-- info: 'CWFlow.Hairclip.Redux2.kKO_of_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kKO_of_tab
/-- info: 'CWFlow.Hairclip.Redux2.kKap2Xi_of_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kKap2Xi_of_tab
end CWFlow.Hairclip.Redux2
