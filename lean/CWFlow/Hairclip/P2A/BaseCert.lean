import CWFlow.Hairclip.P2.Assemble
import CWFlow.Hairclip.P2.Flow
import CWFlow.Hairclip.P2K.Plug
import CWFlow.Hairclip.P2K.Base
import CWFlow.Hairclip.P2B.Inst
import CWFlow.Hairclip.P2T.Link
import CWFlow.Hairclip.F3Ex.Main

/-!
# P2A 3: `BaseCert`, the single premise of the late phase (`P2NEW/CERTS_v3.md`, v3.2)

One family `D : ℕ → SlabData` (slabs `2 … 180`), one `∃`, for all certificates C0–C7. Every clause is a statement about explicit functions of real
variables (points `x`, times `τ`), about finitely many integrals of such functions, or an inequality between numbers. No clause mentions the flow or
quantifies over functions. In Lean the slab number is `i < 179` ↔ slab `i + 2`; the time `τ ∈ [tg i, tg (i+1)]`, `tg 0 = 0`; `s = sA - 2i + (2/dt) τ`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K

/-! ### Time -/

/-- Step of the time grid (the double `0.15`), and the start in slab 2. -/
def dt0 : ℝ := 5404319552844595 / 2 ^ 55
def sA : ℝ := 982986695892350 / 2 ^ 50

/-- The grid: `tg 0 = 0`, slab `i` ends at `tg (i+1)`. -/
def tg (i : ℕ) : ℝ := if i = 0 then 0 else (2 * (i : ℝ) - 1 - sA) * (dt0 / 2)
/-- Slab coordinate `s ∈ [-1, 1]`. -/
def sOf (i : ℕ) (τ : ℝ) : ℝ := 2 / dt0 * τ + (sA - 2 * i)

/-! ### The base as a function of `τ` -/

section
variable (D : ℕ → SlabData) (i : ℕ)

def bth (τ : ℝ) (j : ℕ) (x : ℝ) : ℝ := (D (i + 2)).th (sOf i τ) j x
def bthT (τ : ℝ) (j : ℕ) (x : ℝ) : ℝ := 2 / dt0 * (D (i + 2)).thT (sOf i τ) j x
def bl (τ : ℝ) : ℝ := (D (i + 2)).l (sOf i τ)
def blT (τ : ℝ) : ℝ := 2 / dt0 * deriv (D (i + 2)).l (sOf i τ)
def bc (τ : ℝ) : ℝ := (D (i + 2)).c (sOf i τ)
def blam (τ : ℝ) : ℝ := (D (i + 2)).lam (sOf i τ)
def blamT (τ : ℝ) : ℝ := 2 / dt0 * deriv (D (i + 2)).lam (sOf i τ)
def bthe (τ : ℝ) : ℝ := (D (i + 2)).the (sOf i τ)
def btheT (τ : ℝ) : ℝ := 2 / dt0 * deriv (D (i + 2)).the (sOf i τ)
end

/-! ### The numbers -/

/-- Box, rates, forcing bounds, jumps. -/
def nA0 : ℝ := 1.1e-12
def nA4 : ℝ := 1.4e-6
def nW : ℝ := 5e-5
def nde : ℝ := 3.5e-14
def nα : ℝ := 8 / 100
def nβ : ℝ := 5 / 100
def nΦ : ℝ := 4.12e-26
def nCc : ℝ := 4.8e10
def nΦ4 : ℝ := 7e-15
def nY0 : ℝ := 1.0302e-24
def nD0 : ℝ := 1e-27
def nD4 : ℝ := 2e-15

/-! ### C1, C3, C4: one slab -/

/-- `P2.Cert0` without the coercivity clause `ric` (which comes from C2). -/
structure Cert0N (C : P2.C0) (J : P2.Maj) (th thT : ℕ → ℝ → ℝ) (l lT c t p : ℝ) (ks U : ℕ → ℝ → ℝ) : Prop where
  zone : P2.Zone0 C (19 / 10 * l) (51 / 50 * l) l rW phW ph1W (P2.cz l) (P2.cz1 l) (P2.cz2 l) (P2.kOf th) (P2.hhOf (P2.wA rW l) J.κm ks)
  lam : P2.LamNum C l (P2.wA rW l) J.de t p
  s1 : wl2 (P2.wA rW) 0 (19 / 10 * l) (fun x => ∫ y in (0 : ℝ)..x, P2.rhoOf th thT c y) ≤ C.s1
  s2 : wl2 (P2.wA rW) 0 (19 / 10 * l) (fun x => phW x * ∫ y in (0 : ℝ)..x, P2.rhoOf th thT c y) ≤ C.s2
  hD : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), P2.Qf (P2.kOf th) x + x * (lT - c * l + P2.Qf (P2.kOf th) l) / l ≤ x * P2.Qf (P2.kOf th) l / l
  Nb : J.A0 ≤ C.Nb
  m : ∀ x ∈ Icc 0 (19 / 10 * l), U 1 x ≤ C.m
  iU : IntervalIntegrable (fun y => 2 * |th 2 y| * U 2 y + U 2 y ^ 2) volume 0 (19 / 10 * l)
  iU2 : IntervalIntegrable (fun y => U 2 y ^ 2) volume 0 (19 / 10 * l)
  rm : ∫ y in (0 : ℝ)..(19 / 10 * l), (2 * |th 2 y| * U 2 y + U 2 y ^ 2) ≤ C.rm
  f : wl2 (P2.wA rW) 0 (19 / 10 * l) (fun x => th 1 x * ∫ y in (0 : ℝ)..x, U 2 y ^ 2) ≤ C.f

/-- `P2.SlabCert` with the constants of the assembly inserted and without `ric`. -/
structure SlabCertN (C : P2.C0) (Q : P2.C4) (J : P2.Maj) (a b : ℝ) (th thT : ℝ → ℕ → ℝ → ℝ) (l lT c : ℝ → ℝ) : Prop where
  hC : C.Pos
  f0 : 0 ≤ C.f
  hQ : Q.Pos
  hJ : J.OK
  eK : C.K' = 10
  er0 : C.r0 = 3 / 50
  eK0 : C.K = 8
  eth0 : C.th0 = 1 / 20
  gk : C.gk ≤ 19 / 10
  m1 : C.m ≤ 1
  eA0 : J.A0 = nA0
  eA4 : J.A4 = nA4
  eW : J.W = nW
  ede : J.de = nde
  ar0 : ∃ y0 y1 q1, P2.Arith0 C nα nβ nΦ y0 y1 q1
  full : P2.FullNum C Q.kF Q.δF
  ar4 : P2.Arith4 Q (10 * C.gk) nα nCc nΦ4
  time : ∀ τ ∈ Icc a b, ∃ (ks U : ℕ → ℝ → ℝ) (t p : ℝ), P2.SupCert J rW phW (th τ) (l τ) ks U ∧
    Cert0N C J (th τ) (thT τ) (l τ) (lT τ) (c τ) t p ks U ∧ P2.Cert4 C Q J rW phW ph1W (th τ) (thT τ) (l τ) (lT τ) (c τ) U

/-! ### C7: the start -/

/-- The centre of the P1 end set as a function of `x`, `a = 2πλ/L`, in the orientation of the base. -/
def ctr (a : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  -((if j = 0 then a * x else if j = 1 then a else 0) + a ^ j * iteratedDeriv j Cert4Split.thbar96 (π + a * x))

/-- **C7.** `lam`, `l`, `th` = base at the start. The ball radii `e96` enter by their own norms. -/
structure SwitchCert (lam l : ℝ) (th : ℕ → ℝ → ℝ) : Prop where
  len : ∀ L ∈ Icc (Cert4Split.L96_lo_q : ℝ) (Cert4Split.L96_hi_q : ℝ), |L / (2 * lam) - l| ≤ nW * l
  n0 : ∀ L ∈ Icc (Cert4Split.L96_lo_q : ℝ) (Cert4Split.L96_hi_q : ℝ), ∃ c b : ℝ, c + b ≤ 1e-14 ∧
    wl2 (P2.wA rW) 0 (19 / 10 * l) (fun x => P2.cz l x * (ctr (2 * π * lam / L) 0 x - th 0 x)) ≤ c ∧
    (Cert4Split.e96 0 : ℝ) * wl2 (P2.wA rW) 0 (19 / 10 * l) (fun x => P2.cz l x) ≤ b
  n4 : ∀ L ∈ Icc (Cert4Split.L96_lo_q : ℝ) (Cert4Split.L96_hi_q : ℝ), ∃ c b : ℝ, c + b ≤ 1e-8 ∧
    wl2 (P2.om rW l) 0 (19 / 10 * l) (fun x => ctr (2 * π * lam / L) 4 x - th 4 x) ≤ c ∧
    (2 * π * lam / L) ^ 4 * (Cert4Split.e96 4 : ℝ) * wl2 (P2.om rW l) 0 (19 / 10 * l) (fun _ => 1) ≤ b

/-! ### C6: the hand-off -/

/-- The base arc of the hand-off: slab 180, `s = 1`; the weights are `w σᵃ`. -/
def bFin (D : ℕ → SlabData) (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) : P2T.Base := P2T.baseOf (D 180) U dg 377000

/-- The bounds of the weighted norms of `θ^{(a)} - θ̃^{(a)}`. -/
def nF : ℕ → ℝ
  | 0 => 1.1e-12
  | 1 => 4.14564e-11
  | 2 => 1.48725e-9
  | 3 => 4.96702e-8
  | _ => 1.5e-6
def lmaxF : ℝ := 6.49201905343e-5
def XmF : ℝ := 370100

/-! ### The certificate -/

/-- **C0–C7 for one family `D`.** -/
structure CertFor (D : ℕ → SlabData) (X : ℕ → ℝ) : Prop where
  /-- C0 -/
  tk0 : ∀ i < 179, (D (i + 2)).tk 0 = 0
  mesh : ∀ i < 179, ∀ s ∈ Icc (-1 : ℝ) 1, s ∈ SlabData.good (D (i + 2)) ∧ 19 / 10 * (D (i + 2)).l s ≤ X i ∧ X i ≤ 2 * (D (i + 2)).l s
  /-- C2 -/
  coer : CoerCert (fun i => (D i).k) (fun i => (D i).c) fun i s => 19 / 10 * (D i).l s
  /-- C1, C3, C4 -/
  slab : ∀ i < 179, ∃ (C : P2.C0) (Q : P2.C4) (J : P2.Maj), SlabCertN C Q J (tg i) (tg (i + 1)) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i)
  /-- C1 (6) -/
  joint : ∀ i, i + 1 < 179 → ∃ ε d0 d4 K0 K4 Ke, P2.JointCert rW (bth D i (tg (i + 1))) (bth D (i + 1) (tg (i + 1))) (bl D i (tg (i + 1)))
    (bl D (i + 1) (tg (i + 1))) nW ε nA0 nA4 (-π) d0 d4 K0 K4 Ke nD0 nD4
  jointX : ∀ i, i + 1 < 179 → 19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X i ∧
    19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X (i + 1)
  jointLam : ∀ i, i + 1 < 179 → |SlabData.pol (D (i + 3)).gc (-1) - SlabData.pol (D (i + 2)).gc 1| ≤ 1e-29
  /-- the far end: half turning of the base -/
  the : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |-π - bthe D i τ| ≤ nde
  /-- generous sizes (only for the bound of the bending energy in the second alternative) -/
  size : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), bl D i τ ≤ 371000 ∧ ∀ x ∈ Icc 0 (19 / 10 * bl D i τ), |bth D i τ 1 x| ≤ 9
  /-- C5 -/
  clock : ∑ i ∈ Finset.range 179, ∫ τ in tg i..tg (i + 1), blam D i τ ^ 4 ≤ 8.074e-6
  rate : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |bc D i τ + blamT D i τ / blam D i τ| ≤ 1e-19
  lamLow : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), 6.4e-5 ≤ blam D i τ
  /-- C7 -/
  start : SwitchCert (blam D 0 0) (bl D 0 0) (bth D 0 0)
  /-- C6 -/
  fin : ∃ (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) (X1 : ℝ) (q₀ : Fin 3 → ℝ) (R : ℝ) (Am : Matrix (Fin 3) (Fin 3) ℝ) (r δ η d0 d1 e wc we : ℝ → ℝ) (M MR : ℕ → ℝ → ℝ)
    (β X0 XL : ℝ) (cK cC cF : P2T.CylData),
    P2T.TipCert S1Ex.S1 Main.DF3.toSlowData (bFin D U dg) q₀ R Am r δ η d0 d1 e wc we M ∧
    P2T.RayCert S1Ex.S1 (bFin D U dg) q₀ R r δ β X0 XL X1 MR (P2T.Wg rW 3) (nF 3) ∧ P2T.CylCert S1Ex.S1 (bFin D U dg) q₀ R X0 X1 cK cC cF ∧
    P2T.NormNum (bFin D U dg) (P2T.Wg rW) nF cK cC cF ∧ XmF ≤ cF.b ∧ lmaxF * (q₀ 1 + R) ≤ 6.75e-5 ∧ X1 ≤ (1 - nW) * (D 180).l 1
  finL : 377000 ≤ 51 / 50 * (D 180).l 1 ∧ (1 + nW) * (D 180).l 1 ≤ XmF
  finLam : (D 180).lam 1 * (1 + 1e-9) ≤ lmaxF
  finWt : ∃ κ1 κ2 κ3 : ℝ, 0 ≤ κ1 ∧ 0 ≤ κ2 ∧ 0 ≤ κ3 ∧ P2.WtN 1.61 2.29 5.4 κ1 κ2 κ3 phW ((D 180).l 1)

/-- **The single premise of the late phase.** -/
def BaseCert : Prop := ∃ (D : ℕ → SlabData) (X : ℕ → ℝ), CertFor D X

/-! ### Elementary facts about the grid -/

theorem dt0_pos : 0 < dt0 := by unfold dt0; positivity
theorem tg_zero : tg 0 = 0 := if_pos rfl
theorem tg_succ (i : ℕ) : tg (i + 1) = (2 * (i : ℝ) + 1 - sA) * (dt0 / 2) := by
  unfold tg; rw [if_neg (Nat.succ_ne_zero i)]; push_cast; ring
theorem sA_lt : sA < 1 := by unfold sA; norm_num
theorem sA_gt : 0 < sA := by unfold sA; norm_num
theorem tg_lt (i : ℕ) : tg i < tg (i + 1) := by
  have h := dt0_pos
  have h1 := sA_lt
  rw [tg_succ]
  rcases i with _ | i
  · rw [tg_zero]; push_cast; exact mul_pos (by linarith) (by linarith)
  · rw [tg_succ]; push_cast; exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
theorem tg_mono {i j : ℕ} (h : i ≤ j) : tg i ≤ tg j := monotone_nat_of_le_succ (fun i => (tg_lt i).le) h
theorem tg_nonneg (i : ℕ) : 0 ≤ tg i := tg_zero ▸ tg_mono (Nat.zero_le i)
theorem tg_last : tg 179 ≤ 27 := by rw [show (179 : ℕ) = 178 + 1 by norm_num, tg_succ]; unfold sA dt0; norm_num

theorem sOf_end (i : ℕ) : sOf i (tg (i + 1)) = 1 := by
  have h := dt0_pos.ne'
  rw [tg_succ]; unfold sOf; field_simp; ring
theorem sOf_start (i : ℕ) : sOf (i + 1) (tg (i + 1)) = -1 := by
  have h := dt0_pos.ne'
  rw [tg_succ]; unfold sOf; push_cast; field_simp; ring
theorem sOf_mono (i : ℕ) : Monotone (sOf i) := fun x y h => by
  have := mul_le_mul_of_nonneg_left h (div_pos two_pos dt0_pos).le
  unfold sOf; linarith
theorem sOf_mem {i : ℕ} {τ : ℝ} (h : τ ∈ Icc (tg i) (tg (i + 1))) : sOf i τ ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨le_trans ?_ (sOf_mono i h.1), (sOf_mono i h.2).trans (sOf_end i).le⟩
  rcases i with _ | i
  · rw [tg_zero]; unfold sOf; push_cast; linarith [sA_gt]
  · exact (sOf_start i).ge

/-- **The base on one slab is a `P2.BaseSlab`** (`P2B`). -/
theorem slabB {D : ℕ → SlabData} {X : ℕ → ℝ} (H : CertFor D X) {i : ℕ} (hi : i < 179) :
    P2.BaseSlab (tg i) (tg (i + 1)) (X i) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i) (blam D i) (blamT D i) (bthe D i) (btheT D i) :=
  (SlabData.treg (D := D (i + 2)) (q := 2 / dt0) (r := sA - 2 * i) (H.tk0 i hi) (fun _ hτ => (H.mesh i hi _ (sOf_mem hτ)).1)
    (fun _ hτ => (H.mesh i hi _ (sOf_mem hτ)).2.1) fun _ hτ => (H.mesh i hi _ (sOf_mem hτ)).2.2).baseSlab

/-- **The certificate of the slab in the form of `P2`**: the coercivity clause from C2. -/
theorem slabCert_of {D : ℕ → SlabData} (hC : CoerCert (fun i => (D i).k) (fun i => (D i).c) fun i s => 19 / 10 * (D i).l s) {i : ℕ} (hi : i < 179) {C : P2.C0}
    {Q : P2.C4} {J : P2.Maj} (H : SlabCertN C Q J (tg i) (tg (i + 1)) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i)) :
    P2.SlabCert C Q J nA0 nA4 nW nde nα nβ nΦ nCc nΦ4 10 rW phW ph1W (tg i) (tg (i + 1)) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i) where
  hC := H.hC
  f0 := H.f0
  hD := H.hQ
  hJ := H.hJ
  eK := H.eK
  eA0 := H.eA0
  eA4 := H.eA4
  eW := H.eW
  ede := H.ede
  ar0 := H.ar0
  full := H.full
  ar4 := H.ar4
  time τ hτ := by
    obtain ⟨ks, U, t, p, h1, h2, h3⟩ := H.time τ hτ
    have hs := sOf_mem hτ
    obtain ⟨-, M, dM, hr⟩ := ric_of_cert hC (i := i + 2) (by omega) (by omega) hs.1 hs.2
    refine ⟨ks, U, t, p, h1, ⟨⟨thW, M, dM, ?_, fun x _ => ?_⟩, h2.zone, h2.lam, h2.s1, h2.s2, h2.hD, h2.Nb, h2.m, h2.iU, h2.iU2, h2.rm, h2.f⟩, h3⟩
    · rw [H.er0, H.eK0]; exact hr
    · rw [H.eth0]; exact thW_ge x

end CWFlow.Hairclip.P2A
