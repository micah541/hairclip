
theorem D_abs (y : ℝ) (hy : |y| ≤ 1 / 4) : |y ^ NN * evalP Dl y| ≤ (Dt : ℝ) := by
  have h1 : |y| ^ NN ≤ (1 / 4 : ℝ) ^ NN := pow_le_pow_left₀ (abs_nonneg _) hy NN
  have h2 : |evalP Dl y| ≤ ((evalQ (Dl.map abs) (1 / 4) : ℚ) : ℝ) :=
    abs_evalP_le Dl y (1 / 4) (by exact_mod_cast hy)
  have h3 : (0 : ℝ) ≤ ((evalQ (Dl.map abs) (1 / 4) : ℚ) : ℝ) := (abs_nonneg _).trans h2
  have h4 : (((1 / 4 : ℚ) ^ NN * evalQ (Dl.map abs) (1 / 4) : ℚ) : ℝ) ≤ (Dt : ℝ) := by exact_mod_cast Dt_bound
  rw [abs_mul, abs_pow]
  calc |y| ^ NN * |evalP Dl y| ≤ (1 / 4 : ℝ) ^ NN * ((evalQ (Dl.map abs) (1 / 4) : ℚ) : ℝ) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (((1 / 4 : ℚ) ^ NN * evalQ (Dl.map abs) (1 / 4) : ℚ) : ℝ) := by push_cast; ring
    _ ≤ _ := h4

theorem key (y : ℝ) (hy : |y| ≤ 1 / 4) :
    1 / 2 ≤ evalP Sl y ∧ (1 + y) * (evalP Sl y - (eS : ℝ)) ^ 3 ≤ 1 := by
  have hid := ident y
  have hD := D_abs y hy
  have hDt : (Dt : ℝ) ≤ 1 / 10 := by norm_num [Dt]
  have he1 : (eS : ℝ) ≤ 1 / 6 := by norm_num [eS]
  have he2 : 8 / 3 * (Dt : ℝ) ≤ (eS : ℝ) := by norm_num [Dt, eS]
  have he0 : (0 : ℝ) ≤ eS := by norm_num [eS]
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨hDl, hDu⟩ := abs_le.1 hD
  set S := evalP Sl y with hSdef
  set D := y ^ NN * evalP Dl y with hDdef
  have hpos : 0 < (1 + y) * S ^ 3 := by rw [hid]; linarith
  have hS3 : 0 < S ^ 3 := (mul_pos_iff_of_pos_left (by linarith)).1 hpos
  have hS0 : 0 < S := by
    by_contra hneg
    exact absurd hS3 (not_lt.2 (Odd.pow_nonpos (by decide) (not_lt.1 hneg)))
  have hS12 : 1 / 2 ≤ S := by
    by_contra hlt
    push_neg at hlt
    have : S ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ hlt hS0.le (by norm_num)
    nlinarith
  refine ⟨hS12, ?_⟩
  have hc : (S - eS) ^ 3 ≤ S ^ 3 - 2 * S ^ 2 * eS := by
    have h5 : 0 ≤ (eS : ℝ) * (S * (S - 3 * eS)) :=
      mul_nonneg he0 (mul_nonneg hS0.le (by linarith))
    have h6 : 0 ≤ (eS : ℝ) ^ 3 := pow_nonneg he0 3
    nlinarith
  have h7 : (3 / 16 : ℝ) ≤ (1 + y) * S ^ 2 :=
    calc (3 / 16 : ℝ) = (3 / 4) * (1 / 4) := by norm_num
      _ ≤ (1 + y) * S ^ 2 := mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
  calc (1 + y) * (S - eS) ^ 3 ≤ (1 + y) * (S ^ 3 - 2 * S ^ 2 * eS) :=
        mul_le_mul_of_nonneg_left hc (by linarith)
    _ = (1 + y) * S ^ 3 - 2 * ((1 + y) * S ^ 2) * eS := by ring
    _ ≤ 1 := by rw [hid]; nlinarith
