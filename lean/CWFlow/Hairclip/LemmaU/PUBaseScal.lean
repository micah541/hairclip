import CWFlow.Hairclip.LemmaU.PUBaseNorm
import CWFlow.Hairclip.LemmaU.PUBaseDag

/-!
# Lemma U, unit M5 (10/n): pure real scalar assembly (`PUBaseScal`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file; nothing existing is edited.

Assembles the norm-level Step-1 global inequalities (`glob_l4`, `glob_s33`, `glob_interp`, `glob_cs`) with the 37
true-sup `cB_j_i = PE.eval xBaseG g<N>` coefficients into the `Ĝ` row `PE.eval xBaseG E_Ghat_jk` and the remainder
weights (`PE.eval xBaseG E_Ynext_j`, `PE.eval xBaseG E_footw_j`, `footwOut1/2`, `W33Out`), for levels `j = 0, 1, 2`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BS

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair
  CWFlow.Hairclip.Step3.LemmaU.PU BD

/-! ### Sharp factor-2 foot lemma -/

/-- For `L⁴` where `b = 2 c`: `w (2c) N √F ≤ w c δ N² + (wc/δ) F`. -/
theorem foot_lin2 {w c N F δ : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hF : 0 ≤ F) (hδ : 0 < δ) :
    w * (2 * c) * N * √F ≤ w * c * δ * N ^ 2 + w * c / δ * F := by
  have h := BN.young_ab (w := 2) (a := √F) (b := N) hδ
  rw [Real.sq_sqrt hF] at h
  have e : (2 : ℝ) ^ 2 / (4 * δ) = 1 / δ := by
    rw [div_eq_div_iff (by positivity) hδ.ne']; ring
  rw [e] at h
  have h2 : (2 : ℝ) * N * √F ≤ δ * N ^ 2 + 1 / δ * F := by linarith
  have hwc : 0 ≤ w * c := mul_nonneg hw hc
  have hm := mul_le_mul_of_nonneg_left h2 hwc
  calc w * (2 * c) * N * √F = w * c * (2 * N * √F) := by ring
    _ ≤ w * c * (δ * N ^ 2 + 1 / δ * F) := hm
    _ = w * c * δ * N ^ 2 + w * c / δ * F := by ring

/-! ### Top-level `QHGhat` node expansions above the `cB` nodes -/

private theorem E_Ynext_0_eq :
    PE.eval xBaseG E_Ynext_0 =
      PE.eval xBaseG g2016 / 2 + PE.eval xBaseG g2037 + PE.eval xBaseG g1977 ^ 2 / (4 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ))) := by
  simp only [E_Ynext_0, g2045, g2038, g2018, g2043, g2042, PE.eval]
  norm_num; ring

private theorem E_Ghat_00_eq :
    PE.eval xBaseG E_Ghat_00 =
      (PE.eval xBaseG g1982 + PE.eval xBaseG g2016 / 2 + PE.eval xBaseG g1975 ^ 2 / (4 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ))))
        + PE.eval xBaseG E_Ynext_0 * (PE.eval xBaseG E_Ynext_0 / (4 * ((3 / 2 : ℝ) * (160000 / 167281 : ℝ))) + BW.kap2T / 2) := by
  rw [E_Ynext_0_eq]
  simp only [E_Ghat_00, g2051, g2044, g2019, g2018, g2041, g2039, g2050, g2049, g2047, g2048,
    g2045, g2038, g2043, g2042, PE.eval, xBaseG]
  norm_num; ring

private theorem E_Ghat_10_eq :
    PE.eval xBaseG E_Ghat_10 = PE.eval xBaseG g2078 / 2 + PE.eval xBaseG g1982 / 2 := by
  simp only [E_Ghat_10, g2081, g2079, g2080, PE.eval]; norm_num; ring

private theorem E_footw_1_eq :
    PE.eval xBaseG E_footw_1 = PE.eval xBaseG g2069 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) := by
  simp only [E_footw_1, g2156, g2155, PE.eval, xBaseG]; norm_num; ring

private theorem E_Ynext_1_eq :
    PE.eval xBaseG E_Ynext_1 =
      PE.eval xBaseG g1982 / 2 + PE.eval xBaseG g2113 / 2 + PE.eval xBaseG g2133 + PE.eval xBaseG g1975 + PE.eval xBaseG g2066
        + (PE.eval xBaseG g2053 + PE.eval xBaseG g2059) / 2
        + BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2069
        + PE.eval xBaseG g2067 ^ 2 / (4 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ)))
        + (3 * (267 / 500 : ℝ) * PE.eval xBaseG g2069) ^ 2 / (4 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ)))
        + PE.eval xBaseG g2069 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)
        + PE.eval xBaseG g2069 * (52 / 100 : ℝ) * chipO * (1 / 1000 : ℝ) := by
  simp only [E_Ynext_1, g2160, g2159, g2158, g2134, g2116, g2080, g2114, g2154, g2151, g2146,
    g2143, g2139, g2136, g2135, g2137, g2145, g2144, g2150, g2149, g2148, g2153, g2152,
    g2156, g2155, g2072, g2071, PE.eval, xBaseG]
  norm_num; ring

private theorem E_Ghat_11_eq :
    PE.eval xBaseG E_Ghat_11 =
      (PE.eval xBaseG g2078 / 2 + PE.eval xBaseG g2091
        + (PE.eval xBaseG g2113 + PE.eval xBaseG g2053 + PE.eval xBaseG g2059) / 2
        + PE.eval xBaseG g2060 ^ 2 / (4 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ))))
        + PE.eval xBaseG E_Ynext_1 * (PE.eval xBaseG E_Ynext_1 / (4 * ((3 / 2 : ℝ) * (160000 / 167281 : ℝ))) + BW.kap2T / 2) := by
  rw [E_Ynext_1_eq]
  simp only [E_Ghat_11, g2164, g2157, g2115, g2092, g2079, g2114, g2142, g2138, g2135, g2137,
    g2141, g2140, g2163, g2162, g2161, g2048, g2160, g2159, g2158, g2134, g2116, g2080, g2154,
    g2151, g2146, g2143, g2139, g2136, g2145, g2144, g2150, g2149, g2148, g2153, g2152, g2156,
    g2155, g2072, g2071, PE.eval, xBaseG]
  norm_num; ring

private theorem E_Ghat_20_eq :
    PE.eval xBaseG E_Ghat_20 = PE.eval xBaseG g2236 / 2 + PE.eval xBaseG g2248 / 2 := by
  simp only [E_Ghat_20, g2250, g2237, g2249, PE.eval]; norm_num; ring

private theorem E_Ghat_21_eq :
    PE.eval xBaseG E_Ghat_21 = PE.eval xBaseG g2268 / 2 + PE.eval xBaseG g2279 / 2 := by
  simp only [E_Ghat_21, g2281, g2269, g2280, PE.eval]; norm_num; ring

private theorem g2219_eq : PE.eval xBaseG g2219 = PE.eval xBaseG g2212 + PE.eval xBaseG g2218 := by
  simp only [g2219, PE.eval]

private theorem E_footw_2_eq :
    PE.eval xBaseG E_footw_2 =
      PE.eval xBaseG g2219 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) * BW.kapT / (1 / 10 : ℝ)
        + (PE.eval xBaseG g2219 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 / (4 * ((160000 / 167281 : ℝ) / 10))
        + (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) / (1 / 10 : ℝ)
        + PE.eval xBaseG g2215 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) := by
  simp only [E_footw_2, g2451, g2450, g2447, g2443, g2439, g2438, g2442, g2440, g2437, g2436,
    g2446, g2445, g2449, g2448, g2425, g2424, PE.eval, xBaseG]
  norm_num; ring

private theorem E_Ynext_2_eq :
    PE.eval xBaseG E_Ynext_2 =
      (PE.eval xBaseG g2350 + PE.eval xBaseG g1975 + PE.eval xBaseG g2190
        + (PE.eval xBaseG g2248 + PE.eval xBaseG g2268) / 2
        + (PE.eval xBaseG g2315 + PE.eval xBaseG g2172 + PE.eval xBaseG g2188 + PE.eval xBaseG g2197) / 2
        + 3 * (267 / 500 : ℝ) * PE.eval xBaseG g2215 / 2
        + 3 * (267 / 500 : ℝ) * (PE.eval xBaseG g2210 + PE.eval xBaseG g2189)
        + BW.kapT * (267 / 500 : ℝ) * (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) / 2
        + 3 / 2 * BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2219
        + BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219 / 2
        + (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) * (1 / 10 : ℝ)
        + (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) * (52 / 100 : ℝ) * chipO * (1 / 1000 : ℝ)
        + PE.eval xBaseG g2219 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) * BW.kapT * (1 / 10 : ℝ)
        + PE.eval xBaseG g2219 * (52 / 100 : ℝ) * chipO * BW.kapT * (1 / 1000 : ℝ)
        + (PE.eval xBaseG g2067 + 3 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
            + 3 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212) ^ 2
            / (4 * 3 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ)))) := by
  simp only [E_Ynext_2, g2431, g2430, g2429, g2351, g2318, g2270, g2269, g2249, g2316, g2408,
    g2401, g2396, g2392, g2386, g2378, g2374, g2370, g2368, g2364, g2363, g2359, g2357, g2354,
    g2352, g2355, g2358, g2361, g2360, g2366, g2369, g2372, g2371, g2377, g2376, g2384, g2383,
    g2382, g2380, g2390, g2389, g2395, g2399, g2398, g2407, g2405, g2404, g2403, g2379, g2397,
    g2423, g2420, g2417, g2416, g2415, g2419, g2418, g2422, g2421, g2228, g2225, g2222, g2221,
    g2220, g2224, g2223, g2227, g2226, g2219, g2152, PE.eval, xBaseG]
  norm_num; ring

private theorem g2428_eq :
    PE.eval xBaseG g2428 =
      PE.eval xBaseG g2236 / 2 + PE.eval xBaseG g2279 / 2 + PE.eval xBaseG g2329
        + PE.eval xBaseG g2166 + PE.eval xBaseG g2196
        + (PE.eval xBaseG g2315 + PE.eval xBaseG g2172 + PE.eval xBaseG g2188 + PE.eval xBaseG g2197) / 2
        + BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2215
        + 3 * (267 / 500 : ℝ) * PE.eval xBaseG g2215 / 2
        + BW.kapT * (267 / 500 : ℝ) * (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) / 2
        + BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219 / 2
        + PE.eval xBaseG g2215 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)
        + PE.eval xBaseG g2215 * (52 / 100 : ℝ) * chipO * (1 / 1000 : ℝ)
        + (BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
            + BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212) ^ 2
            / (4 * 2 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))) := by
  simp only [g2428, g2427, g2426, g2330, g2317, g2282, g2237, g2280, g2316,
    g2413, g2400, g2394, g2391, g2385, g2373, g2367, g2365, g2362, g2356, g2353, g2352, g2355,
    g2361, g2360, g2366, g2372, g2371, g2384, g2383, g2382, g2380, g2390, g2389, g2393, g2399,
    g2398, g2412, g2410, g2409, g2388, g2387, g2402, g2425, g2424, g2230, g2229, g2219, g2152,
    PE.eval, xBaseG]
  norm_num; ring

private theorem E_Ghat_22_eq :
    PE.eval xBaseG E_Ghat_22 =
      (PE.eval xBaseG g2236 / 2 + PE.eval xBaseG g2279 / 2 + PE.eval xBaseG g2329
        + PE.eval xBaseG g2166 + PE.eval xBaseG g2196
        + (PE.eval xBaseG g2315 + PE.eval xBaseG g2172 + PE.eval xBaseG g2188 + PE.eval xBaseG g2197) / 2
        + BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2215
        + 3 * (267 / 500 : ℝ) * PE.eval xBaseG g2215 / 2
        + BW.kapT * (267 / 500 : ℝ) * (PE.eval xBaseG g2210 + PE.eval xBaseG g2189) / 2
        + BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219 / 2
        + PE.eval xBaseG g2215 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)
        + PE.eval xBaseG g2215 * (52 / 100 : ℝ) * chipO * (1 / 1000 : ℝ)
        + (BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
            + BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212) ^ 2
            / (4 * 2 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))))
        + PE.eval xBaseG E_Ynext_2 * (PE.eval xBaseG E_Ynext_2 / (4 * ((3 / 2 : ℝ) * (160000 / 167281 : ℝ))) + BW.kap2T / 2) := by
  simp only [E_Ghat_22, g2435, g2434, g2433, g2432, g2048, E_Ynext_2, PE.eval, xBaseG]
  rw [g2428_eq]; push_cast; ring

/-! ### Scalar assembly, levels 0–2 -/

private theorem le_of_add_le {x y a b : ℝ} (h : a ≤ b) (e : y - x = b - a) : x ≤ y := by linarith

private theorem young_pair_half {c a b : ℝ} (hc : 0 ≤ c) :
    c * (a * b) ≤ c / 2 * a ^ 2 + c / 2 * b ^ 2 := by
  rw [← mul_assoc]; exact BN.young_half hc

private theorem young_pair_ab {c a b δ : ℝ} (hδ : 0 < δ) :
    c * (a * b) ≤ c ^ 2 / (4 * δ) * a ^ 2 + δ * b ^ 2 := by
  rw [← mul_assoc]; exact BN.young_ab hδ

/-- **Scalar assembly, level 0**: `BaseCore` arithmetic for `j = 0`. -/
theorem baseScal_0 (hQ : QLink QHair) {N : ℕ → ℝ} {Rin Rout q : ℝ}
    (hq : q ≤ -(2 * (160000 / 167281 : ℝ)) * N 2 ^ 2
        + PE.eval xBaseG g1982 * N 0 ^ 2
        + PE.eval xBaseG g2016 * (N 0 * N 1)
        + PE.eval xBaseG g2037 * N 1 ^ 2
        + PE.eval xBaseG g1975 * (N 0 * N 2)
        + PE.eval xBaseG g1977 * (N 1 * N 2))
    (hI : N 1 ^ 2 ≤ N 0 * N 2 + BW.kap2T / 2 * N 0 ^ 2 + Rin + Rout) :
    q ≤ PE.eval xBaseG E_Ghat_00 * N 0 ^ 2 + PE.eval xBaseG E_Ynext_0 * (Rin + Rout) := by
  have hd : (0 : ℝ) < (2 / 25 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hBc : (0 : ℝ) < (3 / 2 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hYN0 : 0 ≤ PE.eval xBaseG E_Ynext_0 := eval_xBaseG_nonneg hQ E_Ynext_0
  have h01 := young_pair_half (a := N 0) (b := N 1) (eval_xBaseG_nonneg hQ g2016)
  have h02 := young_pair_ab (c := PE.eval xBaseG g1975) (a := N 0) (b := N 2) hd
  have h12 := young_pair_ab (c := PE.eval xBaseG g1977) (a := N 1) (b := N 2) hd
  have hInt := BN.interp_young hYN0 hBc (by simpa only [add_assoc] using hI)
  have hDiss : (2 / 25 : ℝ) * (160000 / 167281 : ℝ) * N 2 ^ 2
      + (2 / 25 : ℝ) * (160000 / 167281 : ℝ) * N 2 ^ 2
      + (3 / 2 : ℝ) * (160000 / 167281 : ℝ) * N 2 ^ 2
      ≤ (2 * (160000 / 167281 : ℝ)) * N 2 ^ 2 := by
    have h1 : (2 / 25 : ℝ) * (160000 / 167281 : ℝ) + (2 / 25 : ℝ) * (160000 / 167281 : ℝ)
        + (3 / 2 : ℝ) * (160000 / 167281 : ℝ) ≤ 2 * (160000 / 167281 : ℝ) := by norm_num
    exact le_of_add_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg (N 2))) (by ring)
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hq h01) h02) h12) hInt) hDiss
  refine le_of_add_le hcomb ?_
  rw [E_Ghat_00_eq, E_Ynext_0_eq]; ring

/-- **Scalar assembly, level 1**: `BaseCore` arithmetic for `j = 1`. -/
theorem baseScal_1 (hQ : QLink QHair) {N : ℕ → ℝ} (hN : ∀ k, 0 ≤ N k)
    {X Fin_ Fout Rin Rout q : ℝ} (hFin : 0 ≤ Fin_) (hFout : 0 ≤ Fout)
    (hq : q ≤ -(2 * (160000 / 167281 : ℝ)) * N 3 ^ 2
        + PE.eval xBaseG g1982 * (N 0 * N 2)
        + PE.eval xBaseG g2113 * (N 1 * N 2)
        + PE.eval xBaseG g2133 * N 2 ^ 2
        + PE.eval xBaseG g1975 * N 2 ^ 2
        + PE.eval xBaseG g2066 * N 2 ^ 2
        + PE.eval xBaseG g2069 * (X * N 2)
        + PE.eval xBaseG g2067 * (N 2 * N 3)
        + PE.eval xBaseG g2078 * (N 0 * N 1)
        + PE.eval xBaseG g2091 * N 1 ^ 2
        + PE.eval xBaseG g2053 * (N 1 * N 2)
        + PE.eval xBaseG g2059 * (N 1 * N 2)
        + PE.eval xBaseG g2060 * (N 1 * N 3))
    (hL4 : X ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2)
        + √((2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 * Fin_
            + (2 * (52 / 100 : ℝ) * chipO) ^ 2 * Fout))
    (hI : N 2 ^ 2 ≤ N 1 * N 3 + BW.kap2T / 2 * N 1 ^ 2 + Rin + Rout) :
    q ≤ PE.eval xBaseG E_Ghat_10 * N 0 ^ 2 + PE.eval xBaseG E_Ghat_11 * N 1 ^ 2
        + PE.eval xBaseG E_Ynext_1 * (Rin + Rout)
        + (PE.eval xBaseG E_footw_1 * Fin_ + footwOut1 * Fout) := by
  have hd : (0 : ℝ) < (2 / 25 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hBc : (0 : ℝ) < (3 / 2 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hc5 := eval_xBaseG_nonneg hQ g2069
  have hYN1 : 0 ≤ PE.eval xBaseG E_Ynext_1 := eval_xBaseG_nonneg hQ E_Ynext_1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have het : 0 ≤ (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) := by positivity
  have hch : 0 ≤ (52 / 100 : ℝ) * chipO := by unfold chipO; have := ell1_pos; positivity
  -- Expand X * N 2 via hL4 and sqrt_add_le
  set aIn := 2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)
  set aOut := 2 * (52 / 100 : ℝ) * chipO
  have haIn : 0 ≤ aIn := by dsimp [aIn]; positivity
  have haOut : 0 ≤ aOut := by dsimp [aOut, chipO]; have := ell1_pos; positivity
  have hsqIn : √(aIn ^ 2 * Fin_) = aIn * √Fin_ := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haIn]
  have hsqOut : √(aOut ^ 2 * Fout) = aOut * √Fout := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haOut]
  have hS : √(aIn ^ 2 * Fin_ + aOut ^ 2 * Fout) ≤ aIn * √Fin_ + aOut * √Fout := by
    calc √(aIn ^ 2 * Fin_ + aOut ^ 2 * Fout)
        ≤ √(aIn ^ 2 * Fin_) + √(aOut ^ 2 * Fout) :=
          BN.sqrt_add_le (mul_nonneg (sq_nonneg _) hFin) (mul_nonneg (sq_nonneg _) hFout)
      _ = aIn * √Fin_ + aOut * √Fout := by rw [hsqIn, hsqOut]
  have hL4_S : X ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2) + (aIn * √Fin_ + aOut * √Fout) :=
    hL4.trans (add_le_add le_rfl hS)
  have hL4' : PE.eval xBaseG g2069 * (X * N 2) ≤
      (3 * (267 / 500 : ℝ) * PE.eval xBaseG g2069) * (N 2 * N 3)
        + BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2069 * N 2 ^ 2
        + PE.eval xBaseG g2069 * (2 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2))) * N 2 * √Fin_
        + PE.eval xBaseG g2069 * (2 * ((52 / 100 : ℝ) * chipO)) * N 2 * √Fout := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL4_S (hN 2)) hc5
    refine hm.trans (le_of_eq ?_)
    dsimp [aIn, aOut]; ring
  have hfIn := foot_lin2 hc5 het hFin (by norm_num : (0 : ℝ) < 1) (N := N 2)
  have hfOut := foot_lin2 hc5 hch hFout (by norm_num : (0 : ℝ) < 1 / 1000) (N := N 2)
  -- Pairs
  have p02 := young_pair_half (a := N 0) (b := N 2) (eval_xBaseG_nonneg hQ g1982)
  have p12 := young_pair_half (a := N 1) (b := N 2) (eval_xBaseG_nonneg hQ g2113)
  have p01 := young_pair_half (a := N 0) (b := N 1) (eval_xBaseG_nonneg hQ g2078)
  have p12a := young_pair_half (a := N 1) (b := N 2) (eval_xBaseG_nonneg hQ g2053)
  have p12b := young_pair_half (a := N 1) (b := N 2) (eval_xBaseG_nonneg hQ g2059)
  have p23 := young_pair_ab (c := PE.eval xBaseG g2067) (a := N 2) (b := N 3) hd
  have pL4_23 := young_pair_ab (c := 3 * (267 / 500 : ℝ) * PE.eval xBaseG g2069) (a := N 2) (b := N 3) hd
  have p13 := young_pair_ab (c := PE.eval xBaseG g2060) (a := N 1) (b := N 3) hd
  have hInt := BN.interp_young hYN1 hBc (by simpa only [add_assoc] using hI)
  have hDiss : 3 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ) * N 3 ^ 2)
      + (3 / 2 : ℝ) * (160000 / 167281 : ℝ) * N 3 ^ 2
      ≤ (2 * (160000 / 167281 : ℝ)) * N 3 ^ 2 := by
    have h1 : 3 * ((2 / 25 : ℝ) * (160000 / 167281 : ℝ)) + (3 / 2 : ℝ) * (160000 / 167281 : ℝ)
        ≤ 2 * (160000 / 167281 : ℝ) := by norm_num
    exact le_of_add_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg (N 3))) (by ring)
  have hfw1 : PE.eval xBaseG g2069 * ((52 / 100 : ℝ) * chipO) / (1 / 1000 : ℝ) = footwOut1 := by
    rw [← cB_1_5_eq, ← footwOut1_eq]; ring
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hq hL4') hfIn) hfOut) p02) p12) p01) p12a) p12b) p23) pL4_23) p13) hInt) hDiss
  refine le_of_add_le hcomb ?_
  rw [E_Ghat_10_eq, E_Ghat_11_eq, E_Ynext_1_eq, E_footw_1_eq, ← hfw1]; ring

/-- **Scalar assembly, level 2**: `BaseCore` arithmetic for `j = 2`. -/
theorem baseScal_2 (hQ : QLink QHair) {N : ℕ → ℝ} (hN : ∀ k, 0 ≤ N k)
    {X Fin_ Fout Sin Sout Rin Rout q : ℝ} (hFin : 0 ≤ Fin_) (hFout : 0 ≤ Fout)
    (hq : q ≤ -(2 * (160000 / 167281 : ℝ)) * N 4 ^ 2
        + PE.eval xBaseG g2248 * (N 0 * N 3)
        + PE.eval xBaseG g2268 * (N 1 * N 3)
        + PE.eval xBaseG g2315 * (N 2 * N 3)
        + PE.eval xBaseG g2350 * N 3 ^ 2
        + PE.eval xBaseG g2172 * (N 2 * N 3)
        + PE.eval xBaseG g2188 * (N 2 * N 3)
        + PE.eval xBaseG g1975 * N 3 ^ 2
        + PE.eval xBaseG g2210 * (X * N 3)
        + PE.eval xBaseG g2190 * N 3 ^ 2
        + PE.eval xBaseG g2212 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout))
        + PE.eval xBaseG g2218 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout))
        + PE.eval xBaseG g2189 * (X * N 3)
        + PE.eval xBaseG g2067 * (N 3 * N 4)
        + PE.eval xBaseG g2236 * (N 0 * N 2)
        + PE.eval xBaseG g2279 * (N 1 * N 2)
        + PE.eval xBaseG g2329 * N 2 ^ 2
        + PE.eval xBaseG g2166 * N 2 ^ 2
        + PE.eval xBaseG g2196 * N 2 ^ 2
        + PE.eval xBaseG g2215 * (X * N 2)
        + PE.eval xBaseG g2197 * (N 2 * N 3))
    (hL4 : X ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2)
        + √((2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 * Fin_
            + (2 * (52 / 100 : ℝ) * chipO) ^ 2 * Fout))
    (hI : N 3 ^ 2 ≤ N 2 * N 4 + BW.kap2T / 2 * N 2 ^ 2 + Rin + Rout) :
    q ≤ PE.eval xBaseG E_Ghat_20 * N 0 ^ 2 + PE.eval xBaseG E_Ghat_21 * N 1 ^ 2
        + PE.eval xBaseG E_Ghat_22 * N 2 ^ 2
        + PE.eval xBaseG E_Ynext_2 * (Rin + Rout)
        + (PE.eval xBaseG E_footw_2 * Fin_ + footwOut2 * Fout)
        + W33Out / 3 * (Sin + Sout) := by
  have hdm : (0 : ℝ) < (2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hBc : (0 : ℝ) < (3 / 2 : ℝ) * (160000 / 167281 : ℝ) := by norm_num
  have hc7 := eval_xBaseG_nonneg hQ g2210
  have hc8 := eval_xBaseG_nonneg hQ g2218
  have hc10 := eval_xBaseG_nonneg hQ g2212
  have hc11 := eval_xBaseG_nonneg hQ g2189
  have hc18 := eval_xBaseG_nonneg hQ g2215
  have hcW : 0 ≤ PE.eval xBaseG g2219 := by rw [g2219_eq]; exact add_nonneg hc10 hc8
  have hkap : 0 ≤ BW.kapT := BW.kapT_nonneg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have het : 0 ≤ (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2) := by positivity
  have hch : 0 ≤ (52 / 100 : ℝ) * chipO := by unfold chipO; have := ell1_pos; positivity
  have hYN2 : 0 ≤ PE.eval xBaseG E_Ynext_2 := eval_xBaseG_nonneg hQ E_Ynext_2
  -- Foot sqrt identity & splitting
  set aIn := 2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)
  set aOut := 2 * (52 / 100 : ℝ) * chipO
  set S_ := √(aIn ^ 2 * Fin_ + aOut ^ 2 * Fout)
  have haIn : 0 ≤ aIn := by dsimp [aIn]; positivity
  have haOut : 0 ≤ aOut := by dsimp [aOut, chipO]; have := ell1_pos; positivity
  have hsqIn : √(aIn ^ 2 * Fin_) = aIn * √Fin_ := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haIn]
  have hsqOut : √(aOut ^ 2 * Fout) = aOut * √Fout := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haOut]
  have hS : S_ ≤ aIn * √Fin_ + aOut * √Fout := by
    calc S_ ≤ √(aIn ^ 2 * Fin_) + √(aOut ^ 2 * Fout) :=
          BN.sqrt_add_le (mul_nonneg (sq_nonneg _) hFin) (mul_nonneg (sq_nonneg _) hFout)
      _ = aIn * √Fin_ + aOut * √Fout := by rw [hsqIn, hsqOut]
  have hL4_S : X ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2) + (aIn * √Fin_ + aOut * √Fout) :=
    hL4.trans (add_le_add le_rfl hS)
  -- L4(2) on N 2
  have hL4_2 : PE.eval xBaseG g2215 * (X * N 2) ≤
      3 * (267 / 500 : ℝ) * PE.eval xBaseG g2215 * (N 2 * N 3)
        + BW.kapT * (267 / 500 : ℝ) * PE.eval xBaseG g2215 * N 2 ^ 2
        + PE.eval xBaseG g2215 * (2 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2))) * N 2 * √Fin_
        + PE.eval xBaseG g2215 * (2 * ((52 / 100 : ℝ) * chipO)) * N 2 * √Fout := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL4_S (hN 2)) hc18
    refine hm.trans (le_of_eq ?_)
    dsimp [aIn, aOut]; ring
  have hf2In := foot_lin2 hc18 het hFin (by norm_num : (0 : ℝ) < 1) (N := N 2)
  have hf2Out := foot_lin2 hc18 hch hFout (by norm_num : (0 : ℝ) < 1 / 1000) (N := N 2)
  have hL4_2_split := young_pair_half (c := 3 * (267 / 500 : ℝ) * PE.eval xBaseG g2215) (a := N 2) (b := N 3)
    (mul_nonneg (by norm_num) hc18)
  -- L4(3) on N 3 (weights g2210 + g2189)
  set wL3 := PE.eval xBaseG g2210 + PE.eval xBaseG g2189
  have hwL3 : 0 ≤ wL3 := add_nonneg hc7 hc11
  have hL4_3 : wL3 * (X * N 3) ≤
      3 * (267 / 500 : ℝ) * wL3 * N 3 ^ 2
        + BW.kapT * (267 / 500 : ℝ) * wL3 * (N 2 * N 3)
        + wL3 * (2 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2))) * N 3 * √Fin_
        + wL3 * (2 * ((52 / 100 : ℝ) * chipO)) * N 3 * √Fout := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL4_S (hN 3)) hwL3
    refine hm.trans (le_of_eq ?_)
    dsimp [aIn, aOut]; ring
  have hf3In := foot_lin2 hwL3 het hFin (by norm_num : (0 : ℝ) < 1 / 10) (N := N 3)
  have hf3Out := foot_lin2 hwL3 hch hFout (by norm_num : (0 : ℝ) < 1 / 1000) (N := N 3)
  have hL4_3_split := young_pair_half (c := BW.kapT * (267 / 500 : ℝ) * wL3) (a := N 2) (b := N 3)
    (mul_nonneg (mul_nonneg hkap (by norm_num)) hwL3)
  -- S33 with W33Out = g2219
  have hK33 : 0 ≤ (1 / 2 : ℝ) * PE.eval xBaseG g2219 * (BW.kapT * N 3 + N 4) :=
    mul_nonneg (mul_nonneg (by norm_num) hcW) (add_nonneg (mul_nonneg hkap (hN 3)) (hN 4))
  have hS33_exp : PE.eval xBaseG g2212 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout))
        + PE.eval xBaseG g2218 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout)) ≤
      (3 / 2 : ℝ) * (267 / 500 : ℝ) * PE.eval xBaseG g2219 * BW.kapT * N 3 ^ 2
        + BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219 * (N 2 * N 3)
        + (3 / 2 : ℝ) * (267 / 500 : ℝ) * (PE.eval xBaseG g2218 + PE.eval xBaseG g2212) * (N 3 * N 4)
        + (BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
            + BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212) * (N 2 * N 4)
        + (PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * BW.kapT) * N 3 * √Fin_
        + (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * BW.kapT) * N 3 * √Fout
        + (1 / 2 * PE.eval xBaseG g2219 * S_) * N 4
        + PE.eval xBaseG g2219 * (1 / 3 * (Sin + Sout)) := by
    have hm := mul_le_mul_of_nonneg_right hL4 hK33
    have hK33' : (PE.eval xBaseG g2212 + PE.eval xBaseG g2218) * (1 / 2 * X * (BW.kapT * N 3 + N 4))
        = X * (1 / 2 * PE.eval xBaseG g2219 * (BW.kapT * N 3 + N 4)) := by
      rw [g2219_eq]; ring
    have hkapN : (1 / 2 : ℝ) * PE.eval xBaseG g2219 * BW.kapT * N 3 * S_ ≤
        (PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * BW.kapT) * N 3 * √Fin_
          + (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * BW.kapT) * N 3 * √Fout := by
      have hcN : 0 ≤ (1 / 2 : ℝ) * PE.eval xBaseG g2219 * (BW.kapT * N 3) :=
        mul_nonneg (mul_nonneg (by norm_num) hcW) (mul_nonneg hkap (hN 3))
      have hm2 := mul_le_mul_of_nonneg_left hS hcN
      calc (1 / 2 : ℝ) * PE.eval xBaseG g2219 * BW.kapT * N 3 * S_
          = ((1 / 2 : ℝ) * PE.eval xBaseG g2219 * (BW.kapT * N 3)) * S_ := by ring
        _ ≤ ((1 / 2 : ℝ) * PE.eval xBaseG g2219 * (BW.kapT * N 3)) * (aIn * √Fin_ + aOut * √Fout) := hm2
        _ = (PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * BW.kapT) * N 3 * √Fin_
            + (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * BW.kapT) * N 3 * √Fout := by
              dsimp [aIn, aOut]; ring
    have hK33e : ((267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2) + S_) *
          (1 / 2 * PE.eval xBaseG g2219 * (BW.kapT * N 3 + N 4))
        = (3 / 2 : ℝ) * (267 / 500 : ℝ) * PE.eval xBaseG g2219 * BW.kapT * N 3 ^ 2
          + BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219 * (N 2 * N 3)
          + (3 / 2 : ℝ) * (267 / 500 : ℝ) * (PE.eval xBaseG g2218 + PE.eval xBaseG g2212) * (N 3 * N 4)
          + (BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
              + BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212) * (N 2 * N 4)
          + (1 / 2 : ℝ) * PE.eval xBaseG g2219 * BW.kapT * N 3 * S_
          + (1 / 2 * PE.eval xBaseG g2219 * S_) * N 4 := by
      rw [g2219_eq]; ring
    have hSin_eq : PE.eval xBaseG g2212 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout))
          + PE.eval xBaseG g2218 * (1 / 2 * X * (BW.kapT * N 3 + N 4) + 1 / 3 * (Sin + Sout))
        = (PE.eval xBaseG g2212 + PE.eval xBaseG g2218) * (1 / 2 * X * (BW.kapT * N 3 + N 4))
          + PE.eval xBaseG g2219 * (1 / 3 * (Sin + Sout)) := by
      rw [g2219_eq]; ring
    refine le_of_add_le (add_le_add hm hkapN) ?_
    rw [hSin_eq, hK33', hK33e]; ring
  -- S33 N 4 reserve foot
  have hRes_in : (PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * √Fin_) ^ 2
      = (PE.eval xBaseG g2219 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 * Fin_ := by
    rw [mul_pow, Real.sq_sqrt hFin]; ring
  have hRes_out : (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * √Fout) ^ 2
      = (PE.eval xBaseG g2219 * (52 / 100 : ℝ) * chipO) ^ 2 * Fout := by
    rw [mul_pow, Real.sq_sqrt hFout]; ring
  have hRes_eq : 1 / 2 * PE.eval xBaseG g2219 * S_ =
      √((PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * √Fin_) ^ 2
          + (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * √Fout) ^ 2) := by
    have hs1 : 0 ≤ 1 / 2 * PE.eval xBaseG g2219 := mul_nonneg (by norm_num) hcW
    rw [← Real.sqrt_sq hs1, ← Real.sqrt_mul (sq_nonneg _), hRes_in, hRes_out]
    congr 1; dsimp [S_, aIn, aOut]; ring
  have hRes := BN.foot_reserve (N := N 4) (δ := (160000 / 167281 : ℝ) / 10) (by norm_num)
    (a := PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) * √Fin_)
    (b := PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * √Fout)
  rw [← hRes_eq] at hRes
  rw [hRes_in, hRes_out] at hRes
  -- S33 N 3 feet + (2,3) split
  have hS33_3In := BN.foot_lin (w := PE.eval xBaseG g2219 * ((267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)))
    (c := BW.kapT) (N := N 3) (F := Fin_) (δ := (1 / 10 : ℝ)) (mul_nonneg hcW het) hkap hFin (by norm_num)
  have hS33_3Out := BN.foot_lin (w := PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO))
    (c := BW.kapT) (N := N 3) (F := Fout) (δ := (1 / 1000 : ℝ)) (mul_nonneg hcW hch) hkap hFout (by norm_num)
  have hS33_23 := young_pair_half (c := BW.kapT ^ 2 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2219)
    (a := N 2) (b := N 3) (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by norm_num)) hcW)
  -- Non-top P pairs
  have p03 := young_pair_half (a := N 0) (b := N 3) (eval_xBaseG_nonneg hQ g2248)
  have p13 := young_pair_half (a := N 1) (b := N 3) (eval_xBaseG_nonneg hQ g2268)
  have p23a := young_pair_half (a := N 2) (b := N 3) (eval_xBaseG_nonneg hQ g2315)
  have p23b := young_pair_half (a := N 2) (b := N 3) (eval_xBaseG_nonneg hQ g2172)
  have p23c := young_pair_half (a := N 2) (b := N 3) (eval_xBaseG_nonneg hQ g2188)
  have p23d := young_pair_half (a := N 2) (b := N 3) (eval_xBaseG_nonneg hQ g2197)
  have p02 := young_pair_half (a := N 0) (b := N 2) (eval_xBaseG_nonneg hQ g2236)
  have p12 := young_pair_half (a := N 1) (b := N 2) (eval_xBaseG_nonneg hQ g2279)
  -- Merged Young for cols 3 and 2
  have hM3 := BN.young_merged (W := PE.eval xBaseG g2067 + 3 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
      + 3 / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212)
    (a := N 3) (b := N 4) (c := 3) (δ := (2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))
    (by norm_num) hdm
  have hM2 := BN.young_merged (W := BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2218
      + BW.kapT / 2 * (267 / 500 : ℝ) * PE.eval xBaseG g2212)
    (a := N 2) (b := N 4) (c := 2) (δ := (2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))
    (by norm_num) hdm
  -- Interpolation
  have hInt := BN.interp_young hYN2 hBc (by simpa only [add_assoc] using hI)
  -- Col 4 dissipation budget
  have hDiss : 3 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ)) * N 4 ^ 2
      + 2 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ)) * N 4 ^ 2
      + ((160000 / 167281 : ℝ) / 10) * N 4 ^ 2
      + (3 / 2 : ℝ) * (160000 / 167281 : ℝ) * N 4 ^ 2
      ≤ (2 * (160000 / 167281 : ℝ)) * N 4 ^ 2 := by
    have h1 : 3 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))
        + 2 * ((2 / 25 : ℝ) * (9 / 10 : ℝ) * (160000 / 167281 : ℝ))
        + ((160000 / 167281 : ℝ) / 10) + (3 / 2 : ℝ) * (160000 / 167281 : ℝ)
        ≤ 2 * (160000 / 167281 : ℝ) := by norm_num
    exact le_of_add_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg (N 4))) (by ring)
  -- W33Out and footwOut2 identification
  have hw33 : PE.eval xBaseG g2219 = W33Out := by
    rw [g2219_eq, ← cB_2_10_eq, ← cB_2_8_eq, add_comm]
    exact BA.w33_items _ _ _
  have hfw2 : (PE.eval xBaseG g2219 * ((52 / 100 : ℝ) * chipO) * BW.kapT / (1 / 1000 : ℝ))
      + (PE.eval xBaseG g2219 * (52 / 100 : ℝ) * chipO) ^ 2 / (4 * ((160000 / 167281 : ℝ) / 10))
      + wL3 * ((52 / 100 : ℝ) * chipO) / (1 / 1000 : ℝ)
      + PE.eval xBaseG g2215 * ((52 / 100 : ℝ) * chipO) / (1 / 1000 : ℝ) = footwOut2 := by
    rw [hw33, ← footwOut2_eq, cB_2_7_eq, cB_2_11_eq, cB_2_18_eq]
    dsimp [wL3]; ring
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hq hL4_2) hf2In) hf2Out) hL4_2_split) hL4_3) hf3In) hf3Out) hL4_3_split)
      hS33_exp) hRes) hS33_3In) hS33_3Out) hS33_23) p03) p13) p23a) p23b) p23c) p23d)
      p02) p12) hM3) hM2) hInt) hDiss
  refine le_of_add_le hcomb ?_
  rw [E_Ghat_20_eq, E_Ghat_21_eq, E_Ghat_22_eq, E_Ynext_2_eq, E_footw_2_eq, ← hfw2, ← hw33]
  dsimp [wL3]; ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BS.baseScal_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseScal_0
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BS.baseScal_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseScal_1
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BS.baseScal_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseScal_2

end CWFlow.Hairclip.Step3.LemmaU.PU.BS
