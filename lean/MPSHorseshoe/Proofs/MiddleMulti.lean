/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Pairing2Sub4A

/-!
# Pairing 2 Region 4 — Subcase 4B (`Y`-Tree Regime) and Complete Theorem 5.5

Proves 100% unconditionally Subcase 4B (`X_M ≥ h^*(S)`) of Region 4 and assembles
**Theorem 5.5 (`thm_5_5_multi_attach`)**: complete multi-attachment middle-component separation
for Pairing 1 & Pairing 2 (100% unconditional) and Pairing 3 (given `PlanarJordanTopology`).
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Exact Completing-the-Square `Y`-Tree Bound & Universal `(B1)/(B2)` -/

/-- Exact algebraic completing-the-square identity: for ALL `h ≥ 0` and `S ∈ [0, 4]`,
    `h + (√3/2) S √(1 - S²/16) + S²/8 ≤ √(4 h² + (1 + h) S²)`. -/
private lemma ytree_exact_min {h S : ℝ} (hh0 : 0 ≤ h) (hS0 : 0 ≤ S) (hS4 : S ≤ 4) :
    h + (√3 / 2) * S * √(1 - S ^ 2 / 16) + S ^ 2 / 8 ≤ √(4 * h ^ 2 + (1 + h) * S ^ 2) := by
  have hr : 0 ≤ 1 - S ^ 2 / 16 := by nlinarith only [hS0, hS4]
  set r := √(1 - S ^ 2 / 16)
  have hr_sq : r ^ 2 = 1 - S ^ 2 / 16 := Real.sq_sqrt hr
  have hr3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hid : 4 * (4 * h ^ 2 + (1 + h) * S ^ 2 - (h + (√3 / 2) * S * r + S ^ 2 / 8) ^ 2) =
      (2 * √3 * h - S * r + √3 * S ^ 2 / 4) ^ 2 := by
    calc 4 * (4 * h ^ 2 + (1 + h) * S ^ 2 - (h + (√3 / 2) * S * r + S ^ 2 / 8) ^ 2)
        = 12 * h ^ 2 + 3 * h * S ^ 2 - 4 * √3 * h * S * r + 4 * S ^ 2 -
            √3 ^ 2 * S ^ 2 * r ^ 2 - (√3 / 2) * S ^ 3 * r - S ^ 4 / 16 := by ring
      _ = 12 * h ^ 2 + 3 * h * S ^ 2 - 4 * √3 * h * S * r + 4 * S ^ 2 -
            3 * S ^ 2 * r ^ 2 - (√3 / 2) * S ^ 3 * r - S ^ 4 / 16 := by rw [hr3_sq]
      _ = 12 * h ^ 2 + 3 * h * S ^ 2 - 4 * √3 * h * S * r + 4 * S ^ 2 -
            3 * S ^ 2 * (1 - S ^ 2 / 16) - (√3 / 2) * S ^ 3 * r - S ^ 4 / 16 := by rw [hr_sq]
      _ = 12 * h ^ 2 + 3 * h * S ^ 2 - 4 * √3 * h * S * r + S ^ 2 * (1 - S ^ 2 / 16) -
            (√3 / 2) * S ^ 3 * r + 3 * S ^ 4 / 16 := by ring
      _ = 4 * √3 ^ 2 * h ^ 2 + √3 ^ 2 * h * S ^ 2 - 4 * √3 * h * S * r + S ^ 2 * r ^ 2 -
            (√3 / 2) * S ^ 3 * r + √3 ^ 2 * S ^ 4 / 16 := by rw [hr3_sq, hr_sq]; ring
      _ = (2 * √3 * h - S * r + √3 * S ^ 2 / 4) ^ 2 := by ring
  have hnn : 0 ≤ (2 * √3 * h - S * r + √3 * S ^ 2 / 4) ^ 2 := sq_nonneg _
  linarith

/-- Universal `(B1)` and `(B2)` lower bounds in Subcase 4B (`Δ ∈ (0, 0.90]`, `X_M ≥ h^*(S)`). -/
private lemma ytree_B1_B2 {Δ S XM : ℝ} (hΔ0 : 0 < Δ) (hΔ90 : Δ < 9 / 10)
    (hS_lo : Δ - Δ ^ 3 / 24 ≤ S) (hS_hi : S ≤ Δ)
    (hYtree : S * √(1 - S ^ 2 / 16) / (2 * √3) - S ^ 2 / 8 ≤ XM) :
    XM - (1 - √3 / 2) * Δ + Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 ≤
      XM + (√3 / 2) * S * √(1 - S ^ 2 / 16) + S ^ 2 / 8 - Δ ∧
    (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 ≤
      XM + (√3 / 2) * S * √(1 - S ^ 2 / 16) + S ^ 2 / 8 - Δ := by
  have hΔ2_le1 : Δ ^ 2 ≤ 1 := by nlinarith only [hΔ0, hΔ90]
  have hΔ3 : 0 ≤ Δ ^ 3 := by positivity
  have hS0 : 0 < S := by
    have : 0 < 1 - Δ ^ 2 / 24 := by nlinarith only [hΔ0, hΔ90]
    nlinarith only [hS_lo, this, hΔ0]
  have hr_ge : 1 - (32 / 1000 : ℝ) * Δ ^ 2 ≤ √(1 - S ^ 2 / 16) := by
    rw [Real.le_sqrt (by nlinarith only [hΔ0, hΔ90]) (by nlinarith only [hS0, hS_hi, hΔ90])]
    have hS2 : S ^ 2 ≤ Δ ^ 2 := by nlinarith only [hS0, hS_hi]
    have hΔ4 : Δ ^ 4 ≤ (9 / 10 : ℝ) ^ 2 * Δ ^ 2 := by
      have hsq : Δ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ90]
      nlinarith only [hsq, sq_nonneg Δ]
    nlinarith only [hS2, hΔ4, sq_nonneg Δ]
  have hS_r : Δ - (74 / 1000 : ℝ) * Δ ^ 3 ≤ S * √(1 - S ^ 2 / 16) := by
    have h1 : (Δ - Δ ^ 3 / 24) * (1 - (32 / 1000 : ℝ) * Δ ^ 2) ≤ S * √(1 - S ^ 2 / 16) :=
      mul_le_mul hS_lo hr_ge (by nlinarith only [hΔ0, hΔ90]) hS0.le
    have hΔ5 : 0 ≤ (32 / 24000 : ℝ) * Δ ^ 5 := by positivity
    nlinarith only [h1, hΔ5, hΔ3]
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : √3 < 1732051 / 1000000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have hS2 : Δ ^ 2 / 8 - (1 / 96 : ℝ) * Δ ^ 4 ≤ S ^ 2 / 8 := by
      have hnn : 0 ≤ Δ - Δ ^ 3 / 24 := by nlinarith only [hΔ0, hΔ2_le1]
      have h1 : (Δ - Δ ^ 3 / 24) ^ 2 ≤ S ^ 2 := by nlinarith only [hS_lo, hnn]
      have hΔ6 : 0 ≤ Δ ^ 6 / 576 := by positivity
      nlinarith only [h1, hΔ6]
    have hΔ4 : Δ ^ 4 ≤ (9 / 10 : ℝ) * Δ ^ 3 := by nlinarith only [hΔ90, hΔ3]
    nlinarith only [hS_r, hS2, hΔ4, hΔ3, hrt3_lo, hrt3_hi]
  · have hsum : (2 / √3) * (S * √(1 - S ^ 2 / 16)) ≤ XM + (√3 / 2) * S * √(1 - S ^ 2 / 16) + S ^ 2 / 8 := by
      have hid : 1 / (2 * √3) + √3 / 2 = 2 / √3 := by
        have hne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp; nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have h1 : S * √(1 - S ^ 2 / 16) / (2 * √3) + (√3 / 2) * S * √(1 - S ^ 2 / 16) =
          (1 / (2 * √3) + √3 / 2) * (S * √(1 - S ^ 2 / 16)) := by ring
      rw [hid] at h1
      linarith
    have h2r_lo : (11547 / 10000 : ℝ) ≤ 2 / √3 := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2r_hi : 2 / √3 ≤ 11548 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpos_sr : 0 ≤ Δ - (74 / 1000 : ℝ) * Δ ^ 3 := by nlinarith only [hΔ0, hΔ2_le1]
    nlinarith only [hsum, hS_r, h2r_lo, h2r_hi, hΔ0, hΔ3, hpos_sr]

/-! ### 2. Auxiliary `muBar` and `c064` Bounds for Subcase 4B -/

private lemma muBar_ge_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ psi0) :
    x ^ 2 / 4 + (5 / 48 : ℝ) * x ^ 4 ≤ muBar x := by
  rw [muBar_eq_sec_of_le_psi0 hx]
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
  suffices h : x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 ≤ 1 / Real.cos x - 1 by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ hcx]
  have hc4 := cos_le_poly4 hx0
  have hpos : 0 ≤ x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 + 1 := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx, psi0_bounds.2]
  have hprod : (x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 + 1) * (1 - x ^ 2 / 2 + x ^ 4 / 24) ≤ 1 := by
    have hid : 1 - (x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 + 1) * (1 - x ^ 2 / 2 + x ^ 4 / 24) =
        x ^ 6 * (1 / 12 - (5 / 576 : ℝ) * x ^ 2) := by ring
    have hfac : 0 ≤ 1 / 12 - (5 / 576 : ℝ) * x ^ 2 := by nlinarith only [hx2]
    nlinarith only [hid, hfac, show 0 ≤ x ^ 6 by positivity]
  nlinarith only [hc4, hpos, hprod]

/-- Second-order Taylor lower bound for `muBar` on `[0, psi0]`:
    `muBar (x + t) - muBar x ≥ (sin x / (2 cos² x)) * t + t² / 4`. -/
private lemma muBar_taylor_lb {x t : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (hxt : x + t ≤ psi0) :
    (Real.sin x / (2 * Real.cos x ^ 2)) * t + t ^ 2 / 4 ≤ muBar (x + t) - muBar x := by
  rw [muBar_eq_sec_of_le_psi0 hxt, muBar_eq_sec_of_le_psi0 (by linarith)]
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  let g : ℝ → ℝ := fun y => (1 / Real.cos y - 1) / 2 - (1 / Real.cos x - 1) / 2 -
    (Real.sin x / (2 * Real.cos x ^ 2)) * (y - x) - (y - x) ^ 2 / 4
  let g' : ℝ → ℝ := fun y => Real.sin y / (2 * Real.cos y ^ 2) - Real.sin x / (2 * Real.cos x ^ 2) - (y - x) / 2
  have hgd1 : ∀ y ∈ Set.Icc x (x + t), HasDerivAt g (g' y) y := fun y hy => by
    have hcy : Real.cos y ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, psi0_bounds.2, Real.pi_gt_three]⟩)
    have hinv : HasDerivAt (fun z : ℝ => 1 / Real.cos z) (Real.sin y / Real.cos y ^ 2) y := by
      have h := (Real.hasDerivAt_cos y).fun_inv hcy
      convert h using 1
      · ext z; simp [one_div]
      · ring
    have hsq : HasDerivAt (fun z : ℝ => (z - x) ^ 2 / 4) ((y - x) / 2) y := by
      have h := (((hasDerivAt_id' y).sub_const x).pow 2).div_const 4
      convert h using 1; ring
    have hlin : HasDerivAt (fun z : ℝ => (Real.sin x / (2 * Real.cos x ^ 2)) * (z - x)) (Real.sin x / (2 * Real.cos x ^ 2)) y := by
      simpa using ((hasDerivAt_id' y).sub_const x).const_mul _
    convert (((hinv.sub_const 1).div_const 2).sub_const _ |>.sub hlin).sub hsq using 1
    dsimp [g']; ring
  have hgd2 : ∀ y ∈ Set.Icc x (x + t), HasDerivAt g' ((1 + Real.sin y ^ 2) / (2 * Real.cos y ^ 3) - 1 / 2) y := fun y hy => by
    have hcy : Real.cos y ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, psi0_bounds.2, Real.pi_gt_three]⟩)
    have hden_d : HasDerivAt (fun z : ℝ => 2 * Real.cos z ^ 2) (-4 * Real.cos y * Real.sin y) y := by
      convert ((Real.hasDerivAt_cos y).pow 2).const_mul 2 using 1; ring
    have hA : HasDerivAt (fun z : ℝ => Real.sin z / (2 * Real.cos z ^ 2))
        ((1 + Real.sin y ^ 2) / (2 * Real.cos y ^ 3)) y := by
      convert (Real.hasDerivAt_sin y).div hden_d (by positivity) using 1
      have hpyth : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith only [Real.sin_sq_add_cos_sq y]
      field_simp; rw [hpyth]; ring
    have hB : HasDerivAt (fun z : ℝ => (z - x) / 2) (1 / 2) y := by simpa using ((hasDerivAt_id' y).sub_const x).div_const 2
    exact (hA.sub_const _).sub hB
  have hg'_mono : MonotoneOn g' (Set.Icc x (x + t)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x (x + t))
      (fun y hy => (hgd2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hgd2 y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy; have hy' := interior_subset hy
    rw [(hgd2 y hy').deriv, sub_nonneg, div_le_div_iff₀ (by norm_num) (by
      have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy'.1, Real.pi_pos], by linarith [hy'.2, psi0_bounds.2, Real.pi_gt_three]⟩
      positivity)]
    have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy'.1, Real.pi_pos], by linarith [hy'.2, psi0_bounds.2, Real.pi_gt_three]⟩
    have hc3 : Real.cos y ^ 3 ≤ 1 := by
      have hsq : Real.cos y ^ 2 ≤ 1 := by nlinarith only [hcy, Real.cos_le_one y]
      nlinarith only [hcy, Real.cos_le_one y, hsq]
    nlinarith only [hc3, sq_nonneg (Real.sin y)]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + t)
    (fun y hy => (hgd1 y hy).continuousAt.continuousWithinAt) (fun y hy => hgd1 y ⟨hy.1.le, hy.2.le⟩)
  have hg'0 : g' x = 0 := by dsimp [g']; ring
  have hgc : 0 ≤ g' c := by rw [← hg'0]; exact hg'_mono ⟨le_rfl, by linarith⟩ ⟨hc.1.le, hc.2.le⟩ hc.1.le
  have hg0 : g x = 0 := by dsimp [g]; ring
  rw [hg0, sub_zero, show x + t - x = t by ring, eq_div_iff (ne_of_gt htpos)] at hslope
  dsimp [g] at hslope; rw [show x + t - x = t by ring] at hslope
  nlinarith only [hslope, hgc, htpos]

/-- Concave-chord upper bound `c064 u ≤ 0.16272 u - 0.02543` on `[0.2356, 0.3013]`. -/
private lemma c064_le_chord_bridge {u : ℝ} (h1 : (589 / 2500 : ℝ) ≤ u) (h2 : u ≤ 3013 / 10000) :
    c064 u ≤ (16272 / 100000 : ℝ) * u - 2543 / 100000 := by
  set x1 : ℝ := 589 / 2500 with hx1_def
  set x2 : ℝ := 3013 / 10000 with hx2_def
  have hF1 : (445398 / 1000000 : ℝ) ≤ Fmaster x1 := by
    have h := Fmaster_ge_g1 (t := x1) ⟨by rw [hx1_def]; norm_num, by rw [hx1_def]; norm_num⟩
    unfold g1Func at h
    rw [hx1_def] at h ⊢
    have hs := sin_le_poly9 (x := (589 / 2500 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (589 / 2500 : ℝ)) (by norm_num)
    have hsn : 0 ≤ Real.sin (589 / 2500 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hc1 : Real.cos (589 / 2500 : ℝ) ≤ 1 := Real.cos_le_one _
    norm_num at hs hc
    nlinarith only [h, hs, hc, hsn, hc1]
  have hF2 : (555421 / 1000000 : ℝ) ≤ Fmaster x2 := by
    have h := Fmaster_ge_Phi0 (t := x2) (by rw [hx2_def]; norm_num)
    unfold Phi0Func at h
    rw [hx2_def] at h ⊢
    rw [ite_eq_left_iff.mpr (fun h' => absurd (by linarith [psi0_bounds.1] : (3013 / 10000 : ℝ) ≤ psi0) h')] at h
    have hc := poly10_le_cos (x := (3013 / 10000 : ℝ)) (by norm_num); norm_num at hc
    have hsec : 1 / Real.cos (3013 / 10000 : ℝ) ≤ 1047179 / 1000000 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  set a := (x2 - u) / (x2 - x1)
  set b := (u - x1) / (x2 - x1)
  have hdx : (0 : ℝ) < x2 - x1 := by rw [hx1_def, hx2_def]; norm_num
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hdx.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hdx.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt hdx]; ring
  have hcomb : a * x1 + b * x2 = u := by dsimp [a, b]; field_simp [ne_of_gt hdx]; ring
  have hconc := Fmaster_concave.2 (by rw [hx1_def]; norm_num : (0 : ℝ) ≤ x1) (by rw [hx2_def]; norm_num : (0 : ℝ) ≤ x2) ha0 hb0 hab
  simp only [smul_eq_mul, hcomb] at hconc
  have hFm_lb : (167456 / 100000 : ℝ) * u + 5086 / 100000 ≤ Fmaster u := by
    have h1' : a * (445398 / 1000000 : ℝ) + b * (555421 / 1000000 : ℝ) ≤ Fmaster u := by
      nlinarith only [hconc, hF1, hF2, ha0, hb0]
    have hL1 : (167456 / 100000 : ℝ) * x1 + 5086 / 100000 ≤ 445398 / 1000000 := by rw [hx1_def]; norm_num
    have hL2 : (167456 / 100000 : ℝ) * x2 + 5086 / 100000 ≤ 555421 / 1000000 := by rw [hx2_def]; norm_num
    have h2' : (167456 / 100000 : ℝ) * u + 5086 / 100000 ≤ a * (445398 / 1000000 : ℝ) + b * (555421 / 1000000 : ℝ) := by
      have hid : (167456 / 100000 : ℝ) * (a * x1 + b * x2) + (5086 / 100000 : ℝ) * (a + b) =
          a * ((167456 / 100000 : ℝ) * x1 + 5086 / 100000) +
          b * ((167456 / 100000 : ℝ) * x2 + 5086 / 100000) := by ring
      rw [hcomb, hab, mul_one] at hid
      nlinarith only [hid, hL1, hL2, ha0, hb0]
    linarith
  have hu0 : 0 ≤ u := by rw [hx1_def] at h1; linarith
  have hFm_le : Fmaster u ≤ 128 / 100 := by
    rw [hx2_def] at h2
    linarith [Fmaster_le_two_mul hu0]
  unfold c064 phi064 phiMaster
  rw [min_eq_left (by linarith)]
  linarith

/-- Key `muBar` slope/minimum inequality for Subcase 4B(i):
    for `u ∈ [0.164, 0.40]` and `t ≥ 0`, `c064 u ≤ muBar (u + t) - (1 - √3 / 2) * t`. -/
private lemma sub4B_muBar_shift {u t : ℝ} (hu1 : (164 / 1000 : ℝ) ≤ u) (hu2 : u ≤ 4 / 10) (ht : 0 ≤ t) :
    c064 u ≤ muBar (u + t) - (1 - √3 / 2) * t := by
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : √3 < 1732051 / 1000000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinc : ∀ x y : ℝ, (254 / 1000 : ℝ) ≤ x → x ≤ y →
      muBar x - (1 - √3 / 2) * x ≤ muBar y - (1 - √3 / 2) * y := by
    intro x y hx hxy
    have hseg1 : ∀ a b : ℝ, (254 / 1000 : ℝ) ≤ a → a ≤ b → b ≤ psi0 →
        muBar a - (1 - √3 / 2) * a ≤ muBar b - (1 - √3 / 2) * b := fun a b ha hab hb => by
      rw [muBar_eq_sec_of_le_psi0 (le_trans hab hb), muBar_eq_sec_of_le_psi0 hb]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      let f : ℝ → ℝ := fun z => (1 / Real.cos z - 1) / 2 - (1 - √3 / 2) * z
      have hdiff : ∀ z ∈ Set.Icc a b, HasDerivAt f (Real.sin z / (2 * Real.cos z ^ 2) - (1 - √3 / 2)) z := fun z hz => by
        have hcz : Real.cos z ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2, psi0_bounds.2, Real.pi_gt_three]⟩)
        have hinv : HasDerivAt (fun w : ℝ => 1 / Real.cos w) (Real.sin z / Real.cos z ^ 2) z := by
          have h := (Real.hasDerivAt_cos z).fun_inv hcz
          convert h using 1
          · ext w; simp [one_div]
          · ring
        convert ((hinv.sub_const 1).div_const 2).sub (by simpa using (hasDerivAt_id' z).const_mul (1 - √3 / 2)) using 1
        ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt
        (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt) (fun z hz => hdiff z ⟨hz.1.le, hz.2.le⟩)
      have hsc : (2512 / 10000 : ℝ) ≤ Real.sin c := by
        have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩ (by linarith [hc.1] : (127 / 500 : ℝ) ≤ c)
        have hp := sub_cube_le_sin (x := (127 / 500 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hcc_le : Real.cos c ≤ 968 / 1000 := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [hc.1], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩ (by linarith [hc.1] : (127 / 500 : ℝ) ≤ c)
        have hp := cos_le_poly4 (x := (127 / 500 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hcc_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
      have hder : 0 ≤ Real.sin c / (2 * Real.cos c ^ 2) - (1 - √3 / 2) := by
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have hcsq : Real.cos c ^ 2 ≤ (968 / 1000 : ℝ) ^ 2 := by nlinarith only [hcc_pos, hcc_le]
        nlinarith only [hsc, hcsq, hrt3_lo]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      dsimp [f] at hslope; nlinarith only [hslope, hder, hlt]
    have hseg2 : ∀ a b : ℝ, psi0 ≤ a → a ≤ b →
        muBar a - (1 - √3 / 2) * a ≤ muBar b - (1 - √3 / 2) * b := fun a b ha hab => by
      have hma : muBar a = (a - bSuper) / 2 := by
        rcases eq_or_lt_of_le ha with rfl | hgt
        · rw [muBar_eq_sec_of_le_psi0 le_rfl]; unfold bSuper; ring
        · exact muBar_eq_lin_of_ge_psi0 hgt
      have hmb : muBar b = (b - bSuper) / 2 := by
        rcases eq_or_lt_of_le (le_trans ha hab) with rfl | hgt
        · rw [muBar_eq_sec_of_le_psi0 le_rfl]; unfold bSuper; ring
        · exact muBar_eq_lin_of_ge_psi0 hgt
      rw [hma, hmb]; nlinarith only [hab, hrt3_lo]
    rcases le_or_gt y psi0 with hy | hy
    · exact hseg1 x y hx hxy hy
    · rcases le_or_gt x psi0 with hx2 | hx2
      · exact le_trans (hseg1 x psi0 hx hx2 le_rfl) (hseg2 psi0 y le_rfl hy.le)
      · exact hseg2 x y hx2.le hxy
  rcases le_or_gt (254 / 1000 : ℝ) u with hu254 | hu254
  · have h1 := hinc u (u + t) hu254 (by linarith)
    have hc := c064_le_muBar_of_le_uCap (u := u) (by linarith) (by linarith [uCap_bounds.1])
    linarith
  · have hmin_all : ∀ x : ℝ, 0 ≤ x → -(1747 / 100000 : ℝ) ≤ muBar x - (1 - √3 / 2) * x := by
      intro x hx0
      rcases le_or_gt x psi0 with hx1 | hx1
      · have hq := muBar_ge_quartic hx0 hx1
        have hpos : 0 ≤ x ^ 2 / 4 + (5 / 48 : ℝ) * x ^ 4 - (133975 / 1000000 : ℝ) * x + 1747 / 100000 := by
          have hx4 : (5 / 48 : ℝ) * (254 / 1000 : ℝ) ^ 4 + (5 / 12 : ℝ) * (254 / 1000 : ℝ) ^ 3 * (x - 254 / 1000) ≤ (5 / 48 : ℝ) * x ^ 4 := by
            have hd4 : (5 / 48 : ℝ) * x ^ 4 - ((5 / 48 : ℝ) * (254 / 1000 : ℝ) ^ 4 + (5 / 12 : ℝ) * (254 / 1000 : ℝ) ^ 3 * (x - 254 / 1000)) =
                (5 / 48 : ℝ) * (x - 254 / 1000) ^ 2 * (x ^ 2 + (508 / 1000 : ℝ) * x + 3 * (254 / 1000 : ℝ) ^ 2) := by ring
            have hnn : 0 ≤ (5 / 48 : ℝ) * (x - 254 / 1000) ^ 2 * (x ^ 2 + (508 / 1000 : ℝ) * x + 3 * (254 / 1000 : ℝ) ^ 2) :=
              mul_nonneg (by positivity) (by nlinarith only [hx0, sq_nonneg x])
            linarith
          have hquad : 0 ≤ x ^ 2 / 4 + ((5 / 48 : ℝ) * (254 / 1000 : ℝ) ^ 4 + (5 / 12 : ℝ) * (254 / 1000 : ℝ) ^ 3 * (x - 254 / 1000)) -
              (133975 / 1000000 : ℝ) * x + 1747 / 100000 := by
            nlinarith only [sq_nonneg (x - 2543 / 10000)]
          linarith
        nlinarith only [hq, hpos, hx0, hrt3_lo]
      · have h1 := hinc psi0 x (by linarith [psi0_bounds.1]) hx1.le
        have hq := muBar_ge_quartic (by linarith [psi0_bounds.1]) le_rfl
        have hpsi_val : -(1747 / 100000 : ℝ) ≤ psi0 ^ 2 / 4 + (5 / 48 : ℝ) * psi0 ^ 4 - (1 - √3 / 2) * psi0 := by
          have hp := psi0_bounds
          have hp2 : (666239 / 1000000 : ℝ) ^ 2 ≤ psi0 ^ 2 := by nlinarith only [hp.1]
          have hp4 : (666239 / 1000000 : ℝ) ^ 4 ≤ psi0 ^ 4 := by nlinarith only [hp2]
          nlinarith only [hp.1, hp.2, hp2, hp4, hrt3_lo]
        linarith
    have hm_ut := hmin_all (u + t) (by linarith)
    have hc_u := c064_le_cube (by linarith) hu2
    have hcub : u ^ 3 ≤ (133974 / 1000000 : ℝ) * u - 1747 / 100000 := by
      have hprod : 0 ≤ (254 / 1000 - u) * (u - 164 / 1000) * (u + 418 / 1000) := by
        have h1 : 0 ≤ 254 / 1000 - u := by linarith
        have h2 : 0 ≤ u - 164 / 1000 := by linarith
        have h3 : 0 ≤ u + 418 / 1000 := by linarith
        positivity
      have hid : (133974 / 1000000 : ℝ) * u - 1747 / 100000 - u ^ 3 =
          (254 / 1000 - u) * (u - 164 / 1000) * (u + 418 / 1000) +
          ((11349 / 125000000 : ℝ) + (453 / 500000 : ℝ) * (u - 164 / 1000)) := by ring
      nlinarith only [hprod, hid, hu1]
    nlinarith only [hm_ut, hc_u, hcub, hrt3_hi, hu1]

/-! ### 3. Factored Subcase 4B Branch Lemmas -/

/-- Subcase 4B(ii): `α ≤ β < 0.164`. -/
private lemma sub4B_case_ii {Δ α β Δ1 Δ2 P : ℝ}
    (hΔ0 : 0 < Δ) (hΔ90 : Δ < 9 / 10)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hα164 : α < 164 / 1000) (hβ164 : β < 164 / 1000) (hα_half : β / 2 < α)
    (hΔ1_pos : 0 < Δ1) (hΔ2_pos' : 0 < Δ2) (hΔ_sum : Δ1 + Δ2 = Δ)
    (hB1 : Mfunc (α + Δ1) (β + Δ2) - (1 - √3 / 2) * Δ + Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 ≤ P)
    (hB2 : (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 ≤ P) :
    c064 α + c064 β ≤ P := by
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hΔ2_pos : 0 ≤ Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 := by
    have : 0 ≤ 1 / 8 - (74 / 1000 : ℝ) * Δ := by linarith
    have := mul_nonneg (sq_nonneg Δ) this; linarith
  have hc_ub : c064 α + c064 β ≤ α ^ 3 + β ^ 3 := by
    linarith [c064_le_cube (u := α) hα0 (by linarith), c064_le_cube (u := β) (by linarith) (by linarith)]
  rcases le_or_gt (6 / 100 : ℝ) Δ with hΔ60 | hΔ60
  · have hB2_lb : (89 / 10000 : ℝ) ≤ (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 := by
      rcases le_or_gt Δ (25 / 100 : ℝ) with h1 | h1
      · have hsq : Δ ^ 2 ≤ (25 / 100 : ℝ) ^ 2 := by nlinarith only [hΔ0, h1]
        have hfac : (149 / 1000 : ℝ) ≤ 1547 / 10000 - (86 / 1000 : ℝ) * Δ ^ 2 := by nlinarith only [hsq]
        nlinarith only [hfac, hΔ60]
      · have hsq : Δ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ90]
        have hfac : (85 / 1000 : ℝ) ≤ 1547 / 10000 - (86 / 1000 : ℝ) * Δ ^ 2 := by nlinarith only [hsq]
        nlinarith only [hfac, h1]
    have ha3 : α ^ 3 ≤ (164 / 1000 : ℝ) ^ 3 := by
      have hsq : α ^ 2 ≤ (164 / 1000 : ℝ) ^ 2 := by nlinarith only [hα0, hα164]
      nlinarith only [hα0, hα164, hsq]
    have hb3 : β ^ 3 ≤ (164 / 1000 : ℝ) ^ 3 := by
      have hsq : β ^ 2 ≤ (164 / 1000 : ℝ) ^ 2 := by nlinarith only [hα0, hαβ, hβ164]
      nlinarith only [hα0, hαβ, hβ164, hsq]
    nlinarith only [hB2, hB2_lb, hc_ub, ha3, hb3]
  · have hB2_lin : (154 / 1000 : ℝ) * Δ ≤ P := by
      have hsq : Δ ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ60]
      nlinarith only [hB2, hsq, hΔ0]
    rcases le_or_gt (α ^ 3 + β ^ 3) ((154 / 1000 : ℝ) * Δ) with hwin | hΔc
    · linarith
    · have hXM_lb : (1 / 4 : ℝ) * ((α + Δ1) ^ 2 + (β + Δ2) ^ 2) ≤ Mfunc (α + Δ1) (β + Δ2) := by
        have hsep := cor_B_6_uncapped_sep (α + Δ1) (β + Δ2) (by linarith) (by linarith)
        have h1 := muBar_ge_quartic (x := α + Δ1) (by linarith) (by linarith [psi0_bounds.1])
        have h2 := muBar_ge_quartic (x := β + Δ2) (by linarith) (by linarith [psi0_bounds.1])
        have hp1 : 0 ≤ (5 / 48 : ℝ) * (α + Δ1) ^ 4 := by positivity
        have hp2 : 0 ≤ (5 / 48 : ℝ) * (β + Δ2) ^ 4 := by positivity
        linarith
      have hB1_lin : (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) - (134 / 1000 - (1 / 2 : ℝ) * α) * Δ ≤ P := by
        have h1 : (α + Δ1) ^ 2 + (β + Δ2) ^ 2 ≥ α ^ 2 + β ^ 2 + 2 * α * Δ := by
          have hid : (α + Δ1) ^ 2 + (β + Δ2) ^ 2 - (α ^ 2 + β ^ 2 + 2 * α * (Δ1 + Δ2)) =
              2 * (β - α) * Δ2 + Δ1 ^ 2 + Δ2 ^ 2 := by ring
          rw [hΔ_sum] at hid
          have hnn : 0 ≤ 2 * (β - α) * Δ2 + Δ1 ^ 2 + Δ2 ^ 2 := by nlinarith only [hαβ, hΔ2_pos', sq_nonneg Δ1, sq_nonneg Δ2]
          linarith
        nlinarith only [hB1, hΔ2_pos, hXM_lb, h1, hrt3_lo, hΔ0]
      have hβpos : 0 < β := by linarith
      set r := α / β with hr_def
      have hr_lo : (1 / 2 : ℝ) ≤ r := by rw [hr_def, le_div_iff₀ hβpos]; linarith
      have hr_hi : r ≤ 1 := (div_le_one hβpos).mpr hαβ
      have hα_eq : α = r * β := by rw [hr_def, div_mul_cancel₀ _ (ne_of_gt hβpos)]
      have hcoeff_pos : 0 ≤ 134 / 1000 - (1 / 2 : ℝ) * α := by linarith
      have hΔ_ub : Δ < (α ^ 3 + β ^ 3) / (154 / 1000) := by rw [lt_div_iff₀ (by norm_num)]; linarith
      have hsub : (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) - (134 / 1000 - (1 / 2 : ℝ) * α) * ((α ^ 3 + β ^ 3) / (154 / 1000)) ≥ α ^ 3 + β ^ 3 := by
        suffices hmul : 0 ≤ (1 / 4 : ℝ) * (1 + r ^ 2) - β * (1 + r ^ 3) * (1 + (134 / 1000 - (1 / 2 : ℝ) * r * β) / (154 / 1000)) by
          have h1 : (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) - (134 / 1000 - (1 / 2 : ℝ) * α) * ((α ^ 3 + β ^ 3) / (154 / 1000)) - (α ^ 3 + β ^ 3) =
              β ^ 2 * ((1 / 4 : ℝ) * (1 + r ^ 2) - β * (1 + r ^ 3) * (1 + (134 / 1000 - (1 / 2 : ℝ) * r * β) / (154 / 1000))) := by
            rw [hα_eq]; ring
          have := mul_nonneg (sq_nonneg β) hmul; linarith
        have hβ_fac : β * (1 + (134 / 1000 - (1 / 2 : ℝ) * r * β) / (154 / 1000)) ≤
            (30672 / 100000 : ℝ) - (8732 / 100000 : ℝ) * r := by
          have h1 : 1 + (134 / 1000 : ℝ) / (154 / 1000) ≤ 18702 / 10000 := by norm_num
          have h2 : (32467 / 10000 : ℝ) ≤ (1 / 2 : ℝ) / (154 / 1000) := by norm_num
          have h3 : β * (18702 / 10000 - (32467 / 10000 : ℝ) * r * β) ≤
              (164 / 1000 : ℝ) * (18702 / 10000 - (32467 / 10000 : ℝ) * r * (164 / 1000)) := by
            have hdiff : (164 / 1000 : ℝ) * (18702 / 10000 - (32467 / 10000 : ℝ) * r * (164 / 1000)) -
                β * (18702 / 10000 - (32467 / 10000 : ℝ) * r * β) =
                (164 / 1000 - β) * (18702 / 10000 - (32467 / 10000 : ℝ) * r * (164 / 1000 + β)) := by ring
            have hfac : 0 ≤ 18702 / 10000 - (32467 / 10000 : ℝ) * r * (164 / 1000 + β) := by
              have hrb : r * (164 / 1000 + β) ≤ 328 / 1000 := by nlinarith only [hr_lo, hr_hi, hβpos, hβ164]
              nlinarith only [hrb]
            nlinarith only [hdiff, hfac, hβ164]
          have h4 : (164 / 1000 : ℝ) * (18702 / 10000 - (32467 / 10000 : ℝ) * r * (164 / 1000)) ≤
              (30672 / 100000 : ℝ) - (8732 / 100000 : ℝ) * r := by linarith
          have hrβ : 0 ≤ r * β := by positivity
          have hstep : β * (1 + (134 / 1000 - (1 / 2 : ℝ) * r * β) / (154 / 1000)) ≤
              β * (18702 / 10000 - (32467 / 10000 : ℝ) * r * β) := by
            have hrew : 1 + (134 / 1000 - (1 / 2 : ℝ) * r * β) / (154 / 1000) =
                (1 + (134 / 1000 : ℝ) / (154 / 1000)) - ((1 / 2 : ℝ) / (154 / 1000)) * (r * β) := by ring
            nlinarith only [hrew, h1, h2, hrβ, hβpos]
          linarith
        have hpoly_r : 0 ≤ (1 / 4 : ℝ) * (1 + r ^ 2) - (1 + r ^ 3) * ((30672 / 100000 : ℝ) - (8732 / 100000 : ℝ) * r) := by
          set d := r - 1 / 2 with hd_def
          have hd0 : 0 ≤ d := by linarith
          have hd_le : d ≤ 1 / 2 := by linarith
          have hid : (1 / 4 : ℝ) * (1 + (1 / 2 + d) ^ 2) - (1 + (1 / 2 + d) ^ 3) * ((30672 / 100000 : ℝ) - (8732 / 100000 : ℝ) * (1 / 2 + d)) =
              (6623 / 400000 : ℝ) + (7547 / 50000 : ℝ) * d - (791 / 10000 : ℝ) * d ^ 2 -
              (1651 / 12500 : ℝ) * d ^ 3 + (2183 / 25000 : ℝ) * d ^ 4 := by ring
          have hrew : r = 1 / 2 + d := by linarith
          rw [hrew, hid]
          have hq : 0 ≤ (7547 / 50000 : ℝ) - (791 / 10000 : ℝ) * d - (1651 / 12500 : ℝ) * d ^ 2 := by
            nlinarith only [hd0, hd_le]
          have h1 := mul_nonneg hd0 hq
          have h2 : 0 ≤ (2183 / 25000 : ℝ) * d ^ 4 := by positivity
          linarith
        have h1r3 : 0 ≤ 1 + r ^ 3 := by positivity
        nlinarith only [hβ_fac, hpoly_r, h1r3]
      nlinarith only [hB1_lin, hcoeff_pos, hΔ_ub, hsub, hc_ub]

/-- Subcase 4B(iii)a, `β ∈ [0.164, 0.20]`. -/
private lemma sub4B_case_iii_a_le20 {Δ α β Δ1 Δ2 P : ℝ}
    (hΔ0 : 0 < Δ) (hΔ22 : Δ < 22 / 100)
    (hα0 : 0 ≤ α) (hα164 : α < 164 / 1000) (hβ164 : (164 / 1000 : ℝ) ≤ β) (hβ20 : β ≤ 2 / 10)
    (hΔ1_pos : 0 < Δ1) (hΔ2_pos' : 0 < Δ2) (hΔ_sum : Δ1 + Δ2 = Δ)
    (hB1 : Mfunc (α + Δ1) (β + Δ2) - (1 - √3 / 2) * Δ + Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 ≤ P)
    (hcomb_b : (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) ≤ P) :
    c064 α + c064 β ≤ P := by
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hΔ2_1087 : (1087 / 10000 : ℝ) * Δ ^ 2 ≤ Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 := by
    have h1 : (1087 / 10000 : ℝ) ≤ 1 / 8 - (74 / 1000 : ℝ) * Δ := by linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Δ); linarith
  rcases le_or_gt α (14 / 100 : ℝ) with hα14 | hα14
  · have hcα14 : c064 α ≤ (14 / 100 : ℝ) ^ 3 := by
      have h1 := c064_le_cube (u := α) hα0 (by linarith)
      have hsq : α ^ 2 ≤ (14 / 100 : ℝ) ^ 2 := by nlinarith only [hα0, hα14]
      nlinarith only [h1, hα0, hα14, hsq]
    have hcβ := c064_le_cube (u := β) (by linarith) (by linarith)
    have hrat : (14 / 100 : ℝ) ^ 3 + β ^ 3 ≤ (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) := by
      rw [le_div_iff₀ (by linarith : 0 < 284 / 1000 - (2435 / 10000 : ℝ) * β)]
      set d := β - 164 / 1000 with hd_def
      have hd0 : 0 ≤ d := by linarith
      have hd_le : d ≤ 36 / 1000 := by linarith
      have hid : (7305 / 100000 : ℝ) * (164 / 1000 + d) ^ 2 -
          ((14 / 100 : ℝ) ^ 3 + (164 / 1000 + d) ^ 3) * (284 / 1000 - (2435 / 10000 : ℝ) * (164 / 1000 + d)) =
          (853414991 / 3906250000000 : ℝ) + d * ((187794733 / 31250000000 : ℝ) -
          (855717 / 31250000 : ℝ) * d - (15533 / 125000 : ℝ) * d ^ 2) + (487 / 2000 : ℝ) * d ^ 4 := by ring
      have hrew : β = 164 / 1000 + d := by linarith
      rw [hrew]
      have hq : 0 ≤ (187794733 / 31250000000 : ℝ) - (855717 / 31250000 : ℝ) * d - (15533 / 125000 : ℝ) * d ^ 2 := by
        nlinarith only [hd0, hd_le]
      have h1 := mul_nonneg hd0 hq
      have h2 : 0 ≤ (487 / 2000 : ℝ) * d ^ 4 := by positivity
      linarith
    linarith
  · set γ0 := (α + β) / 2 with hγ0_def
    set σ := (β - α) / 2 with hσ_def
    have hγ0_lo : (152 / 1000 : ℝ) ≤ γ0 := by linarith
    have hγ0_hi : γ0 ≤ 182 / 1000 := by linarith
    have hσ0 : 0 ≤ σ := by linarith
    have hσ_le : σ ≤ 3 / 100 := by linarith
    have hc_sum : c064 α + c064 β ≤ 2 * γ0 ^ 3 + (54 / 10000 : ℝ) * γ0 := by
      have ha := c064_le_cube (u := α) hα0 (by linarith)
      have hb := c064_le_cube (u := β) (by linarith) (by linarith)
      have hid : α ^ 3 + β ^ 3 = 2 * γ0 ^ 3 + 6 * γ0 * σ ^ 2 := by rw [hγ0_def, hσ_def]; ring
      have hσ2 : σ ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by nlinarith only [hσ0, hσ_le]
      nlinarith only [ha, hb, hid, hσ2, hγ0_lo]
    have hXM_g0 : (1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 ≤ Mfunc (α + Δ1) (β + Δ2) := by
      have hw_eq : (α + Δ1 + (β + Δ2)) / 2 = γ0 + Δ / 2 := by rw [hγ0_def, ← hΔ_sum]; ring
      have hM_sec := (lem_B_1_M_dual.1 (α + Δ1) (β + Δ2) (by linarith) (by linarith [Real.pi_gt_three])
        (by linarith) (by linarith [Real.pi_gt_three])).2 (by rw [hw_eq]; linarith [Real.pi_gt_three])
      rw [hw_eq] at hM_sec
      have hcx : 0 < Real.cos (γ0 + Δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hsec : (1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 ≤ 1 / Real.cos (γ0 + Δ / 2) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hcx]
        have hc4 := cos_le_poly4 (x := γ0 + Δ / 2) (by linarith)
        have hpos : 0 ≤ (1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 + 1 := by positivity
        have hprod : ((1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 + 1) * (1 - (γ0 + Δ / 2) ^ 2 / 2 + (γ0 + Δ / 2) ^ 4 / 24) ≤ 1 := by
          have hid : 1 - ((1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 + 1) * (1 - (γ0 + Δ / 2) ^ 2 / 2 + (γ0 + Δ / 2) ^ 4 / 24) =
              (γ0 + Δ / 2) ^ 4 * (5 / 24 - (1 / 48 : ℝ) * (γ0 + Δ / 2) ^ 2) := by ring
          have hsq : (γ0 + Δ / 2) ^ 2 ≤ 1 := by nlinarith only [hγ0_lo, hγ0_hi, hΔ0, hΔ22]
          nlinarith only [hid, hsq, show 0 ≤ (γ0 + Δ / 2) ^ 4 by positivity]
        nlinarith only [hc4, hpos, hprod]
      linarith
    have hB1_sq : (2325 / 10000 : ℝ) * γ0 ^ 2 + (14335 / 100000 : ℝ) * γ0 - 1921 / 100000 ≤ P := by
      have h1 : (1 / 2 : ℝ) * γ0 ^ 2 - (134 / 1000 - (1 / 2 : ℝ) * γ0) * Δ + (2337 / 10000 : ℝ) * Δ ^ 2 ≤ P := by
        have hex : (1 / 2 : ℝ) * (γ0 + Δ / 2) ^ 2 = (1 / 2 : ℝ) * γ0 ^ 2 + (1 / 2 : ℝ) * γ0 * Δ + (1 / 8 : ℝ) * Δ ^ 2 := by ring
        nlinarith only [hB1, hΔ2_1087, hXM_g0, hex, hrt3_lo, hΔ0]
      have hcs := sq_nonneg ((2337 / 10000 : ℝ) * Δ - (1 / 2 : ℝ) * (134 / 1000 - (1 / 2 : ℝ) * γ0))
      have hg_sq := sq_nonneg (γ0 - 3 / 100)
      nlinarith only [h1, hcs, hg_sq]
    have hcub : 0 ≤ -2 * γ0 ^ 3 + (2325 / 10000 : ℝ) * γ0 ^ 2 + (13795 / 100000 : ℝ) * γ0 - 1921 / 100000 := by
      have hid : -2 * γ0 ^ 3 + (2325 / 10000 : ℝ) * γ0 ^ 2 + (13795 / 100000 : ℝ) * γ0 - 1921 / 100000 =
          (182 / 1000 - γ0) * (γ0 - 152 / 1000) * (2 * γ0 + 4355 / 10000) +
          (3327 / 31250000 : ℝ) + (47821 / 1000000 : ℝ) * (γ0 - 152 / 1000) := by ring
      have h1 : 0 ≤ (182 / 1000 - γ0) * (γ0 - 152 / 1000) * (2 * γ0 + 4355 / 10000) := by
        have ha : 0 ≤ 182 / 1000 - γ0 := by linarith
        have hb : 0 ≤ γ0 - 152 / 1000 := by linarith
        have hc : 0 ≤ 2 * γ0 + 4355 / 10000 := by linarith
        positivity
      nlinarith only [hid, h1, hγ0_lo]
    linarith

/-- Subcase 4B(iii)a: `α ∈ (0.082, 0.164)`, `β ∈ [0.164, 2α)`, `Δ < 0.22`, `Δ2 ≥ Δ / 4`. -/
private lemma sub4B_case_iii_a {Δ α β Δ1 Δ2 P : ℝ}
    (hΔ0 : 0 < Δ) (hΔ22 : Δ < 22 / 100)
    (hα0 : 0 ≤ α) (hα164 : α < 164 / 1000) (hβ164 : (164 / 1000 : ℝ) ≤ β) (hα_half : β / 2 < α)
    (hΔ1_pos : 0 < Δ1) (hΔ2_pos' : 0 < Δ2) (hΔ_sum : Δ1 + Δ2 = Δ) (hΔ2_ge : Δ / 4 ≤ Δ2)
    (hB1 : Mfunc (α + Δ1) (β + Δ2) - (1 - √3 / 2) * Δ + Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 ≤ P)
    (hB2_150 : (15 / 100 : ℝ) * Δ ≤ P)
    (hc_α_ub : c064 α ≤ 4411 / 1000000) :
    c064 α + c064 β ≤ P := by
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hβ_lt_328 : β < 328 / 1000 := by linarith
  have hΔ2_pos : 0 ≤ Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 := by
    have h1 : 0 ≤ 1 / 8 - (74 / 1000 : ℝ) * Δ := by linarith
    have := mul_nonneg (sq_nonneg Δ) h1; linarith
  have hXM_b : (487 / 1000 : ℝ) * (β + Δ / 4) ^ 2 ≤ Mfunc (α + Δ1) (β + Δ2) := by
    have hdual : 1 - Real.cos (β + Δ2) ≤ Mfunc (α + Δ1) (β + Δ2) := by
      simpa using Mfunc_ge_dual (α := α + Δ1) (β := β + Δ2) (lam := 0) (mu := 1)
        le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
    have hbd_le : β + Δ2 ≤ 55 / 100 := by linarith
    have h4 := cos_le_poly4 (x := β + Δ2) (by linarith)
    have hsq : (β + Δ2) ^ 2 ≤ (55 / 100 : ℝ) ^ 2 := by nlinarith only [hbd_le, hβ164, hΔ2_pos']
    have h1 : (487 / 1000 : ℝ) * (β + Δ2) ^ 2 ≤ 1 - Real.cos (β + Δ2) := by
      nlinarith only [h4, hsq, sq_nonneg (β + Δ2)]
    have h2 : (β + Δ / 4) ^ 2 ≤ (β + Δ2) ^ 2 := by nlinarith only [hΔ2_ge, hβ164, hΔ0]
    nlinarith only [hdual, h1, h2]
  have hcomb_b : (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) ≤ P := by
    have hB1_b : (487 / 1000 : ℝ) * β ^ 2 - (134 / 1000 - (2435 / 10000 : ℝ) * β) * Δ ≤ P := by
      have h1 : (487 / 1000 : ℝ) * β ^ 2 + (2435 / 10000 : ℝ) * β * Δ ≤ (487 / 1000 : ℝ) * (β + Δ / 4) ^ 2 := by
        nlinarith only [sq_nonneg Δ]
      nlinarith only [hB1, hΔ2_pos, hXM_b, h1, hrt3_lo, hΔ0]
    have hden_pos : 0 < 284 / 1000 - (2435 / 10000 : ℝ) * β := by linarith
    rw [div_le_iff₀ hden_pos]
    have hw1 : 0 ≤ 134 / 1000 - (2435 / 10000 : ℝ) * β := by linarith
    nlinarith only [hB1_b, hB2_150, hw1]
  rcases le_or_gt β (2 / 10 : ℝ) with hβ20 | hβ20
  · exact sub4B_case_iii_a_le20 hΔ0 hΔ22 hα0 hα164 hβ164 hβ20 hΔ1_pos hΔ2_pos' hΔ_sum hB1 hcomb_b
  rcases le_or_gt β (24 / 100 : ℝ) with hβ24 | hβ24
  · have hcβ := c064_le_cube (u := β) (by linarith) (by linarith)
    have hrat : (4411 / 1000000 : ℝ) + β ^ 3 ≤ (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) := by
      rw [le_div_iff₀ (by linarith : 0 < 284 / 1000 - (2435 / 10000 : ℝ) * β)]
      set d := β - 2 / 10 with hd_def
      have hd0 : 0 ≤ d := by linarith
      have hd_le : d ≤ 4 / 100 := by linarith
      have hid : (7305 / 100000 : ℝ) * (2 / 10 + d) ^ 2 -
          ((4411 / 1000000 : ℝ) + (2 / 10 + d) ^ 3) * (284 / 1000 - (2435 / 10000 : ℝ) * (2 / 10 + d)) =
          (16917 / 10000000000 : ℝ) + d * ((8012157 / 2000000000 : ℝ) -
          (3891 / 100000 : ℝ) * d - (223 / 2500 : ℝ) * d ^ 2) + (487 / 2000 : ℝ) * d ^ 4 := by ring
      have hrew : β = 2 / 10 + d := by linarith
      rw [hrew]
      have hq : 0 ≤ (8012157 / 2000000000 : ℝ) - (3891 / 100000 : ℝ) * d - (223 / 2500 : ℝ) * d ^ 2 := by
        nlinarith only [hd0, hd_le]
      have h1 := mul_nonneg hd0 hq
      have h2 : 0 ≤ (487 / 2000 : ℝ) * d ^ 4 := by positivity
      linarith
    linarith
  rcases le_or_gt β (3013 / 10000 : ℝ) with hβ30 | hβ30
  · have hcβ := c064_le_chord_bridge (by linarith) hβ30
    have hfrac : (3238 / 10000 : ℝ) * β ^ 2 ≤ (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) := by
      rw [le_div_iff₀ (by linarith : 0 < 284 / 1000 - (2435 / 10000 : ℝ) * β)]
      have h1 : (3238 / 10000 : ℝ) * (284 / 1000 - (2435 / 10000 : ℝ) * β) ≤ 7305 / 100000 := by linarith
      nlinarith only [h1, sq_nonneg β]
    have hquad : (4411 / 1000000 : ℝ) + ((16272 / 100000 : ℝ) * β - 2543 / 100000) ≤ (3238 / 10000 : ℝ) * β ^ 2 := by
      nlinarith only [sq_nonneg (β - 2513 / 10000)]
    linarith
  · have hcβ_sec : c064 β ≤ (2625 / 10000 : ℝ) * β ^ 2 := by
      have h1 := c064_le_muBar_of_le_uCap (u := β) (by linarith) (by linarith [uCap_bounds.1])
      rw [muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])] at h1
      have hcb : (946 / 1000 : ℝ) ≤ Real.cos β := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ_lt_328.le
        have hp := poly6_le_cos (x := (82 / 250 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hrew : (1 / Real.cos β - 1) / 2 = (1 - Real.cos β) / (2 * Real.cos β) := by field_simp [show Real.cos β ≠ 0 by linarith]
      have hdiv2 : (1 - Real.cos β) / (2 * Real.cos β) ≤ (2625 / 10000 : ℝ) * β ^ 2 := by
        have h1cb_t : 1 - Real.cos β ≤ (4965 / 10000 : ℝ) * β ^ 2 := by
          have h1' := poly6_le_cos (x := β) (by linarith)
          have hsq : (3013 / 10000 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ30]
          have hsq2 : β ^ 2 ≤ (328 / 1000 : ℝ) ^ 2 := by nlinarith only [hβ30, hβ_lt_328]
          have h4fac : (35 / 10000 : ℝ) ≤ β ^ 2 * (1 / 24 - β ^ 2 / 720) := by nlinarith only [hsq, hsq2]
          have h4 : (35 / 10000 : ℝ) * β ^ 2 ≤ β ^ 4 * (1 / 24 - β ^ 2 / 720) := by
            have := mul_le_mul_of_nonneg_right h4fac (sq_nonneg β); linarith
          have hid : β ^ 2 / 2 - β ^ 4 / 24 + β ^ 6 / 720 = β ^ 2 / 2 - β ^ 4 * (1 / 24 - β ^ 2 / 720) := by ring
          nlinarith only [h1', h4, hid]
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hcb, h1cb_t, sq_nonneg β]
      linarith
    have hfrac : (3467 / 10000 : ℝ) * β ^ 2 ≤ (7305 / 100000 : ℝ) * β ^ 2 / (284 / 1000 - (2435 / 10000 : ℝ) * β) := by
      rw [le_div_iff₀ (by linarith : 0 < 284 / 1000 - (2435 / 10000 : ℝ) * β)]
      have h1 : (3467 / 10000 : ℝ) * (284 / 1000 - (2435 / 10000 : ℝ) * β) ≤ 7305 / 100000 := by linarith
      nlinarith only [h1, sq_nonneg β]
    have hβ2 : (3013 / 10000 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ30]
    nlinarith only [hcomb_b, hfrac, hc_α_ub, hcβ_sec, hβ2]

/-- Direct Cauchy–Schwarz lower bound for Subcase 4B(iii)b. -/
private lemma sub4B_cs_direct {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ0 : 0 < Δ) (hΔ22 : Δ < 22 / 100)
    (hU : InOtildeOne U) (hU1 : 0 < U.2) (hU2 : U.2 < Δ)
    (hQ_raw : √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin (U.2 / 2)) ^ 2) +
        √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin ((Δ - U.2) / 2)) ^ 2) +
        max 0 (Mfunc (α + U.2) (β + (Δ - U.2)) - (U.1 - 1)) ≤ pairing2Len Δ α β U V)
    {s1 c1 s2 c2 : ℝ} (hs1 : 0 ≤ s1) (hc1 : 0 ≤ c1) (hs2 : 0 ≤ s2) (hc2 : 0 ≤ c2)
    (hsum : s1 + s2 = 1) (hsq1 : s1 ^ 2 + c1 ^ 2 ≤ 1) (hsq2 : s2 ^ 2 + c2 ^ 2 ≤ 1) :
    Mfunc (α + U.2) (β + (Δ - U.2)) - (1 - c1) * U.2 - (1 - c2) * (Δ - U.2) - Δ ^ 3 / 24 ≤
      pairing2Len Δ α β U V - Δ := by
  set Δ1 := U.2 with hΔ1_def
  set Δ2 := Δ - U.2 with hΔ2_def
  set S1 := 2 * Real.sin (Δ1 / 2) with hS1_def
  set S2 := 2 * Real.sin (Δ2 / 2) with hS2_def
  set XM := Mfunc (α + Δ1) (β + Δ2) with hXM_def
  have hS1_nn : 0 ≤ S1 := by rw [hS1_def]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Δ1 / 2) (by linarith [Real.pi_gt_three])]
  have hS2_nn : 0 ≤ S2 := by rw [hS2_def]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Δ2 / 2) (by linarith [Real.pi_gt_three])]
  set h := U.1 - 1
  have hh0 : 0 ≤ h := sub_nonneg.mpr hU
  have hA : s1 * h + c1 * S1 ≤ √(h ^ 2 + (1 + h) * S1 ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (s1 * h + c1 * S1) ^ 2 ≤ (s1 ^ 2 + c1 ^ 2) * (h ^ 2 + S1 ^ 2) := by
      have := sq_nonneg (s1 * S1 - c1 * h); nlinarith only [this]
    nlinarith only [h1, hsq1, hh0, sq_nonneg h, sq_nonneg S1]
  have hB : s2 * h + c2 * S2 ≤ √(h ^ 2 + (1 + h) * S2 ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (s2 * h + c2 * S2) ^ 2 ≤ (s2 ^ 2 + c2 ^ 2) * (h ^ 2 + S2 ^ 2) := by
      have := sq_nonneg (s2 * S2 - c2 * h); nlinarith only [this]
    nlinarith only [h1, hsq2, hh0, sq_nonneg h, sq_nonneg S2]
  have hS1_lb : Δ1 - Δ1 ^ 3 / 24 ≤ S1 := by
    rw [hS1_def]; linarith [sub_cube_le_sin (x := Δ1 / 2) (by linarith)]
  have hS2_lb : Δ2 - Δ2 ^ 3 / 24 ≤ S2 := by
    rw [hS2_def]; linarith [sub_cube_le_sin (x := Δ2 / 2) (by linarith)]
  have hcub_sum : c1 * (Δ1 ^ 3 / 24) + c2 * (Δ2 ^ 3 / 24) ≤ Δ ^ 3 / 24 := by
    have hc1_le : c1 ≤ 1 := by nlinarith only [hsq1, hs1, hc1]
    have hc2_le : c2 ≤ 1 := by nlinarith only [hsq2, hs2, hc2]
    have h1 : Δ1 ^ 3 + Δ2 ^ 3 ≤ Δ ^ 3 := by
      have hid : Δ ^ 3 - (Δ1 ^ 3 + Δ2 ^ 3) = 3 * Δ1 * Δ2 * Δ := by rw [hΔ2_def, hΔ1_def]; ring
      have hnn : 0 ≤ 3 * Δ1 * Δ2 * Δ := by positivity
      linarith
    nlinarith only [hc1_le, hc2_le, h1, show 0 ≤ Δ1 ^ 3 / 24 by positivity, show 0 ≤ Δ2 ^ 3 / 24 by positivity]
  have hmax : XM - h ≤ max 0 (XM - h) := le_max_right _ _
  have hh_sum : (s1 + s2) * h = h := by rw [hsum, one_mul]
  nlinarith only [hQ_raw, hA, hB, hS1_lb, hS2_lb, hc1, hc2, hcub_sum, hmax, hh_sum, hΔ1_def, hΔ2_def]

set_option maxHeartbeats 400000 in
/-- Subcase 4B(iii)b, `α ∈ (0.125, 0.164)`. -/
private lemma sub4B_case_iii_b_gt125 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ0 : 0 < Δ) (hΔ22 : Δ < 22 / 100)
    (hα0 : 0 ≤ α) (hα125 : (125 / 1000 : ℝ) < α) (hα164 : α < 164 / 1000)
    (hβ164 : (164 / 1000 : ℝ) ≤ β) (hα_half : β / 2 < α)
    (hU : InOtildeOne U) (hU1 : 0 < U.2) (hU2 : U.2 < Δ) (hΔ2_lt : Δ - U.2 < Δ / 4)
    (hQ_raw : √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin (U.2 / 2)) ^ 2) +
        √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin ((Δ - U.2) / 2)) ^ 2) +
        max 0 (Mfunc (α + U.2) (β + (Δ - U.2)) - (U.1 - 1)) ≤ pairing2Len Δ α β U V) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  set Δ1 := U.2 with hΔ1_def
  set Δ2 := Δ - U.2 with hΔ2_def
  have hβ_lt_328 : β < 328 / 1000 := by linarith
  have hdir := sub4B_cs_direct hΔ0 hΔ22 hU hU1 hU2 hQ_raw
    (s1 := 35 / 100) (c1 := 93674 / 100000) (s2 := 65 / 100) (c2 := 75993 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsep := cor_B_6_uncapped_sep (α + Δ1) (β + Δ2) (by linarith) (by linarith)
  have hα_deriv : (6332 / 100000 : ℝ) ≤ Real.sin α / (2 * Real.cos α ^ 2) := by
    have hs : (124674 / 1000000 : ℝ) ≤ Real.sin α := by
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hα125.le
      have hp := sub_cube_le_sin (x := (1 / 8 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc : Real.cos α ≤ 9922 / 10000 := by
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨hα0, by linarith [Real.pi_gt_three]⟩ hα125.le
      have hp := cos_le_poly4 (x := (1 / 8 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc0 : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    rw [le_div_iff₀ (by positivity)]
    have hcsq : Real.cos α ^ 2 ≤ (9922 / 10000 : ℝ) ^ 2 := by nlinarith only [hc0, hc]
    nlinarith only [hs, hcsq]
  have hmu_α := muBar_taylor_lb (x := α) (t := Δ1) hα0 hU1.le (by linarith [psi0_bounds.1])
  have hmu_β := muBar_taylor_lb (x := β) (t := Δ2) (by linarith) (show 0 ≤ Δ2 by linarith) (by linarith [psi0_bounds.1])
  have hgap_α : (195 / 100000 : ℝ) ≤ muBar α - c064 α := by
    have hq := muBar_ge_quartic (x := α) hα0 (by linarith [psi0_bounds.1])
    have hc := c064_le_cube (u := α) hα0 (by linarith)
    set d := α - 125 / 1000 with hd_def
    have hid : α ^ 2 / 4 - α ^ 3 = (1953125 / 1000000000 : ℝ) + (15625 / 1000000 : ℝ) * d -
        (125 / 1000 : ℝ) * d ^ 2 - d ^ 3 := by rw [hd_def]; ring
    have hd0 : 0 ≤ d := by linarith
    have hd_le : d ≤ 39 / 1000 := by linarith
    have hq' : 0 ≤ (15625 / 1000000 : ℝ) - (125 / 1000 : ℝ) * d - d ^ 2 := by nlinarith only [hd0, hd_le]
    have h1 := mul_nonneg hd0 hq'
    have h4 : 0 ≤ (5 / 48 : ℝ) * α ^ 4 := by positivity
    linarith
  have hΔ1_sq : (1406 / 10000 : ℝ) * Δ ^ 2 ≤ Δ1 ^ 2 / 4 := by
    have h1 : (3 / 4 : ℝ) * Δ ≤ Δ1 := by linarith
    nlinarith only [h1, hΔ0]
  have hΔ3 : Δ ^ 3 / 24 ≤ (202 / 100000 : ℝ) * Δ := by
    have hsq : Δ ^ 2 ≤ (22 / 100 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ22]
    nlinarith only [hsq, hΔ0]
  have hclose : ∀ (cβ gapβ : ℝ),
      (24007 / 100000 - Real.sin β / (2 * Real.cos β ^ 2)) / 4 + 202 / 100000 ≤ cβ →
      gapβ ≤ muBar β - c064 β →
      cβ ^ 2 ≤ (5624 / 10000 : ℝ) * (195 / 100000 + gapβ) →
      c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
    intro cβ gapβ hcβ hgapβ hsq_ok
    have h1 : (195 / 100000 : ℝ) + gapβ + (1406 / 10000 : ℝ) * Δ ^ 2 - cβ * Δ ≤
        pairing2Len Δ α β U V - Δ - (c064 α + c064 β) := by
      have hΔ1_term : 0 ≤ (Real.sin α / (2 * Real.cos α ^ 2) - (1 - 93674 / 100000)) * Δ1 :=
        mul_nonneg (by linarith) hU1.le
      have hΔ2_term : (1 - 75993 / 100000 - Real.sin β / (2 * Real.cos β ^ 2)) * Δ2 ≤ (cβ - 202 / 100000) * Δ := by
        have hpos : 0 ≤ 1 - 75993 / 100000 - Real.sin β / (2 * Real.cos β ^ 2) := by
          have hcb_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          have hsb_le : Real.sin β ≤ 328 / 1000 := le_trans (sin_le_self_nonneg (by linarith)) hβ_lt_328.le
          have hcb_ge : (946 / 1000 : ℝ) ≤ Real.cos β := by
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ_lt_328.le
            have hp := poly6_le_cos (x := (82 / 250 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hder_u : Real.sin β / (2 * Real.cos β ^ 2) ≤ 20 / 100 := by
            rw [div_le_iff₀ (by positivity)]
            have hcsq : (946 / 1000 : ℝ) ^ 2 ≤ Real.cos β ^ 2 := by nlinarith only [hcb_ge]
            nlinarith only [hsb_le, hcsq]
          linarith
        nlinarith only [hpos, hΔ2_lt, hcβ, hΔ0]
      have hΔ2_sq : 0 ≤ Δ2 ^ 2 / 4 := by positivity
      linarith [hdir, hsep, hmu_α, hmu_β, hgap_α, hgapβ, hΔ1_sq, hΔ3, hΔ1_term, hΔ2_term, hΔ2_sq]
    have hcs := sq_nonneg ((1406 / 10000 : ℝ) * Δ - cβ / 2)
    nlinarith only [h1, hcs, hsq_ok]
  have hder_lb : ∀ b0 : ℝ, (164 / 1000 : ℝ) ≤ b0 → b0 ≤ β →
      Real.sin b0 / (2 * Real.cos b0 ^ 2) ≤ Real.sin β / (2 * Real.cos β ^ 2) := fun b0 hb0 hle => by
    have hsb : Real.sin b0 ≤ Real.sin β :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hle
    have hcb : Real.cos β ≤ Real.cos b0 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, by linarith [Real.pi_gt_three]⟩ hle
    have hcb0 : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hcb0' : 0 < Real.cos b0 := by linarith
    have hsb0 : 0 ≤ Real.sin b0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcsq : Real.cos β ^ 2 ≤ Real.cos b0 ^ 2 := by nlinarith only [hcb0, hcb]
    nlinarith only [hsb, hcsq, hsb0, sq_nonneg (Real.cos β)]
  rcases le_or_gt (25 / 100 : ℝ) β with hβ25 | hβ25
  · have hd25 : (131 / 1000 : ℝ) ≤ Real.sin β / (2 * Real.cos β ^ 2) := by
      have h1 := hder_lb (1 / 4) (by norm_num) (by linarith)
      have hs := sub_cube_le_sin (x := (1 / 4 : ℝ)) (by norm_num)
      have hc := cos_le_poly4 (x := (1 / 4 : ℝ)) (by norm_num)
      have hc0 : 0 < Real.cos (1 / 4 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      norm_num at hs hc
      have hdiv : (131 / 1000 : ℝ) ≤ Real.sin (1 / 4 : ℝ) / (2 * Real.cos (1 / 4 : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hcsq : Real.cos (1 / 4 : ℝ) ^ 2 ≤ (3721 / 3840 : ℝ) ^ 2 := by nlinarith only [hc0, hc]
        nlinarith only [hs, hcsq]
      linarith
    exact hclose (293 / 10000) 0 (by linarith)
      (by linarith [c064_le_muBar_of_le_uCap (u := β) (by linarith) (by linarith [uCap_bounds.1])]) (by norm_num)
  rcases le_or_gt (22 / 100 : ℝ) β with hβ22 | hβ22
  · have hd22 : (114 / 1000 : ℝ) ≤ Real.sin β / (2 * Real.cos β ^ 2) := by
      have h1 := hder_lb (11 / 50) (by norm_num) (by linarith)
      have hs := sub_cube_le_sin (x := (11 / 50 : ℝ)) (by norm_num)
      have hc := cos_le_poly4 (x := (11 / 50 : ℝ)) (by norm_num)
      have hc0 : 0 < Real.cos (11 / 50 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      norm_num at hs hc
      have hdiv : (114 / 1000 : ℝ) ≤ Real.sin (11 / 50 : ℝ) / (2 * Real.cos (11 / 50 : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hcsq : Real.cos (11 / 50 : ℝ) ^ 2 ≤ (976 / 1000 : ℝ) ^ 2 := by nlinarith only [hc0, hc]
        nlinarith only [hs, hcsq]
      linarith
    have hgap22 : (75 / 100000 : ℝ) ≤ muBar β - c064 β := by
      have hq := muBar_ge_quartic (x := β) (by linarith) (by linarith [psi0_bounds.1])
      rcases le_or_gt β (589 / 2500 : ℝ) with hβa | hβa
      · have hc := c064_le_cube (u := β) (by linarith) (by linarith)
        have h4 : (5 / 48 : ℝ) * (22 / 100 : ℝ) ^ 4 ≤ (5 / 48 : ℝ) * β ^ 4 := by
          have hsq : (22 / 100 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ22]
          nlinarith only [hsq]
        have hcub1 : (1 / 4 - 589 / 2500 : ℝ) * β ^ 2 ≤ (1 / 4 : ℝ) * β ^ 2 - β ^ 3 := by
          nlinarith only [hβa, sq_nonneg β]
        have hcub : (1 / 4 - 589 / 2500 : ℝ) * (22 / 100 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * β ^ 2 - β ^ 3 := by
          have hsq : (22 / 100 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ22]
          nlinarith only [hcub1, hsq]
        linarith
      · have hc := c064_le_chord_bridge hβa.le (by linarith)
        have htan4 : (5 / 48 : ℝ) * (1 / 4 : ℝ) ^ 4 + (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ 3 * (β - 1 / 4) ≤ (5 / 48 : ℝ) * β ^ 4 := by
          have hd4 : (5 / 48 : ℝ) * β ^ 4 - ((5 / 48 : ℝ) * (1 / 4 : ℝ) ^ 4 + (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ 3 * (β - 1 / 4)) =
              (5 / 48 : ℝ) * (β - 1 / 4) ^ 2 * (β ^ 2 + (1 / 2 : ℝ) * β + 3 / 16) := by ring
          have hnn : 0 ≤ (5 / 48 : ℝ) * (β - 1 / 4) ^ 2 * (β ^ 2 + (1 / 2 : ℝ) * β + 3 / 16) :=
            mul_nonneg (by positivity) (by nlinarith only [hβ22, sq_nonneg β])
          linarith
        have hquad : (75 / 100000 : ℝ) ≤ β ^ 2 / 4 + ((5 / 48 : ℝ) * (1 / 4 : ℝ) ^ 4 + (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ 3 * (β - 1 / 4)) -
            ((16272 / 100000 : ℝ) * β - 2543 / 100000) := by
          have hid : β ^ 2 / 4 + ((5 / 48 : ℝ) * (1 / 4 : ℝ) ^ 4 + (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ 3 * (β - 1 / 4)) -
              ((16272 / 100000 : ℝ) * β - 2543 / 100000) - 75 / 100000 =
              (1 / 4 - β) ^ 2 / 4 + (74903 / 2400000 : ℝ) * (1 / 4 - β) + 49 / 1536000 := by ring
          nlinarith only [hid, hβ25, sq_nonneg (1 / 4 - β)]
        linarith
    exact hclose (336 / 10000) (75 / 100000) (by linarith) hgap22 (by norm_num)
  · have hd164 : (835 / 10000 : ℝ) ≤ Real.sin β / (2 * Real.cos β ^ 2) := by
      have h1 := hder_lb (41 / 250) (by norm_num) (by linarith)
      have hs := sub_cube_le_sin (x := (41 / 250 : ℝ)) (by norm_num)
      have hc := cos_le_poly4 (x := (41 / 250 : ℝ)) (by norm_num)
      have hc0 : 0 < Real.cos (41 / 250 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      norm_num at hs hc
      have hdiv : (835 / 10000 : ℝ) ≤ Real.sin (41 / 250 : ℝ) / (2 * Real.cos (41 / 250 : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hcsq : Real.cos (41 / 250 : ℝ) ^ 2 ≤ (9866 / 10000 : ℝ) ^ 2 := by nlinarith only [hc0, hc]
        nlinarith only [hs, hcsq]
      linarith
    have hgap164 : (145 / 100000 : ℝ) ≤ muBar β - c064 β := by
      have hq := muBar_ge_quartic (x := β) (by linarith) (by linarith [psi0_bounds.1])
      have hc := c064_le_cube (u := β) (by linarith) (by linarith)
      have h4 : (5 / 48 : ℝ) * (164 / 1000 : ℝ) ^ 4 ≤ (5 / 48 : ℝ) * β ^ 4 := by
        have hsq : (164 / 1000 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ164]
        nlinarith only [hsq]
      have hcub : (145 / 100000 : ℝ) ≤ β ^ 2 / 4 - β ^ 3 + (5 / 48 : ℝ) * (164 / 1000 : ℝ) ^ 4 := by
        have hid : β ^ 2 / 4 - β ^ 3 =
            (22 / 100 - β) * (β - 164 / 1000) * (β + 134 / 1000) +
            (363 / 250000 : ℝ) + (961 / 62500 : ℝ) * (22 / 100 - β) := by ring
        have h1 : 0 ≤ (22 / 100 - β) * (β - 164 / 1000) * (β + 134 / 1000) := by
          have ha : 0 ≤ 22 / 100 - β := by linarith
          have hb : 0 ≤ β - 164 / 1000 := by linarith
          have hc' : 0 ≤ β + 134 / 1000 := by linarith
          positivity
        nlinarith only [hid, h1, hβ22]
      linarith
    exact hclose (412 / 10000) (145 / 100000) (by linarith) hgap164 (by norm_num)

/-- Subcase 4B(iii)b: `α ∈ (0.082, 0.164)`, `β ∈ [0.164, 2α)`, `Δ < 0.22`, `Δ2 < Δ / 4`. -/
private lemma sub4B_case_iii_b {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ0 : 0 < Δ) (hΔ22 : Δ < 22 / 100)
    (hα0 : 0 ≤ α) (hα164 : α < 164 / 1000) (hβ164 : (164 / 1000 : ℝ) ≤ β) (hα_half : β / 2 < α)
    (hU : InOtildeOne U) (hU1 : 0 < U.2) (hU2 : U.2 < Δ) (hΔ2_lt : Δ - U.2 < Δ / 4)
    (hQ_raw : √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin (U.2 / 2)) ^ 2) +
        √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * (2 * Real.sin ((Δ - U.2) / 2)) ^ 2) +
        max 0 (Mfunc (α + U.2) (β + (Δ - U.2)) - (U.1 - 1)) ≤ pairing2Len Δ α β U V)
    (hB2_150 : (15 / 100 : ℝ) * Δ ≤ pairing2Len Δ α β U V - Δ) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  rcases le_or_gt α (125 / 1000 : ℝ) with hα125 | hα125
  · set Δ1 := U.2 with hΔ1_def
    set Δ2 := Δ - U.2 with hΔ2_def
    set XM := Mfunc (α + Δ1) (β + Δ2) with hXM_def
    have hΔ_sum : Δ1 + Δ2 = Δ := by rw [hΔ1_def, hΔ2_def]; ring
    have hdir := sub4B_cs_direct hΔ0 hΔ22 hU hU1 hU2 hQ_raw
      (s1 := 28 / 100) (c1 := 96 / 100) (s2 := 72 / 100) (c2 := 6939 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hdir_lin : XM - (1086 / 10000 : ℝ) * Δ ≤ pairing2Len Δ α β U V - Δ := by
      have hΔ3 : Δ ^ 3 / 24 ≤ (202 / 100000 : ℝ) * Δ := by
        have hsq : Δ ^ 2 ≤ (22 / 100 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ22]
        nlinarith only [hsq, hΔ0]
      linarith [hdir, hΔ3, hΔ2_lt, hΔ_sum]
    have hXM_b : (4955 / 10000 : ℝ) * β ^ 2 ≤ XM := by
      have hdual : 1 - Real.cos β ≤ Mfunc α β := by
        simpa using Mfunc_ge_dual (α := α) (β := β) (lam := 0) (mu := 1)
          le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
      have hmono : Mfunc α β ≤ XM := by
        have h1 := Mfunc_mono_left (α := α) (β := β) (Δ := Δ1) hα0 (by linarith) hU1.le
        have h2 : Mfunc (α + Δ1) β ≤ Mfunc (α + Δ1) (β + Δ2) := by
          rw [Mfunc_symm (α + Δ1) β, Mfunc_symm (α + Δ1) (β + Δ2)]
          exact Mfunc_mono_left (α := β) (β := α + Δ1) (Δ := Δ2) (by linarith) (by linarith) (show 0 ≤ Δ2 by linarith)
        exact le_trans h1 h2
      have h4 := cos_le_poly4 (x := β) (by linarith)
      have hsq : β ^ 2 ≤ (25 / 100 : ℝ) ^ 2 := by nlinarith only [hβ164, hα_half, hα125]
      nlinarith only [hdual, hmono, h4, hsq, sq_nonneg β]
    have havg : (2874 / 10000 : ℝ) * β ^ 2 ≤ pairing2Len Δ α β U V - Δ := by
      nlinarith only [hdir_lin, hB2_150, hXM_b]
    have hc_a : c064 α ≤ (125 / 1000 : ℝ) ^ 3 := by
      have h1 := c064_le_cube (u := α) hα0 (by linarith)
      have hsq : α ^ 2 ≤ (125 / 1000 : ℝ) ^ 2 := by nlinarith only [hα0, hα125]
      nlinarith only [h1, hα0, hα125, hsq]
    have hc_b := c064_le_cube (u := β) (by linarith) (by linarith)
    have hβ25 : β ≤ 25 / 100 := by linarith
    have hcub : (125 / 1000 : ℝ) ^ 3 + β ^ 3 ≤ (2874 / 10000 : ℝ) * β ^ 2 := by
      have hid : (2874 / 10000 : ℝ) * β ^ 2 - ((125 / 1000 : ℝ) ^ 3 + β ^ 3) =
          (25 / 100 - β) * (β - 164 / 1000) * (β + 1266 / 10000) +
          (123 / 320000 : ℝ) + (28531 / 2500000 : ℝ) * (25 / 100 - β) := by ring
      have h1 : 0 ≤ (25 / 100 - β) * (β - 164 / 1000) * (β + 1266 / 10000) := by
        have ha : 0 ≤ 25 / 100 - β := by linarith
        have hb : 0 ≤ β - 164 / 1000 := by linarith
        have hc : 0 ≤ β + 1266 / 10000 := by linarith
        positivity
      nlinarith only [hid, h1, hβ25]
    linarith
  · exact sub4B_case_iii_b_gt125 hΔ0 hΔ22 hα0 hα125 hα164 hβ164 hα_half hU hU1 hU2 hΔ2_lt hQ_raw

/-! ### 4. Subcase 4B Main Theorem (`pairing2_region4_sub4B`) -/

/-- Complete **Subcase 4B** (`Y`-tree regime: `X_M ≥ h^*(S)`) of Theorem 5.5 Part 2. -/
lemma pairing2_region4_sub4B {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ0 : 0 < Δ) (hΔ90 : Δ < 9 / 10)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hα26 : α < 26 / 100) (hβ40 : β < 4 / 10) (hα_half : β / 2 < α)
    (hU : InOtildeOne U) (hV : InOtildeOne V) (hU1 : 0 < U.2) (hU2 : U.2 < Δ)
    (hYtree : (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) *
        √(1 - (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) ^ 2 / 16) / (2 * √3) -
      (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) ^ 2 / 8 ≤
      Mfunc (α + U.2) (β + (Δ - U.2))) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  set Δ1 := U.2 with hΔ1_def
  set Δ2 := Δ - U.2 with hΔ2_def
  set S1 := 2 * Real.sin (Δ1 / 2) with hS1_def
  set S2 := 2 * Real.sin (Δ2 / 2) with hS2_def
  set S := S1 + S2 with hS_def
  set XM := Mfunc (α + Δ1) (β + Δ2) with hXM_def
  have hS1_nn : 0 ≤ S1 := by rw [hS1_def]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Δ1 / 2) (by linarith [Real.pi_gt_three])]
  have hS2_nn : 0 ≤ S2 := by rw [hS2_def]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Δ2 / 2) (by linarith [Real.pi_gt_three])]
  have hS_hi : S ≤ Δ := by
    have h1 := sin_le_self_nonneg (x := Δ1 / 2) (by linarith)
    have h2 := sin_le_self_nonneg (x := Δ2 / 2) (by linarith)
    linarith
  have hS_lo : Δ - Δ ^ 3 / 24 ≤ S := by
    have htri : 2 * Real.sin (Δ / 2) ≤ S := by
      rw [hS_def, hS1_def, hS2_def, show Δ / 2 = Δ1 / 2 + Δ2 / 2 by linarith, Real.sin_add]
      nlinarith only [hS1_nn, hS2_nn, Real.cos_le_one (Δ1 / 2), Real.cos_le_one (Δ2 / 2)]
    have hs := sub_cube_le_sin (x := Δ / 2) (by linarith)
    linarith
  have hQ_raw := pairing2_Q_bound (α := α) (β := β) hΔ0 hU hV hU1 hU2
  have hS1_abs : 2 * |Real.sin (Δ1 / 2)| = S1 := by
    rw [hS1_def, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
  have hS2_abs : 2 * |Real.sin (Δ2 / 2)| = S2 := by
    rw [hS2_def, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
  dsimp only at hQ_raw
  rw [← hΔ1_def, ← hΔ2_def, hS1_abs, hS2_abs, ← hXM_def] at hQ_raw
  have hPhiMY : XM + (√3 / 2) * S * √(1 - S ^ 2 / 16) + S ^ 2 / 8 ≤ pairing2Len Δ α β U V := by
    set h := U.1 - 1
    have hh0 : 0 ≤ h := sub_nonneg.mpr hU
    have hmink := minkowski_sqrt_bound hh0 hS1_nn hS2_nn
    have hyt := ytree_exact_min hh0 (by linarith) (by linarith : S ≤ 4)
    have hmax : XM - h ≤ max 0 (XM - h) := le_max_right _ _
    linarith
  obtain ⟨hB1_raw, hB2_raw⟩ := ytree_B1_B2 hΔ0 hΔ90 hS_lo hS_hi hYtree
  have hB1 : XM - (1 - √3 / 2) * Δ + Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 ≤ pairing2Len Δ α β U V - Δ := by linarith
  have hB2 : (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 ≤ pairing2Len Δ α β U V - Δ := by linarith
  have hΔ2_pos : 0 ≤ Δ ^ 2 / 8 - (74 / 1000 : ℝ) * Δ ^ 3 := by
    have : 0 ≤ 1 / 8 - (74 / 1000 : ℝ) * Δ := by linarith
    have := mul_nonneg (sq_nonneg Δ) this; linarith
  -- Case (i): `0.164 ≤ α`
  rcases le_or_gt (164 / 1000 : ℝ) α with hα164 | hα164
  · have hsep := cor_B_6_uncapped_sep (α + Δ1) (β + Δ2) (by linarith) (by linarith)
    have h1 := sub4B_muBar_shift hα164 (by linarith : α ≤ 4 / 10) hU1.le
    have h2 := sub4B_muBar_shift (le_trans hα164 hαβ) hβ40.le (show 0 ≤ Δ2 by linarith)
    linarith
  -- Case (ii): `α ≤ β < 0.164`
  rcases lt_or_ge β (164 / 1000 : ℝ) with hβ164 | hβ164
  · exact sub4B_case_ii hΔ0 hΔ90 hα0 hαβ hα164 hβ164 hα_half hU1 (by linarith) (by linarith) hB1 hB2
  -- Case (iii): `α ∈ (0.082, 0.164)` and `β ∈ [0.164, 2α)`
  have hβ_lt_328 : β < 328 / 1000 := by linarith
  have hc_α_ub : c064 α ≤ 4411 / 1000000 := by
    have h1 := c064_le_cube hα0 (by linarith)
    have hsq : α ^ 2 ≤ (164 / 1000 : ℝ) ^ 2 := by nlinarith only [hα0, hα164]
    nlinarith only [h1, hα0, hα164, hsq]
  have hc_β_ub : c064 β ≤ 282 / 10000 := by
    have h1 := c064_le_muBar_of_le_uCap (u := β) (by linarith) (by linarith [uCap_bounds.1])
    rw [muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])] at h1
    have hcb : (94668 / 100000 : ℝ) ≤ Real.cos β := by
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ_lt_328.le
      have hp := poly6_le_cos (x := (82 / 250 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hsec : 1 / Real.cos β ≤ 10564 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rcases le_or_gt (22 / 100 : ℝ) Δ with hΔ22 | hΔ22
  · have hB2_lb : (33 / 1000 : ℝ) ≤ (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 := by
      have hid : (1547 / 10000 : ℝ) * Δ - (86 / 1000 : ℝ) * Δ ^ 3 - 33 / 1000 =
          (86 / 1000 : ℝ) * (9 / 10 - Δ) * (Δ - 22 / 100) * (Δ + 112 / 100) +
          (231 / 1953125 : ℝ) + (19953 / 312500 : ℝ) * (Δ - 22 / 100) := by ring
      have h1' : 0 ≤ (86 / 1000 : ℝ) * (9 / 10 - Δ) * (Δ - 22 / 100) * (Δ + 112 / 100) := by
        have ha : 0 ≤ 9 / 10 - Δ := by linarith
        have hb : 0 ≤ Δ - 22 / 100 := by linarith
        have hc : 0 ≤ Δ + 112 / 100 := by linarith
        positivity
      nlinarith only [hid, h1', hΔ22]
    linarith
  have hB2_150 : (15 / 100 : ℝ) * Δ ≤ pairing2Len Δ α β U V - Δ := by
    have hsq : Δ ^ 2 ≤ (22 / 100 : ℝ) ^ 2 := by nlinarith only [hΔ0, hΔ22]
    nlinarith only [hB2, hsq, hΔ0]
  rcases le_or_gt (Δ / 4) Δ2 with hΔ2_ge | hΔ2_lt
  · exact sub4B_case_iii_a hΔ0 hΔ22 hα0 hα164 hβ164 hα_half hU1 (by linarith) (by linarith) hΔ2_ge hB1 hB2_150 hc_α_ub
  · exact sub4B_case_iii_b hΔ0 hΔ22 hα0 hα164 hβ164 hα_half hU hU1 hU2 hΔ2_lt hQ_raw hB2_150

/-! ### 5. Complete Proof of Theorem 5.5 (`thm_5_5_multi_attach`) -/

private lemma thm_5_5_pairing2 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hU : InOtildeOne U) (hV : InOtildeOne V) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  wlog hαβ : α ≤ β generalizing α β U V
  · set U' : ℝ × ℝ := (U.1, Δ - U.2)
    set V' : ℝ × ℝ := (V.1, Δ - V.2)
    have hlen : pairing2Len Δ β α U' V' = pairing2Len Δ α β U V := by
      unfold pairing2Len
      have h1 : dExt (1, 0) U' = dExt (1, Δ) U := by
        calc dExt (1, 0) U'
            = dExt (1, -(0 : ℝ)) (U.1, -(Δ - U.2)) := (dExt_neg (1, 0) U').symm
          _ = dExt (1, 0) (U.1, U.2 - Δ) := by
              congr 1 <;> exact Prod.ext rfl (by ring)
          _ = dExt (1, 0 + Δ) (U.1, (U.2 - Δ) + Δ) := (dExt_shift (1, 0) (U.1, U.2 - Δ) Δ).symm
          _ = dExt (1, Δ) U := by
              congr 1 <;> exact Prod.ext rfl (by ring)
      have h2 : dExt (1, Δ) U' = dExt (1, 0) U := by
        calc dExt (1, Δ) U'
            = dExt (1, Δ + -Δ) (U.1, (Δ - U.2) + -Δ) := (dExt_shift (1, Δ) U' (-Δ)).symm
          _ = dExt (1, -(0 : ℝ)) (U.1, -U.2) := by
              congr 1 <;> exact Prod.ext rfl (by ring)
          _ = dExt (1, 0) U := dExt_neg (1, 0) U
      have h3 : dExt U' V' = dExt U V := by
        calc dExt U' V'
            = dExt (U.1, (Δ - U.2) + -Δ) (V.1, (Δ - V.2) + -Δ) := (dExt_shift U' V' (-Δ)).symm
          _ = dExt (U.1, -U.2) (V.1, -V.2) := by
              congr 1 <;> exact Prod.ext rfl (by ring)
          _ = dExt U V := dExt_neg U V
      have h4 : distHalfPlaneExt (-β) V' = distHalfPlaneExt (Δ + β) V := by
        calc distHalfPlaneExt (-β) V'
            = distHalfPlaneExt (-β + -Δ) (V.1, (Δ - V.2) + -Δ) := (distHalfPlaneExt_shift (-β) (-Δ) V').symm
          _ = distHalfPlaneExt (-(Δ + β)) (V.1, -V.2) := by
              congr 1
              · ring
              · exact Prod.ext rfl (by ring)
          _ = distHalfPlaneExt (Δ + β) V := distHalfPlaneExt_neg (Δ + β) V
      have h5 : distHalfPlaneExt (Δ + α) V' = distHalfPlaneExt (-α) V := by
        calc distHalfPlaneExt (Δ + α) V'
            = distHalfPlaneExt (Δ + α + -Δ) (V.1, (Δ - V.2) + -Δ) := (distHalfPlaneExt_shift (Δ + α) (-Δ) V').symm
          _ = distHalfPlaneExt (-(-α)) (V.1, -V.2) := by
              congr 1
              · ring
              · exact Prod.ext rfl (by ring)
          _ = distHalfPlaneExt (-α) V := distHalfPlaneExt_neg (-α) V
      rw [h1, h2, h3, h4, h5]; ring
    have h := this (U := U') (V := V') hβ0 hβpi hα0 hαpi hU hV (le_of_not_ge hαβ)
    rw [hlen] at h; linarith
  rcases le_or_gt U.2 0 with hU0 | hU0
  · exact pairing2_outside_interval hΔ hα0 hβ0 hU hV (Or.inl hU0)
  rcases le_or_gt Δ U.2 with hUΔ | hUΔ
  · exact pairing2_outside_interval hΔ hα0 hβ0 hU hV (Or.inr hUΔ)
  -- Region 1: `α ≥ 0.26` (so `β ≥ α ≥ 0.26`)
  rcases le_or_gt (26 / 100 : ℝ) α with hα26 | hα26
  · exact pairing2_region1 hΔ hα26 (le_trans hα26 hαβ) hU hV hU0 hUΔ
  -- Region 2: `α < 0.26`, `β ≥ 0.40`
  rcases le_or_gt (4 / 10 : ℝ) β with hβ40 | hβ40
  · exact pairing2_region2 hΔ hα0 hα26 hβ40 hβpi hU hV
  -- Region 3: `α < 0.26`, `β < 0.40`, `α ≤ β / 2`
  rcases le_or_gt α (β / 2) with hα_half | hα_half
  · exact pairing2_region3 hΔ hα0 hβ40 hα_half hU hV
  -- Region 4: `α < 0.26`, `β < 0.40`, `α > β / 2`
  rcases le_or_gt (9 / 10 : ℝ) Δ with hΔ90 | hΔ90
  · exact pairing2_region4_large_delta hΔ90 hα0 hα26 hβ0 hβ40 hU hV
  -- Region 4 Small `Δ < 0.90`: split on `V`-tree vs `Y`-tree!
  set S := 2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)
  rcases le_or_gt (Mfunc (α + U.2) (β + (Δ - U.2))) (S * √(1 - S ^ 2 / 16) / (2 * √3) - S ^ 2 / 8) with hVtree | hYtree
  · exact pairing2_region4_sub4A hΔ hΔ90 hα0 hαβ hα26 hβ40 hα_half hU hV hU0 hUΔ hVtree
  · exact pairing2_region4_sub4B hΔ hΔ90 hα0 hαβ hα26 hβ40 hα_half hU hV hU0 hUΔ hYtree.le

/-- **Theorem 5.5 (`thm_5_5_multi_attach`):** unconditional for Pairing 1 and Pairing 2;
    full 3-pairing separation given `PlanarJordanTopology`. -/
theorem thm_5_5_multi_attach
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    (∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      c064 α + c064 β ≤ pairing1Len Δ α β Y X - Δ) ∧
    (∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
      c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ) ∧
    (PlanarJordanTopology → ∀ L : ℝ,
      ((∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
       (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) ∨
       (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L)) →
      c064 α + c064 β ≤ L - Δ) := by
  refine ⟨fun Y X hY hX => thm_5_5_pairing1 hΔ hα0 hαpi hβ0 hβpi hY hX,
    fun U V hU hV => thm_5_5_pairing2 hΔ hα0 hαpi hβ0 hβpi hU hV, ?_⟩
  intro hJor L hcases
  have h12 : (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
      (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) := by
    rcases hcases with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact lem_B_7_pairing3 hJor Δ α β L hΔ hα0 hαpi hβ0 hβpi h3
  rcases h12 with ⟨Y, X, hY, hX, hle⟩ | ⟨U, V, hU, hV, hle⟩
  · linarith [thm_5_5_pairing1 hΔ hα0 hαpi hβ0 hβpi hY hX]
  · linarith [thm_5_5_pairing2 hΔ hα0 hαpi hβ0 hβpi hU hV]

end MPSHorseshoe.Proofs
end
