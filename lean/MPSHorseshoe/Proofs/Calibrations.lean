/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.CalibrationsBase

/-!
# Lemma 2.2: Universal Calibration Bound on Disks and Half-Planes

Complete unconditional proof of **Lemma 2.2 (`lem_2_2_calibrations`)** on `Ω̃_1 = [1, ∞) × ℝ`:
1. `distDiskExt R (-u) X ≥ u + φ - F_1(s) - (1/2) G_1(R)`, with `Ψ_-^{(1)} ≤ -u + (1/2) G_1(R)`
   on `D_{-u}(R)` attaining equality uniquely at `Q_{-u}^*` (and symmetrically for `Ψ_+^{(1)}`
   on `D_u(R)` at `Q_u^*`);
2. Exact wrapping / non-wrapping distance formula for `distDiskExt R (-u) X` (`u + φ ≥ 0`);
3. `distHalfPlaneExt v X ≥ v - φ - F_1(s) + 1 - π/2` for all `v ≥ 0`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

lemma center_inDiskExt {R θ : ℝ} (hR : 1 < R) : InDiskExt R θ (R1Val R, θ) := by
  refine ⟨(R1Val_gt_one hR).le, ?_, ?_⟩
  · simp [(alphaStar_pos hR).le]
  · simp [projExt, (r1Val_pos hR).le]

lemma inDiskExt_abs_angle_lt {R θ : ℝ} {Q : ℝ × ℝ} (hR : 1 < R)
    (hdist : dist (projExt Q) (R1Val R • unitPt θ) ≤ r1Val R)
    (hstrip : |Q.2 - θ| ≤ Real.pi / 2) :
    |Q.2 - θ| < alphaStar R 1 := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
  have hsq : Q.1 ^ 2 + R1Val R ^ 2 - 2 * Q.1 * R1Val R * Real.cos (Q.2 - θ) ≤ r1Val R ^ 2 := by
    have h := norm_sub_projExt_sq Q (R1Val R, θ)
    have hp : projExt (R1Val R, θ) = R1Val R • unitPt θ := rfl
    rw [hp] at h
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (projExt Q - R1Val R • unitPt θ)]
  have hsin_sq : R1Val R ^ 2 * Real.sin (Q.2 - θ) ^ 2 ≤ r1Val R ^ 2 := by
    have hpyth : Real.cos (Q.2 - θ) ^ 2 + Real.sin (Q.2 - θ) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Q.2 - θ)]
    have hnn := sq_nonneg (Q.1 - R1Val R * Real.cos (Q.2 - θ))
    nlinarith
  have hsin_le : Real.sin |Q.2 - θ| ≤ r1Val R / R1Val R := by
    have h1 : (R1Val R * |Real.sin (Q.2 - θ)|) ^ 2 ≤ r1Val R ^ 2 := by rw [mul_pow, sq_abs]; exact hsin_sq
    have h2 : R1Val R * |Real.sin (Q.2 - θ)| ≤ r1Val R := by
      nlinarith [r1Val_pos hR, abs_nonneg (Real.sin (Q.2 - θ))]
    have h3 : Real.sin |Q.2 - θ| = |Real.sin (Q.2 - θ)| := by
      rcases le_total 0 (Q.2 - θ) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, Real.pi_pos]))]
      · have hpos : 0 ≤ -(Q.2 - θ) := by linarith
        have hlepi : -(Q.2 - θ) ≤ Real.pi := by linarith [abs_of_nonpos h, Real.pi_pos]
        have hs0 : 0 ≤ Real.sin (-(Q.2 - θ)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hlepi
        rw [abs_of_nonpos h]
        rw [Real.sin_neg] at hs0
        rw [abs_of_nonpos (by linarith), Real.sin_neg]
    rw [h3]; exact (le_div_iff₀' hR1).mpr h2
  have hsin_alpha : Real.sin (alphaStar R 1) = √(2 * R - 1) / R := by
    rw [alphaStar_eq_gammaRad_R1Val hR, sin_gammaRad (R1Val_gt_one hR).le]
    unfold R1Val
    have hRm1 : 0 < R - 1 := by linarith
    have h1 : (R / (R - 1)) ^ 2 - 1 = (2 * R - 1) / (R - 1) ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by linarith), Real.sqrt_sq hRm1.le]
    field_simp
  have hratio : r1Val R / R1Val R = 1 / R := by
    unfold r1Val R1Val
    have hRm1 : R - 1 ≠ 0 := by linarith
    have hRne : R ≠ 0 := by linarith
    field_simp
  have hsin_lt : Real.sin |Q.2 - θ| < Real.sin (alphaStar R 1) := by
    rw [hsin_alpha]
    have h1lt : 1 < √(2 * R - 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith
    calc Real.sin |Q.2 - θ| ≤ 1 / R := by rw [← hratio]; exact hsin_le
      _ < √(2 * R - 1) / R := div_lt_div_of_pos_right h1lt hR0
  by_contra hge
  push Not at hge
  have hmono := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [alphaStar_pos hR, Real.pi_pos], (alphaStar_lt_half_pi hR).le⟩
    ⟨by linarith [abs_nonneg (Q.2 - θ), Real.pi_pos], hstrip⟩ hge
  linarith

lemma projExt_qStarMinus {R u : ℝ} (_hR : 1 < R) :
    projExt (qStarMinus R u) =
      unitPt (-u + alphaStar R 1) + t1Star R • unitPt (-u + alphaStar R 1 - Real.pi / 2) := by
  set α := alphaStar R 1 with hα_def
  set t1 := t1Star R with ht1_def
  set s := √(1 + t1 ^ 2) with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hcos_at : Real.cos (Real.arctan t1) = 1 / s := Real.cos_arctan t1
  have hsin_at : Real.sin (Real.arctan t1) = t1 / s := by rw [Real.sin_arctan]
  have h1 : Real.cos (-u + α - Real.arctan t1) = (Real.cos (-u + α) + t1 * Real.sin (-u + α)) / s := by
    rw [Real.cos_sub, hcos_at, hsin_at]; ring
  have h2 : Real.sin (-u + α - Real.arctan t1) = (Real.sin (-u + α) - t1 * Real.cos (-u + α)) / s := by
    rw [Real.sin_sub, hcos_at, hsin_at]; ring
  apply Complex.ext
  · rw [projExt_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, unitPt_re, unitPt_re, Real.cos_sub_pi_div_two]
    dsimp [qStarMinus]; rw [← hα_def, ← ht1_def, ← hs_def, h1]; field_simp [ne_of_gt hs0]
  · rw [projExt_im, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, unitPt_im, unitPt_im, Real.sin_sub_pi_div_two]
    dsimp [qStarMinus]; rw [← hα_def, ← ht1_def, ← hs_def, h2]; field_simp [ne_of_gt hs0]; ring

lemma qStarMinus_inDiskExt {R u : ℝ} (hR : 1 < R) :
    InDiskExt R (-u) (qStarMinus R u) := by
  set α := alphaStar R 1 with hα_def
  set t1 := t1Star R with ht1_def
  have ht1 : 0 < t1 := t1Star_pos hR
  have hα0 : 0 < α := alphaStar_pos hR
  have hαpi : α < Real.pi / 2 := alphaStar_lt_half_pi hR
  have hrad : 1 ≤ √(1 + t1 ^ 2) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hproj := projExt_qStarMinus (u := u) hR
  have hcenter : R1Val R • unitPt (-u) = unitPt (-u + α) + Real.tan α • unitPt (-u + α - Real.pi / 2) := by
    have hca : Real.cos α = 1 / R1Val R := cos_alphaStar_eq_inv_R1 hR
    have hca_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
    have hR1 : R1Val R = 1 / Real.cos α := by rw [hca, one_div_one_div]
    apply Complex.ext
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, unitPt_re, unitPt_re, unitPt_re, Real.cos_sub_pi_div_two,
          Real.tan_eq_sin_div_cos, hR1, Real.cos_add, Real.sin_add]
      have : Real.cos α ≠ 0 := ne_of_gt hca_pos
      field_simp
      rw [show Real.cos α * (Real.cos α * Real.cos (-u) - Real.sin (-u) * Real.sin α) +
            Real.sin α * (Real.cos α * Real.sin (-u) + Real.cos (-u) * Real.sin α) =
            (Real.cos α ^ 2 + Real.sin α ^ 2) * Real.cos (-u) by ring,
          Real.cos_sq_add_sin_sq, one_mul]
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, unitPt_im, unitPt_im, unitPt_im, Real.sin_sub_pi_div_two,
          Real.tan_eq_sin_div_cos, hR1, Real.cos_add, Real.sin_add]
      have : Real.cos α ≠ 0 := ne_of_gt hca_pos
      field_simp
      rw [show Real.cos α * (Real.cos α * Real.sin (-u) + Real.cos (-u) * Real.sin α) +
            -(Real.sin α * (Real.cos α * Real.cos (-u) - Real.sin (-u) * Real.sin α)) =
            (Real.cos α ^ 2 + Real.sin α ^ 2) * Real.sin (-u) by ring,
          Real.cos_sq_add_sin_sq, one_mul]
  have hdist : dist (projExt (qStarMinus R u)) (R1Val R • unitPt (-u)) = r1Val R := by
    rw [dist_eq_norm, hproj, ← hα_def, ← ht1_def, hcenter]
    have hsub : (unitPt (-u + α) + t1 • unitPt (-u + α - Real.pi / 2)) -
        (unitPt (-u + α) + Real.tan α • unitPt (-u + α - Real.pi / 2)) =
        (-r1Val R) • unitPt (-u + α - Real.pi / 2) := by
      have ht1_eq : t1 - Real.tan α = -r1Val R := by rw [ht1_def, hα_def]; unfold t1Star; ring
      rw [← ht1_eq, sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (r1Val_pos hR), norm_unitPt, mul_one]
  have hat_lt : Real.arctan t1 < α := by
    have : t1 < Real.tan α := by rw [ht1_def, hα_def]; unfold t1Star; linarith [r1Val_pos hR]
    calc Real.arctan t1 < Real.arctan (Real.tan α) := Real.arctan_strictMono this
      _ = α := Real.arctan_tan (by linarith) hαpi
  refine ⟨hrad, ?_, hdist.le⟩
  change |(-u + α - Real.arctan t1) - -u| ≤ α
  rw [show -u + α - Real.arctan t1 - -u = α - Real.arctan t1 by ring, abs_of_pos (by linarith)]
  linarith [Real.arctan_nonneg.mpr ht1.le]

lemma psiMinus1_qStarMinus {R u : ℝ} (hR : 1 < R) :
    psiMinus1 (qStarMinus R u) = -u + halfG1 R := by
  unfold psiMinus1 qStarMinus
  simp only
  rw [F1_sqrt_one_add_sq (t1Star_pos hR).le, t1Star_eq_alphaStar_sub_halfG1 hR]
  ring

lemma psiMinus1_le_on_disk {R u : ℝ} (hR : 1 < R) {Q : ℝ × ℝ} (hQ : InDiskExt R (-u) Q) :
    psiMinus1 Q ≤ -u + halfG1 R := by
  have hC : InOtildeOne (R1Val R, -u) := (R1Val_gt_one hR).le
  have hlip := (abs_le.mp (psiMinus1_lipschitz hC hQ.1)).2
  have hle : |(R1Val R, -u).2 - Q.2| ≤ gammaRad (R1Val R, -u).1 + gammaRad Q.1 := by
    simp only
    rw [abs_sub_comm, ← alphaStar_eq_gammaRad_R1Val hR]
    linarith [hQ.2.1, gammaRad_nonneg Q.1]
  have hd : dExt (R1Val R, -u) Q ≤ r1Val R := by
    rw [dExt_eq_norm_sub hle, norm_sub_rev]
    simpa [dist_eq_norm, projExt] using hQ.2.2
  have hpsiC : psiMinus1 (R1Val R, -u) = -u - F1 (R1Val R) := rfl
  unfold halfG1
  linarith

lemma qStarMinus_zero_coords {R : ℝ} (hR : 1 < R) :
    (projExt (qStarMinus R 0)).re = R1Val R - r1Val R * √(R1Val R ^ 2 - 1) / R1Val R ∧
    (projExt (qStarMinus R 0)).im = r1Val R / R1Val R := by
  set R1 := R1Val R with hR1_def
  set r1 := r1Val R with hr1_def
  set α := alphaStar R 1 with hα_def
  have hR1 : 1 < R1 := R1Val_gt_one hR
  have hR1ne : R1 ≠ 0 := by linarith
  have hproj0 : projExt (qStarMinus R 0) = unitPt α + t1Star R • unitPt (α - Real.pi / 2) := by
    simpa [hα_def] using projExt_qStarMinus (u := 0) hR
  have hcosα : Real.cos α = 1 / R1 := cos_alphaStar_eq_inv_R1 hR
  have hsinα : Real.sin α = √(R1 ^ 2 - 1) / R1 := by
    rw [hα_def, alphaStar_eq_gammaRad_R1Val hR, sin_gammaRad hR1.le]
  have ht1_eq : t1Star R = √(R1 ^ 2 - 1) - r1 := by
    unfold t1Star; rw [tan_alphaStar hR, ← hR1_def, ← hr1_def]
  have hsq1 : √(R1 ^ 2 - 1) ^ 2 = R1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  constructor
  · rw [hproj0, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, unitPt_re, unitPt_re, Real.cos_sub_pi_div_two,
        hcosα, hsinα, ht1_eq]
    field_simp
    nlinarith only [hsq1]
  · rw [hproj0, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, unitPt_im, unitPt_im, Real.sin_sub_pi_div_two,
        hcosα, hsinα, ht1_eq]
    field_simp; ring

lemma psiMinus1_eq_iff_qStarMinus {R u : ℝ} (hR : 1 < R) {Q : ℝ × ℝ} (hQ : InDiskExt R (-u) Q) :
    psiMinus1 Q = -u + halfG1 R ↔ Q = qStarMinus R u := by
  constructor
  · intro heq
    set R1 := R1Val R with hR1_def
    set r1 := r1Val R with hr1_def
    set α := alphaStar R 1 with hα_def
    have hR1 : 1 < R1 := R1Val_gt_one hR
    have hr1 : 0 < r1 := r1Val_pos hR
    have hα0 : 0 < α := alphaStar_pos hR
    have hαpi : α < Real.pi / 2 := alphaStar_lt_half_pi hR
    set Q' : ℝ × ℝ := (Q.1, Q.2 + u) with hQ'_def
    have hQ'1 : 1 ≤ Q'.1 := hQ.1
    have hQ'ang : |Q'.2| ≤ α := by simpa [hQ'_def, sub_eq_add_neg] using hQ.2.1
    have hQ'dist : ‖projExt Q' - (R1 : ℂ)‖ ≤ r1 := by
      have h := hQ.2.2
      change dist (projExt Q) (projExt (R1, -u)) ≤ r1 at h
      rw [dist_projExt] at h
      have hp : projExt (R1, 0) = (R1 : ℂ) := by
        apply Complex.ext
        · rw [projExt_re, Real.cos_zero, mul_one, Complex.ofReal_re]
        · rw [projExt_im, Real.sin_zero, mul_zero, Complex.ofReal_im]
      rw [← hp, norm_sub_projExt]
      simpa [hQ'_def, sub_eq_add_neg] using h
    have hpsiQ' : psiMinus1 Q' = halfG1 R := by
      unfold psiMinus1 at heq ⊢; rw [hQ'_def]; dsimp; linarith
    have hQ'neC : projExt Q' ≠ (R1 : ℂ) := by
      intro hC
      have hp : projExt (R1, 0) = (R1 : ℂ) := by
        apply Complex.ext
        · rw [projExt_re, Real.cos_zero, mul_one, Complex.ofReal_re]
        · rw [projExt_im, Real.sin_zero, mul_zero, Complex.ofReal_im]
      have hEq : Q' = (R1, 0) := projExt_inj_on_strip (by linarith) (by linarith)
        (hC.trans hp.symm) (by simp only [sub_zero]; linarith)
      rw [hEq] at hpsiQ'
      unfold psiMinus1 halfG1 at hpsiQ'; simp only [← hR1_def, ← hr1_def] at hpsiQ'; linarith
    set qx := Q'.1 * Real.cos Q'.2 with hqx_def
    set qy := Q'.1 * Real.sin Q'.2 with hqy_def
    set dx := qx - R1 with hdx_def
    set dy := qy with hdy_def
    set L := ‖projExt Q' - (R1 : ℂ)‖ with hL_def
    have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hQ'neC)
    have hLsq : dx ^ 2 + dy ^ 2 = L ^ 2 := by
      rw [hL_def, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          projExt_re, projExt_im, Complex.ofReal_re, Complex.ofReal_im, ← hqx_def, ← hqy_def, hdx_def, hdy_def]
      ring
    let x : ℝ → ℝ := fun t => R1 + t * dx
    let y : ℝ → ℝ := fun t => t * dy
    let r : ℝ → ℝ := fun t => √(x t ^ 2 + y t ^ 2)
    have hr_gt1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, 1 < r t := by
      intro t ht
      have hdist_t : √((x t - R1) ^ 2 + (y t) ^ 2) = t * L := by
        rw [show (x t - R1) ^ 2 + (y t) ^ 2 = t ^ 2 * (dx ^ 2 + dy ^ 2) by dsimp [x, y]; ring,
            hLsq, ← mul_pow, Real.sqrt_sq (mul_nonneg ht.1 hLpos.le)]
      have htri : R1 - t * L ≤ r t := by
        have h1 : ‖(R1 : ℂ)‖ - ‖(⟨x t, y t⟩ : ℂ)‖ ≤ ‖(R1 : ℂ) - ⟨x t, y t⟩‖ :=
          le_trans (le_abs_self _) (abs_norm_sub_norm_le _ _)
        have hn1 : ‖(R1 : ℂ)‖ = R1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hn2 : ‖(⟨x t, y t⟩ : ℂ)‖ = r t := by
          rw [Complex.norm_def, Complex.normSq_apply]; dsimp [r]; congr 1; ring
        have hn3 : ‖(R1 : ℂ) - ⟨x t, y t⟩‖ = t * L := by
          rw [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.ofReal_re, Complex.ofReal_im, ← hdist_t]
          congr 1; ring
        rw [hn1, hn2, hn3] at h1; linarith
      have hR1r1 : R1 - r1 = 1 := by linarith [R1Val_eq_one_add_r1Val hR]
      nlinarith [ht.2]
    have hx_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < x t := by
      intro t ht
      have hqx_pos : 0 < qx := mul_pos (by linarith)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_le.mp hQ'ang], by linarith [abs_le.mp hQ'ang]⟩)
      have hxt : x t = (1 - t) * R1 + t * qx := by dsimp [x]; rw [hdx_def]; ring
      rw [hxt]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · have h1 : 0 ≤ (1 - t) * R1 := mul_nonneg (by linarith [ht.2]) (by linarith)
        have h2 : 0 < t * qx := mul_pos ht0 hqx_pos
        linarith
    let φ : ℝ → ℝ := fun t => Real.arctan (y t / x t)
    let g : ℝ → ℝ := fun t => φ t - F1 (r t)
    have hφ1 : φ 1 = Q'.2 := by
      have h1 : y 1 / x 1 = Real.tan Q'.2 := by
        dsimp [x, y]; rw [hdx_def, hqx_def, hqy_def,
          show R1 + 1 * (Q'.1 * Real.cos Q'.2 - R1) = Q'.1 * Real.cos Q'.2 by ring, one_mul,
          Real.tan_eq_sin_div_cos]
        have : Q'.1 ≠ 0 := by linarith
        field_simp
      dsimp [φ]; rw [h1, Real.arctan_tan (by linarith [abs_le.mp hQ'ang]) (by linarith [abs_le.mp hQ'ang])]
    have hr1_eq : r 1 = Q'.1 := by
      dsimp [r, x, y]; rw [hdx_def, hqx_def, hqy_def,
        show (R1 + 1 * (Q'.1 * Real.cos Q'.2 - R1)) ^ 2 + (1 * (Q'.1 * Real.sin Q'.2)) ^ 2 = Q'.1 ^ 2 by
          nlinarith [Real.sin_sq_add_cos_sq Q'.2], Real.sqrt_sq (by linarith)]
    have hg0 : g 0 = -F1 R1 := by
      have hr0 : r 0 = R1 := by simp [r, x, y, Real.sqrt_sq (by linarith : 0 ≤ R1)]
      simp [g, φ, y, hr0]
    have hg1 : g 1 = halfG1 R := by dsimp [g]; rw [hφ1, hr1_eq]; exact hpsiQ'
    have hgd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g ((x t * dy - y t * dx - √(r t ^ 2 - 1) * (x t * dx + y t * dy)) / r t ^ 2) t := by
      intro t ht
      have hxt : 0 < x t := hx_pos t ⟨ht.1, ht.2.le⟩
      have hrt : 1 < r t := hr_gt1 t ht
      have hrt0 : 0 < r t := lt_trans zero_lt_one hrt
      have hrt_sq : r t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
      have hdx' : HasDerivAt x dx t := by
        have hf : x = fun u => R1 + u * dx := rfl
        rw [hf]; convert (hasDerivAt_const t R1).add ((hasDerivAt_id' t).mul_const dx) using 1; ring
      have hdy' : HasDerivAt y dy t := by
        have hf : y = fun u => u * dy := rfl
        rw [hf]; convert (hasDerivAt_id' t).mul_const dy using 1; ring
      have hdiv : HasDerivAt (fun u => y u / x u) ((dy * x t - y t * dx) / x t ^ 2) t :=
        hdy'.div hdx' (ne_of_gt hxt)
      have hdφ : HasDerivAt φ ((x t * dy - y t * dx) / r t ^ 2) t := by
        have h := (Real.hasDerivAt_arctan (y t / x t)).comp t hdiv
        have hf : φ = Real.arctan ∘ (fun u => y u / x u) := rfl
        rw [hf]; convert h using 1
        have : x t ≠ 0 := ne_of_gt hxt
        rw [hrt_sq]; field_simp
      have hr2 : HasDerivAt (fun u => x u ^ 2 + y u ^ 2) (2 * (x t * dx + y t * dy)) t := by
        convert (hdx'.pow 2).add (hdy'.pow 2) using 1; ring
      have hdr : HasDerivAt r ((x t * dx + y t * dy) / r t) t := by
        have h := hr2.sqrt (by positivity)
        have hf : r = fun u => √(x u ^ 2 + y u ^ 2) := rfl
        rw [hf]; convert h using 1; ring
      have hdF : HasDerivAt (fun u => F1 (r u)) ((√(r t ^ 2 - 1) / r t ^ 2) * (x t * dx + y t * dy)) t := by
        have h := (hasDerivAt_F1 hrt).comp t hdr
        have hf : (fun u => F1 (r u)) = F1 ∘ r := rfl
        rw [hf]; convert h using 1; field_simp [ne_of_gt hrt0]
      have hf : g = fun u => φ u - F1 (r u) := rfl
      rw [hf]; convert hdφ.sub hdF using 1; ring
    have hderiv_le_L : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        (x t * dy - y t * dx - √(r t ^ 2 - 1) * (x t * dx + y t * dy)) / r t ^ 2 ≤ L := by
      intro t ht
      have hrt : 1 < r t := hr_gt1 t ht
      have hrt_sq : r t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
      set rt := r t with hrt_def
      set u := √(rt ^ 2 - 1) with hu_def
      have hu_sq : u ^ 2 = rt ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hrt, hrt_def])
      set A := x t * dy - y t * dx with hA_def
      set B := x t * dx + y t * dy with hB_def
      have hAB : A ^ 2 + B ^ 2 = rt ^ 2 * L ^ 2 := by rw [hrt_def, hrt_sq, ← hLsq, hA_def, hB_def]; ring
      have hcs : (A - u * B) ^ 2 ≤ (rt ^ 2 * L) ^ 2 := by
        have hnn := sq_nonneg (u * A + B)
        nlinarith only [hAB, hu_sq, hnn]
      rw [div_le_iff₀ (show 0 < rt ^ 2 by positivity)]
      have hrtL : 0 < rt ^ 2 * L := by positivity
      nlinarith only [hcs, hrtL]
    have hgap : g 1 - g 0 = r1 := by rw [hg1, hg0]; unfold halfG1; rw [← hR1_def, ← hr1_def]; ring
    have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
      have hcr : ContinuousOn r (Set.Icc 0 1) := by fun_prop
      have hr_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ r t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [hr1_eq]; exact hQ'1
        · exact (hr_gt1 t ⟨ht.1, hlt⟩).le
      have hcφ : ContinuousOn φ (Set.Icc 0 1) :=
        Real.continuous_arctan.comp_continuousOn
          ((by fun_prop : ContinuousOn y (Set.Icc 0 1)).div (by fun_prop) (fun t ht => ne_of_gt (hx_pos t ht)))
      exact hcφ.sub (continuousOn_F1.comp hcr (fun t ht => hr_ge t ht))
    have hL_eq : L = r1 := by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one hcont_g (fun t ht => hgd t ⟨ht.1.le, ht.2⟩)
      rw [hgap, sub_zero, div_one] at hslope
      have hleL := hderiv_le_L c ⟨hc.1.le, hc.2⟩
      linarith
    set g'0 := (R1 * dy - √(R1 ^ 2 - 1) * (R1 * dx)) / R1 ^ 2 with hg'0_def
    have hg'0_eq : g'0 = L := by
      have hle0 : g'0 ≤ L := by
        have h0 := hderiv_le_L 0 ⟨le_rfl, zero_lt_one⟩
        simpa [x, y, r, Real.sqrt_sq (by linarith : 0 ≤ R1), hg'0_def] using h0
      by_contra hne
      have hlt0 : g'0 < L := lt_of_le_of_ne hle0 hne
      let dFun : ℝ → ℝ := fun t => (x t * dy - y t * dx - √(r t ^ 2 - 1) * (x t * dx + y t * dy)) / r t ^ 2
      have hdFun0 : dFun 0 = g'0 := by
        simp [dFun, x, y, r, Real.sqrt_sq (by linarith : 0 ≤ R1), hg'0_def]
      have hcd : ContinuousAt dFun 0 := by
        have hr0 : r 0 = R1 := by simp [r, x, y, Real.sqrt_sq (by linarith : 0 ≤ R1)]
        refine ContinuousAt.div ?_ (by fun_prop) (by rw [hr0]; positivity)
        have h1 : ContinuousAt (fun t => x t * dy - y t * dx) 0 := by fun_prop
        have h2 : ContinuousAt (fun t => √(r t ^ 2 - 1) * (x t * dx + y t * dy)) 0 := by fun_prop
        exact h1.sub h2
      obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp hcd ((L - g'0) / 2) (by linarith)
      set t₀ := min (1 / 2 : ℝ) (δ / 2) with ht₀_def
      have ht₀ : 0 < t₀ := lt_min (by norm_num) (by linarith)
      have ht₀1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g _ ht₀
        (hcont_g.mono (fun u hu => ⟨hu.1, le_trans hu.2 ht₀1.le⟩))
        (fun u hu => hgd u ⟨hu.1.le, lt_trans hu.2 ht₀1⟩)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g _ ht₀1
        (hcont_g.mono (fun u hu => ⟨le_trans ht₀.le hu.1, hu.2⟩))
        (fun u hu => hgd u ⟨le_trans ht₀.le hu.1.le, hu.2⟩)
      have hc₁_lt : dFun c₁ < (L + g'0) / 2 := by
        have hdist : dist c₁ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hc₁.1]
          exact lt_trans hc₁.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        have h1 := (abs_lt.mp (by simpa [Real.dist_eq, hdFun0] using hcl hdist)).2
        linarith
      have h1 : g t₀ - g 0 < ((L + g'0) / 2) * t₀ := by
        rw [sub_zero, eq_div_iff (ne_of_gt ht₀)] at hs₁
        dsimp [dFun] at hc₁_lt; nlinarith only [hs₁, hc₁_lt, ht₀]
      have h2 : g 1 - g t₀ ≤ L * (1 - t₀) := by
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr ht₀1))] at hs₂
        have := hderiv_le_L c₂ ⟨le_trans ht₀.le hc₂.1.le, hc₂.2⟩
        nlinarith only [hs₂, this, ht₀1]
      nlinarith only [h1, h2, hgap, hL_eq, ht₀, hlt0]
    have hR1ne : R1 ≠ 0 := by linarith
    have hcs_eq : √(R1 ^ 2 - 1) * dy + dx = 0 := by
      set u := √(R1 ^ 2 - 1) with hu_def
      have h1 : dy - u * dx = R1 * L := by
        have hmul := (div_eq_iff (by positivity : R1 ^ 2 ≠ 0)).mp hg'0_eq
        nlinarith only [hmul, hR1]
      have hsq1 : u ^ 2 = R1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hR1])
      have h0 : (u * dy + dx) ^ 2 = (u ^ 2 + 1) * (dx ^ 2 + dy ^ 2) - (dy - u * dx) ^ 2 := by ring
      rw [hsq1, hLsq, h1] at h0
      exact sq_eq_zero_iff.mp (by nlinarith only [h0])
    have hdy_eq : dy = r1 / R1 := by
      set u := √(R1 ^ 2 - 1) with hu_def
      have h1 : dy - u * dx = R1 * r1 := by
        rw [hL_eq] at hg'0_eq
        have hmul := (div_eq_iff (by positivity : R1 ^ 2 ≠ 0)).mp hg'0_eq
        nlinarith only [hmul, hR1]
      have hsq1 : u ^ 2 = R1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hR1])
      have hdx_neg : dx = -u * dy := by linarith only [hcs_eq]
      have h2 : R1 ^ 2 * dy = R1 * r1 := by
        calc R1 ^ 2 * dy = (u ^ 2 + 1) * dy := by rw [hsq1]; ring
          _ = dy - u * (-u * dy) := by ring
          _ = dy - u * dx := by rw [← hdx_neg]
          _ = R1 * r1 := h1
      exact (eq_div_iff hR1ne).mpr (by nlinarith only [h2, hR1])
    have hdx_eq : dx = -r1 * √(R1 ^ 2 - 1) / R1 := by
      rw [show dx = -√(R1 ^ 2 - 1) * dy by linarith only [hcs_eq], hdy_eq]; ring
    obtain ⟨hq0_re', hq0_im'⟩ := qStarMinus_zero_coords hR
    have hq0_re : (projExt (qStarMinus R 0)).re = qx := by
      rw [hq0_re', ← hR1_def, ← hr1_def, show qx = R1 + dx by rw [hdx_def]; ring, hdx_eq]; ring
    have hq0_im : (projExt (qStarMinus R 0)).im = qy := by
      rw [hq0_im', ← hR1_def, ← hr1_def, show qy = dy from hdy_def.symm, hdy_eq]
    have hproj_eq : projExt Q' = projExt (qStarMinus R 0) := by
      apply Complex.ext
      · rw [projExt_re, ← hqx_def, hq0_re]
      · rw [projExt_im, ← hqy_def, hq0_im]
    have hq0_in := qStarMinus_inDiskExt (u := 0) hR
    have hQ'_eq : Q' = qStarMinus R 0 := projExt_inj_on_strip (by linarith) (by linarith [hq0_in.1]) hproj_eq
      (by
        have h1 : |Q'.2| ≤ α := hQ'ang
        have h2 : |(qStarMinus R 0).2| ≤ α := by simpa [hα_def] using hq0_in.2.1
        have := abs_sub_le Q'.2 0 (qStarMinus R 0).2
        rw [sub_zero, zero_sub, abs_neg] at this; linarith)
    exact Prod.ext (by
      have h1 := congrArg Prod.fst hQ'_eq
      rw [hQ'_def] at h1; dsimp [qStarMinus] at h1 ⊢; exact h1) (by
      have h2 := congrArg Prod.snd hQ'_eq
      rw [hQ'_def] at h2; dsimp [qStarMinus] at h2 ⊢; linarith)
  · rintro rfl
    exact psiMinus1_qStarMinus hR

lemma inDiskExt_neg_iff {R u : ℝ} {Q : ℝ × ℝ} :
    InDiskExt R u Q ↔ InDiskExt R (-u) (Q.1, -Q.2) := by
  unfold InDiskExt
  have h1 : |-Q.2 - -u| = |Q.2 - u| := by rw [show -Q.2 - -u = -(Q.2 - u) by ring, abs_neg]
  have h2 : dist (projExt (Q.1, -Q.2)) (R1Val R • unitPt (-u)) = dist (projExt Q) (R1Val R • unitPt u) := by
    change dist (projExt (Q.1, -Q.2)) (projExt (R1Val R, -u)) = dist (projExt Q) (projExt (R1Val R, u))
    rw [dist_projExt, dist_projExt, h1]
  simp only [h1, h2]

lemma halfPlane_mem_base (v : ℝ) : InHalfPlaneExt v (1, v) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · simp [Real.pi_pos]
  · simp

lemma psiPlus1_le_on_halfPlane {v : ℝ} {Q : ℝ × ℝ} (hQ : InHalfPlaneExt v Q) :
    psiPlus1 Q ≤ -v + Real.pi / 2 - 1 := by
  unfold psiPlus1
  set δ := Q.2 - v with hδ_def
  have hδ : |δ| < Real.pi / 2 := hQ.2.1
  have hsc : 1 ≤ Q.1 * Real.cos δ := hQ.2.2
  suffices h : 1 - Real.pi / 2 ≤ δ + F1 Q.1 by linarith
  rcases le_or_gt 0 δ with hδ0 | hδneg
  · linarith [F1_nonneg hQ.1, Real.pi_gt_three]
  · set θ := -δ with hθ_def
    have hθ0 : 0 < θ := by linarith
    have hθpi : θ < Real.pi / 2 := by linarith [(abs_lt.mp hδ).1]
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
    have hge : 1 / Real.cos θ ≤ Q.1 := by
      rw [div_le_iff₀ hc]; simpa [hθ_def, Real.cos_neg] using hsc
    have hF : Real.tan θ - θ ≤ F1 Q.1 := by
      rw [← F1_inv_cos hθ0.le hθpi]
      exact monotoneOn_F1 ((one_le_div hc).mpr (Real.cos_le_one θ)) hQ.1 hge
    suffices hmin : 1 - Real.pi / 2 ≤ Real.tan θ - 2 * θ by linarith
    let f : ℝ → ℝ := fun t => Real.tan t - 2 * t
    have hfp : f (Real.pi / 4) = 1 - Real.pi / 2 := by dsimp [f]; rw [Real.tan_pi_div_four]; ring
    rw [← hfp]
    rcases le_total θ (Real.pi / 4) with hle | hge'
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      have hcont : ContinuousOn f (Set.Icc θ (Real.pi / 4)) := by
        refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
        intro t ht
        exact (Real.continuousAt_tan.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩))).continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo θ (Real.pi / 4), HasDerivAt f (1 / Real.cos t ^ 2 - 2) t := by
        intro t ht
        have hc' : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩)
        have hf : f = fun x => Real.tan x - 2 * x := rfl
        rw [hf]; convert (Real.hasDerivAt_tan hc').sub ((hasDerivAt_id' t).const_mul 2) using 1; ring
      obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
      have hcos_ge : √2 / 2 ≤ Real.cos c := by
        rw [← Real.cos_pi_div_four]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc'.1], by linarith [hc'.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hc'.2.le
      have hrt2 : 0 ≤ √2 / 2 := by positivity
      have hcos_sq : 1 / 2 ≤ Real.cos c ^ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hder : 1 / Real.cos c ^ 2 - 2 ≤ 0 := by
        have : 0 < Real.cos c ^ 2 := by linarith
        rw [sub_nonpos, div_le_iff₀ this]; linarith
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope; nlinarith
    · rcases eq_or_lt_of_le hge' with heq | hlt
      · rw [heq]
      have hcont : ContinuousOn f (Set.Icc (Real.pi / 4) θ) := by
        refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
        intro t ht
        exact (Real.continuousAt_tan.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩))).continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo (Real.pi / 4) θ, HasDerivAt f (1 / Real.cos t ^ 2 - 2) t := by
        intro t ht
        have hc' : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩)
        have hf : f = fun x => Real.tan x - 2 * x := rfl
        rw [hf]; convert (Real.hasDerivAt_tan hc').sub ((hasDerivAt_id' t).const_mul 2) using 1; ring
      obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
      have hcos_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc'.1, Real.pi_pos], by linarith [hc'.2]⟩
      have hcos_le : Real.cos c ≤ √2 / 2 := by
        rw [← Real.cos_pi_div_four]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hc'.1, Real.pi_pos], by linarith [hc'.2]⟩ hc'.1.le
      have hcos_sq : Real.cos c ^ 2 ≤ 1 / 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hder : 0 ≤ 1 / Real.cos c ^ 2 - 2 := by
        have : 0 < Real.cos c ^ 2 := by positivity
        rw [sub_nonneg, le_div_iff₀ this]; linarith
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope; nlinarith

/-- Non-wrapping exterior witness: when `0 ≤ u + X.2 < α^* + γ(X.1)` and `dExt X (R₁, -u) > r₁`,
    the point `Q` on the straight segment `[X, C]` at distance `r₁` from `C` lies in `D_{-u}(R)`
    with `dExt X Q = dExt X (R₁, -u) - r₁`. -/
lemma distDiskExt_nonwrap_witness {R u : ℝ} {X : ℝ × ℝ}
    (hR : 1 < R) (hX : InOtildeOne X) (hδ0 : 0 ≤ u + X.2)
    (hwrap : u + X.2 < alphaStar R 1 + gammaRad X.1)
    (hXC : dExt X (R1Val R, -u) = √(X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)))
    (hgt : r1Val R < dExt X (R1Val R, -u)) :
    ∃ Q : ℝ × ℝ, InDiskExt R (-u) Q ∧ dExt X Q = dExt X (R1Val R, -u) - r1Val R := by
  have hX1 : 1 ≤ X.1 := hX
  set C : ℝ × ℝ := (R1Val R, -u) with hC_def
  set d := dExt X C with hd_def
  have hd0 : 0 < d := lt_trans (r1Val_pos hR) hgt
  set t := 1 - r1Val R / d with ht_def
  have ht0 : 0 < t := by rw [ht_def, sub_pos, div_lt_one hd0]; exact hgt
  have ht1 : t < 1 := by rw [ht_def, sub_lt_self_iff]; exact div_pos (r1Val_pos hR) hd0
  set δ := u + X.2 with hδ_def
  have hδpi : δ < Real.pi := by linarith [alphaStar_lt_half_pi hR, gammaRad_lt_half_pi hX1]
  set qx := (1 - t) * (X.1 * Real.cos δ) + t * R1Val R with hqx_def
  set qy := (1 - t) * (X.1 * Real.sin δ) with hqy_def
  set qs := √(qx ^ 2 + qy ^ 2) with hqs_def
  have hqs_gt1 : 1 < qs := by
    rcases eq_or_lt_of_le hδ0 with hδeq | hδpos
    · have hqx : 1 < qx := by rw [hqx_def, ← hδeq, Real.cos_zero, mul_one]; nlinarith [R1Val_gt_one hR]
      have hqy : qy = 0 := by rw [hqy_def, ← hδeq, Real.sin_zero, mul_zero, mul_zero]
      rw [hqs_def, hqy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]; exact hqx
    · have h := seg_norm_gt_one (R1Val_gt_one hR).le hX1 hδpos
        (by rw [← alphaStar_eq_gammaRad_R1Val hR]; exact hwrap) (sub_pos.mpr ht1) (by linarith)
      simpa [hqs_def, hqx_def, hqy_def, sub_sub_cancel, add_comm] using h
  have hqs0 : 0 < qs := lt_trans zero_lt_one hqs_gt1
  set qφ_rel := Real.arccos (qx / qs) with hqφ_def
  set Q : ℝ × ℝ := (qs, -u + qφ_rel) with hQ_def
  have hqy0 : 0 ≤ qy := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδpi.le))
  have hqs_sq : qs ^ 2 = qx ^ 2 + qy ^ 2 := Real.sq_sqrt (by positivity)
  have hQ_rot : projExt (qs, qφ_rel) = ⟨qx, qy⟩ := by
    have hle1 : qx / qs ≤ 1 := by
      rw [div_le_one hqs0]; have : qx ^ 2 ≤ qs ^ 2 := by rw [hqs_sq]; nlinarith
      nlinarith
    have hge1 : -1 ≤ qx / qs := by
      rw [le_div_iff₀ hqs0]; have : qx ^ 2 ≤ qs ^ 2 := by rw [hqs_sq]; nlinarith
      nlinarith
    apply Complex.ext
    · rw [projExt_re]; dsimp; rw [hqφ_def, Real.cos_arccos hge1 hle1]; field_simp [ne_of_gt hqs0]
    · rw [projExt_im]; dsimp; rw [hqφ_def, Real.sin_arccos]
      have h1 : 1 - (qx / qs) ^ 2 = qy ^ 2 / qs ^ 2 := by
        have : qs ≠ 0 := ne_of_gt hqs0; field_simp; linarith
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hqy0, Real.sqrt_sq hqs0.le]
      field_simp [ne_of_gt hqs0]
  have hd_sq : (X.1 * Real.cos δ - R1Val R) ^ 2 + (X.1 * Real.sin δ) ^ 2 = d ^ 2 := by
    have hsq : d ^ 2 = X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos δ := by
      have hR1p : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
      have hmul : 0 ≤ X.1 * R1Val R := mul_nonneg (by linarith only [hX1]) hR1p.le
      rw [hXC, Real.sq_sqrt]
      nlinarith only [Real.cos_le_one δ, sq_nonneg (X.1 - R1Val R), hmul]
    nlinarith only [hsq, Real.sin_sq_add_cos_sq δ]
  have hdist_QC : dist (projExt Q) (R1Val R • unitPt (-u)) = r1Val R := by
    have habs : |Q.2 - C.2| = |qφ_rel - 0| := by rw [hQ_def, hC_def]; simp
    have hEq : dist (projExt Q) (projExt C) = dist (projExt (qs, qφ_rel)) (projExt (R1Val R, 0)) := by
      rw [dist_projExt, dist_projExt, habs, hQ_def, hC_def]
    change dist (projExt Q) (projExt C) = r1Val R
    rw [hEq, dist_eq_norm, hQ_rot]
    have hpC : projExt (R1Val R, 0) = (R1Val R : ℂ) := by
      apply Complex.ext
      · rw [projExt_re, Real.cos_zero, mul_one, Complex.ofReal_re]
      · rw [projExt_im, Real.sin_zero, mul_zero, Complex.ofReal_im]
    rw [hpC, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
    have hsub1 : qx - R1Val R = (1 - t) * (X.1 * Real.cos δ - R1Val R) := by rw [hqx_def]; ring
    have hsub2 : qy - 0 = (1 - t) * (X.1 * Real.sin δ) := by rw [hqy_def]; ring
    have hsum_sq : (1 - t) * (X.1 * Real.cos δ - R1Val R) * ((1 - t) * (X.1 * Real.cos δ - R1Val R)) +
        (1 - t) * (X.1 * Real.sin δ) * ((1 - t) * (X.1 * Real.sin δ)) = ((1 - t) * d) ^ 2 := by
      calc _ = (1 - t) ^ 2 * ((X.1 * Real.cos δ - R1Val R) ^ 2 + (X.1 * Real.sin δ) ^ 2) := by ring
        _ = (1 - t) ^ 2 * d ^ 2 := by rw [hd_sq]
        _ = ((1 - t) * d) ^ 2 := by ring
    rw [hsub1, hsub2, hsum_sq, Real.sqrt_sq (mul_nonneg (by linarith) hd0.le), ht_def]
    field_simp [ne_of_gt hd0]; ring
  have hqx_pos : 0 < qx := by
    have hsub1 : qx - R1Val R = (1 - t) * (X.1 * Real.cos δ - R1Val R) := by rw [hqx_def]; ring
    have h1t : (1 - t) * d = r1Val R := by rw [ht_def]; field_simp [ne_of_gt hd0]; ring
    have hsq : (qx - R1Val R) ^ 2 + qy ^ 2 = r1Val R ^ 2 := by
      rw [hsub1, hqy_def]
      calc _ = (1 - t) ^ 2 * ((X.1 * Real.cos δ - R1Val R) ^ 2 + (X.1 * Real.sin δ) ^ 2) := by ring
        _ = ((1 - t) * d) ^ 2 := by rw [hd_sq]; ring
        _ = r1Val R ^ 2 := by rw [h1t]
    have hR1 := R1Val_eq_one_add_r1Val hR
    nlinarith only [hsq, hR1, r1Val_pos hR]
  have hqφ_lt : qφ_rel < Real.pi / 2 := by rw [hqφ_def, Real.arccos_lt_pi_div_two]; positivity
  have hqφ_nonneg : 0 ≤ qφ_rel := Real.arccos_nonneg _
  have hQ_in : InDiskExt R (-u) Q := by
    refine ⟨hqs_gt1.le, ?_, hdist_QC.le⟩
    have hstrip : |Q.2 - -u| ≤ Real.pi / 2 := by
      rw [hQ_def]; simp only [sub_neg_eq_add, neg_add_cancel_comm, abs_of_nonneg hqφ_nonneg]; exact hqφ_lt.le
    exact (inDiskExt_abs_angle_lt hR hdist_QC.le hstrip).le
  have hq_c : qs * Real.cos qφ_rel = qx := by
    have := congrArg Complex.re hQ_rot; rwa [projExt_re] at this
  have hq_s : qs * Real.sin qφ_rel = qy := by
    have := congrArg Complex.im hQ_rot; rwa [projExt_im] at this
  have hqφ_le_δ : qφ_rel ≤ δ := by
    have hsin_diff : Real.sin (δ - qφ_rel) = t * R1Val R * Real.sin δ / qs := by
      rw [Real.sin_sub]
      have hnum : qs * (Real.sin δ * Real.cos qφ_rel - Real.cos δ * Real.sin qφ_rel) =
          Real.sin δ * qx - Real.cos δ * qy := by rw [← hq_c, ← hq_s]; ring
      have hsimp : Real.sin δ * qx - Real.cos δ * qy = t * R1Val R * Real.sin δ := by
        rw [hqx_def, hqy_def]; ring
      rw [eq_div_iff (ne_of_gt hqs0)]; linarith only [hnum, hsimp]
    have hsin_nn : 0 ≤ Real.sin (δ - qφ_rel) := by
      rw [hsin_diff]
      have hsinδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδpi.le
      have hR1p : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
      positivity
    by_contra hlt
    push Not at hlt
    have hsin_neg : Real.sin (δ - qφ_rel) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(δ - qφ_rel)) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  have hXQ_le : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1 := by
    have hd_eq : X.2 - Q.2 = δ - qφ_rel := by rw [hQ_def, hδ_def]; ring
    rw [hd_eq, abs_of_nonneg (sub_nonneg.mpr hqφ_le_δ)]
    by_contra hgt_ang
    push Not at hgt_ang
    set θ₁ := qφ_rel + gammaRad qs with hθ₁_def
    set θ₂ := δ - gammaRad X.1 with hθ₂_def
    have hθ : θ₁ < θ₂ := by linarith only [hθ₁_def, hθ₂_def, hgt_ang]
    set θm := (θ₁ + θ₂) / 2 with hθm_def
    have hθ₁_pos : 0 < θ₁ := by linarith only [hθ₁_def, hqφ_nonneg, gammaRad_pos hqs_gt1]
    have hθ₂_lt : θ₂ < alphaStar R 1 := by linarith only [hθ₂_def, hwrap]
    have hθm_pos : 0 < θm := by linarith only [hθm_def, hθ₁_pos, hθ]
    have hθm_lt : θm < Real.pi / 2 := by linarith only [hθm_def, hθ, hθ₂_lt, alphaStar_lt_half_pi hR]
    have h1_ang : gammaRad qs < θm - qφ_rel := by linarith only [hθm_def, hθ₁_def, hθ]
    have h1_lt : θm - qφ_rel < Real.pi / 2 := by linarith only [hθm_lt, hqφ_nonneg]
    have h2_ang : gammaRad X.1 < δ - θm := by linarith only [hθm_def, hθ₂_def, hθ]
    have h2_lt : δ - θm < Real.pi := by linarith only [hδpi, hθm_pos]
    have hQ_re : qs * Real.cos (θm - qφ_rel) < 1 := by
      have hcos := Real.strictAntiOn_cos
        ⟨gammaRad_nonneg qs, by linarith only [gammaRad_lt_half_pi hqs_gt1.le, Real.pi_pos]⟩
        ⟨by linarith only [gammaRad_nonneg qs, h1_ang], by linarith only [h1_lt, Real.pi_pos]⟩ h1_ang
      have : qs * Real.cos (gammaRad qs) = 1 := by rw [cos_gammaRad hqs_gt1.le]; field_simp [ne_of_gt hqs0]
      nlinarith only [hcos, this, hqs0]
    have hX_re : X.1 * Real.cos (δ - θm) < 1 := by
      have hcos := Real.strictAntiOn_cos
        ⟨gammaRad_nonneg X.1, by linarith only [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
        ⟨by linarith only [gammaRad_nonneg X.1, h2_ang], h2_lt.le⟩ h2_ang
      have : X.1 * Real.cos (gammaRad X.1) = 1 := by rw [cos_gammaRad hX1]; field_simp [show X.1 ≠ 0 by linarith only [hX1]]
      nlinarith only [hcos, this, hX1]
    have ha_pos : 0 < qs * Real.sin (θm - qφ_rel) :=
      mul_pos hqs0 (Real.sin_pos_of_pos_of_lt_pi (by linarith only [gammaRad_nonneg qs, h1_ang]) (by linarith only [h1_lt, Real.pi_pos]))
    have hb_pos : 0 < X.1 * Real.sin (δ - θm) :=
      mul_pos (by linarith only [hX1]) (Real.sin_pos_of_pos_of_lt_pi (by linarith only [gammaRad_nonneg X.1, h2_ang]) h2_lt)
    set lam := (qs * Real.sin (θm - qφ_rel)) / (qs * Real.sin (θm - qφ_rel) + X.1 * Real.sin (δ - θm)) with hlam_def
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam < 1 := by rw [hlam_def, div_lt_one (by linarith only [ha_pos, hb_pos])]; linarith only [hb_pos]
    set uw := (1 - lam) * (1 - t) + lam with huw_def
    have huw0 : 0 < uw := by rw [huw_def]; nlinarith only [hlam0, hlam1, ht0, ht1]
    have huw1 : uw < 1 := by rw [huw_def]; nlinarith only [hlam0, hlam1, ht0, ht1]
    set wx := (1 - uw) * R1Val R + uw * (X.1 * Real.cos δ) with hwx_def
    set wy := uw * (X.1 * Real.sin δ) with hwy_def
    have hwx_eq : wx = (1 - lam) * qx + lam * (X.1 * Real.cos δ) := by rw [hwx_def, hqx_def, huw_def]; ring
    have hwy_eq : wy = (1 - lam) * qy + lam * (X.1 * Real.sin δ) := by rw [hwy_def, hqy_def, huw_def]; ring
    have hδpos : 0 < δ := by linarith only [hgt_ang, hqφ_nonneg, gammaRad_nonneg qs, gammaRad_nonneg X.1]
    have hW_gt1 : 1 < √(wx ^ 2 + wy ^ 2) :=
      seg_norm_gt_one (R1Val_gt_one hR).le hX1 hδpos
        (by rw [← alphaStar_eq_gammaRad_R1Val hR]; exact hwrap) huw0 huw1
    have hW_im : wy * Real.cos θm - wx * Real.sin θm = 0 := by
      rw [hwx_eq, hwy_eq]
      have h1 : qy * Real.cos θm - qx * Real.sin θm = -(qs * Real.sin (θm - qφ_rel)) := by
        rw [Real.sin_sub, ← hq_c, ← hq_s]; ring
      have h2 : (X.1 * Real.sin δ) * Real.cos θm - (X.1 * Real.cos δ) * Real.sin θm =
          X.1 * Real.sin (δ - θm) := by rw [Real.sin_sub]; ring
      have hlin : ((1 - lam) * qy + lam * (X.1 * Real.sin δ)) * Real.cos θm -
          ((1 - lam) * qx + lam * (X.1 * Real.cos δ)) * Real.sin θm =
          (1 - lam) * (qy * Real.cos θm - qx * Real.sin θm) +
          lam * ((X.1 * Real.sin δ) * Real.cos θm - (X.1 * Real.cos δ) * Real.sin θm) := by ring
      rw [hlin, h1, h2, hlam_def]
      field_simp [show qs * Real.sin (θm - qφ_rel) + X.1 * Real.sin (δ - θm) ≠ 0 by linarith only [ha_pos, hb_pos]]; ring
    have hW_re : wx * Real.cos θm + wy * Real.sin θm < 1 := by
      rw [hwx_eq, hwy_eq]
      have h1 : qx * Real.cos θm + qy * Real.sin θm = qs * Real.cos (θm - qφ_rel) := by
        rw [Real.cos_sub, ← hq_c, ← hq_s]; ring
      have h2 : (X.1 * Real.cos δ) * Real.cos θm + (X.1 * Real.sin δ) * Real.sin θm =
          X.1 * Real.cos (δ - θm) := by rw [Real.cos_sub]; ring
      have hlin : ((1 - lam) * qx + lam * (X.1 * Real.cos δ)) * Real.cos θm +
          ((1 - lam) * qy + lam * (X.1 * Real.sin δ)) * Real.sin θm =
          (1 - lam) * (qx * Real.cos θm + qy * Real.sin θm) +
          lam * ((X.1 * Real.cos δ) * Real.cos θm + (X.1 * Real.sin δ) * Real.sin θm) := by ring
      rw [hlin, h1, h2]; nlinarith only [hQ_re, hX_re, hlam0, hlam1]
    have hW_re_pos : 0 < wx * Real.cos θm + wy * Real.sin θm := by
      have hwy_pos : 0 < wy := mul_pos huw0 (mul_pos (by linarith only [hX1]) (Real.sin_pos_of_pos_of_lt_pi hδpos hδpi))
      have hsθ : 0 < Real.sin θm := Real.sin_pos_of_pos_of_lt_pi hθm_pos (by linarith only [hθm_lt, Real.pi_pos])
      have hcθ : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθm_pos, Real.pi_pos], hθm_lt⟩
      have hwx_pos : 0 < wx := by nlinarith only [hW_im, hwy_pos, hsθ, hcθ]
      nlinarith only [hwx_pos, hwy_pos, hsθ, hcθ]
    have hW_norm_sq : wx ^ 2 + wy ^ 2 = (wx * Real.cos θm + wy * Real.sin θm) ^ 2 := by
      calc wx ^ 2 + wy ^ 2 = (wx ^ 2 + wy ^ 2) * (Real.sin θm ^ 2 + Real.cos θm ^ 2) := by
            rw [Real.sin_sq_add_cos_sq]; ring
        _ = (wx * Real.cos θm + wy * Real.sin θm) ^ 2 + (wy * Real.cos θm - wx * Real.sin θm) ^ 2 := by ring
        _ = (wx * Real.cos θm + wy * Real.sin θm) ^ 2 := by rw [hW_im]; ring
    have hW_lt1 : √(wx ^ 2 + wy ^ 2) < 1 := by
      rw [hW_norm_sq, Real.sqrt_sq hW_re_pos.le]; exact hW_re
    linarith only [hW_gt1, hW_lt1]
  refine ⟨Q, hQ_in, ?_⟩
  rw [dExt_eq_norm_sub hXQ_le]
  have habs : |X.2 - Q.2| = |δ - qφ_rel| := by rw [hQ_def, hδ_def]; ring_nf
  rw [norm_sub_projExt, habs, show Q.1 = qs from rfl, ← norm_sub_projExt (X.1, δ) (qs, qφ_rel), hQ_rot]
  rw [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, projExt_re, projExt_im]
  have hsub1 : X.1 * Real.cos δ - qx = t * (X.1 * Real.cos δ - R1Val R) := by rw [hqx_def]; ring
  have hsub2 : X.1 * Real.sin δ - qy = t * (X.1 * Real.sin δ) := by rw [hqy_def]; ring
  have hsum_sq2 : t * (X.1 * Real.cos δ - R1Val R) * (t * (X.1 * Real.cos δ - R1Val R)) +
      t * (X.1 * Real.sin δ) * (t * (X.1 * Real.sin δ)) = (t * d) ^ 2 := by
    calc _ = t ^ 2 * ((X.1 * Real.cos δ - R1Val R) ^ 2 + (X.1 * Real.sin δ) ^ 2) := by ring
      _ = (t * d) ^ 2 := by rw [hd_sq]; ring
  rw [hsub1, hsub2, hsum_sq2, Real.sqrt_sq (mul_nonneg ht0.le hd0.le), ht_def]
  field_simp [ne_of_gt hd0]

/-- **Lemma 2.2 (`lem_2_2_calibrations`):** 100% unconditional proof in `Ω̃_1`. -/
theorem lem_2_2_calibrations
    (R : ℝ) (hR : 1 < R) (X : ℝ × ℝ) (hX : InOtildeOne X) :
    (∀ u : ℝ, 0 ≤ u →
      u + X.2 - F1 X.1 - halfG1 R ≤ distDiskExt R (-u) X ∧
      (∀ Q : ℝ × ℝ, InDiskExt R (-u) Q →
        psiMinus1 Q ≤ -u + halfG1 R ∧
        (psiMinus1 Q = -u + halfG1 R ↔ Q = qStarMinus R u)) ∧
      (∀ Q : ℝ × ℝ, InDiskExt R u Q →
        psiPlus1 Q ≤ -u + halfG1 R ∧
        (psiPlus1 Q = -u + halfG1 R ↔ Q = qStarPlus R u))) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u + X.2 →
      distDiskExt R (-u) X =
        if alphaStar R 1 + gammaRad X.1 ≤ u + X.2 then
          u + X.2 + F1 X.1 - halfG1 R
        else
          max 0 (Real.sqrt (X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) - r1Val R)) ∧
    (∀ v : ℝ, 0 ≤ v →
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro u _hu
    refine ⟨?_, ?_, ?_⟩
    · unfold distDiskExt distExtSet
      refine le_csInf ⟨dExt X (R1Val R, -u), (R1Val R, -u), center_inDiskExt hR, rfl⟩ ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hlip := (abs_le.mp (psiMinus1_lipschitz hQ.1 hX)).2
      have hle := psiMinus1_le_on_disk hR hQ
      unfold psiMinus1 at hlip hle
      rw [dExt_symm] at hlip
      dsimp only; linarith
    · intro Q hQ
      exact ⟨psiMinus1_le_on_disk hR hQ, psiMinus1_eq_iff_qStarMinus hR hQ⟩
    · intro Q hQ
      have hQ' : InDiskExt R (-u) (Q.1, -Q.2) := inDiskExt_neg_iff.mp hQ
      have hpsi : psiPlus1 Q = psiMinus1 (Q.1, -Q.2) := by unfold psiPlus1 psiMinus1; ring
      rw [hpsi]
      refine ⟨psiMinus1_le_on_disk hR hQ', ?_⟩
      rw [psiMinus1_eq_iff_qStarMinus hR hQ']
      constructor
      · intro h
        exact Prod.ext (by
          have h1 := congrArg Prod.fst h; dsimp [qStarMinus, qStarPlus] at h1 ⊢; exact h1) (by
          have h2 := congrArg Prod.snd h; dsimp [qStarMinus, qStarPlus] at h2 ⊢; linarith)
      · intro h
        exact Prod.ext (by
          have h1 := congrArg Prod.fst h; dsimp [qStarMinus, qStarPlus] at h1 ⊢; exact h1) (by
          have h2 := congrArg Prod.snd h; dsimp [qStarMinus, qStarPlus] at h2 ⊢; linarith)
  · -- Part (2)
    have hX1 : 1 ≤ X.1 := hX
    intro u _hu hδ0
    set C : ℝ × ℝ := (R1Val R, -u) with hC_def
    have hC : InOtildeOne C := (R1Val_gt_one hR).le
    have hC_in : InDiskExt R (-u) C := center_inDiskExt hR
    have hlow_all : ∀ Q : ℝ × ℝ, InDiskExt R (-u) Q → dExt X C - r1Val R ≤ dExt X Q := by
      intro Q hQ
      have htri := dExt_triangle hX hQ.1 hC
      have hQC : dExt Q C ≤ r1Val R := by
        have hle : |Q.2 - C.2| ≤ gammaRad Q.1 + gammaRad C.1 := by
          rw [hC_def]; simp only; rw [← alphaStar_eq_gammaRad_R1Val hR]
          linarith [hQ.2.1, gammaRad_nonneg Q.1]
        rw [dExt_eq_norm_sub hle]
        simpa [dist_eq_norm, projExt, hC_def] using hQ.2.2
      linarith
    have hne : ((fun Q => dExt X Q) '' {Q : ℝ × ℝ | InDiskExt R (-u) Q}).Nonempty :=
      ⟨dExt X C, C, hC_in, rfl⟩
    have hbdd : BddBelow ((fun Q => dExt X Q) '' {Q : ℝ × ℝ | InDiskExt R (-u) Q}) :=
      ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact dExt_nonneg hX hQ.1⟩
    split_ifs with hwrap
    · apply le_antisymm
      · refine le_trans (csInf_le hbdd ⟨qStarMinus R u, qStarMinus_inDiskExt hR, rfl⟩) ?_
        set Q := qStarMinus R u with hQ_def
        have hQ1 : InOtildeOne Q := (qStarMinus_inDiskExt hR).1
        have ht1 : 0 < t1Star R := t1Star_pos hR
        have hgamQ : gammaRad Q.1 = Real.arctan (t1Star R) := gammaRad_sqrt_one_add_sq ht1.le
        have hFQ : F1 Q.1 = t1Star R - Real.arctan (t1Star R) := F1_sqrt_one_add_sq ht1.le
        have hdphi : X.2 - Q.2 = u + X.2 - alphaStar R 1 + gammaRad Q.1 := by
          rw [hQ_def]; dsimp only [qStarMinus]; rw [gammaRad_sqrt_one_add_sq ht1.le]; ring
        have hge : gammaRad X.1 + gammaRad Q.1 ≤ X.2 - Q.2 := by linarith
        have habs : |X.2 - Q.2| = X.2 - Q.2 := abs_of_nonneg (by linarith [gammaRad_nonneg X.1, gammaRad_nonneg Q.1])
        have hEq : dExt X Q = u + X.2 + F1 X.1 - halfG1 R := by
          rcases eq_or_lt_of_le hge with hseam | hgt
          · have hseam' : |X.2 - Q.2| = gammaRad X.1 + gammaRad Q.1 := by rw [habs]; linarith
            rw [dExt_eq_chord hseam'.le, dExt_seam_eq hX hQ1 hseam', habs, hdphi, hFQ, hgamQ, t1Star_eq_alphaStar_sub_halfG1 hR]; ring
          · rw [dExt_eq_wrap (by rw [habs]; exact hgt), habs, hdphi, hFQ, hgamQ, t1Star_eq_alphaStar_sub_halfG1 hR]; ring
        exact hEq.le
      · refine le_csInf hne ?_
        rintro _ ⟨Q, hQ, rfl⟩
        have hlow := hlow_all Q hQ
        have hXC : dExt X C = u + X.2 + F1 X.1 + F1 (R1Val R) := by
          have habs : |X.2 - C.2| = u + X.2 := by rw [hC_def]; simp only [sub_neg_eq_add]; rw [add_comm, abs_of_nonneg hδ0]
          have hgam : gammaRad X.1 + gammaRad C.1 = alphaStar R 1 + gammaRad X.1 := by
            rw [hC_def]; simp only; rw [← alphaStar_eq_gammaRad_R1Val hR]; ring
          rcases eq_or_lt_of_le hwrap with hseam | hgt
          · have hseam' : |X.2 - C.2| = gammaRad X.1 + gammaRad C.1 := by rw [habs, hgam]; linarith
            rw [dExt_eq_chord hseam'.le, dExt_seam_eq hX hC hseam', habs, hC_def]
          · rw [dExt_eq_wrap (by rw [habs, hgam]; exact hgt), habs, hC_def]
        unfold halfG1; linarith
    · push Not at hwrap
      have hXC : dExt X C = √(X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) := by
        have habs : |X.2 - C.2| = u + X.2 := by rw [hC_def]; simp only [sub_neg_eq_add]; rw [add_comm, abs_of_nonneg hδ0]
        have hle' : |X.2 - C.2| ≤ gammaRad X.1 + gammaRad C.1 := by
          rw [habs, hC_def]; simp only; rw [← alphaStar_eq_gammaRad_R1Val hR]; linarith
        rw [dExt_eq_chord hle', habs, hC_def]
      have hXC_norm : ‖projExt X - projExt C‖ = dExt X C := by
        rw [norm_sub_projExt, hXC]
        have habs : |X.2 - C.2| = u + X.2 := by rw [hC_def]; simp only [sub_neg_eq_add]; rw [add_comm, abs_of_nonneg hδ0]
        rw [habs, hC_def]
      apply le_antisymm
      · rcases le_or_gt (dExt X C) (r1Val R) with hle | hgt
        · have hX_in : InDiskExt R (-u) X := by
            refine ⟨hX, ?_, ?_⟩
            · have hdist : dist (projExt X) (R1Val R • unitPt (-u)) ≤ r1Val R := by
                rw [dist_eq_norm]; exact le_trans hXC_norm.le hle
              have hstrip : |X.2 - -u| ≤ Real.pi / 2 := by
                rw [sub_neg_eq_add, add_comm, abs_of_nonneg hδ0]
                by_contra hgt_pi
                push Not at hgt_pi
                have hlt_pi : u + X.2 < Real.pi := by linarith [alphaStar_lt_half_pi hR, gammaRad_lt_half_pi hX]
                have hcos_neg : Real.cos (u + X.2) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt_pi (by linarith)
                have hsq : r1Val R ^ 2 < X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2) := by
                  have hR1 := R1Val_eq_one_add_r1Val hR
                  have hprod : 0 < X.1 * R1Val R := mul_pos (by linarith) (lt_trans zero_lt_one (R1Val_gt_one hR))
                  nlinarith [r1Val_pos hR]
                have : r1Val R < dExt X C := by rw [hXC, Real.lt_sqrt (r1Val_pos hR).le]; exact hsq
                linarith
              exact (inDiskExt_abs_angle_lt hR hdist hstrip).le
            · rw [dist_eq_norm]; exact le_trans hXC_norm.le hle
          calc distDiskExt R (-u) X
              ≤ dExt X X := csInf_le hbdd ⟨X, hX_in, rfl⟩
            _ = 0 := dExt_self
            _ ≤ max 0 _ := le_max_left _ _
        · obtain ⟨Q, hQ_in, hdXQ⟩ := distDiskExt_nonwrap_witness hR hX hδ0 hwrap hXC hgt
          calc distDiskExt R (-u) X
              ≤ dExt X Q := csInf_le hbdd ⟨Q, hQ_in, rfl⟩
            _ = dExt X C - r1Val R := hdXQ
            _ ≤ max 0 (√(X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) - r1Val R) := by
                rw [hXC]; exact le_max_right _ _
      · refine le_csInf hne ?_
        rintro _ ⟨Q, hQ, rfl⟩
        exact max_le (dExt_nonneg hX hQ.1) (by rw [← hXC]; exact hlow_all Q hQ)
  · -- Part (3)
    intro v _hv
    unfold distHalfPlaneExt distExtSet
    refine le_csInf ⟨dExt X (1, v), (1, v), halfPlane_mem_base v, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hlip := (abs_le.mp (psiPlus1_lipschitz hQ.1 hX)).2
    have hle := psiPlus1_le_on_halfPlane hQ
    unfold psiPlus1 at hlip hle
    rw [dExt_symm] at hlip
    dsimp only; linarith

end MPSHorseshoe.Proofs
end
