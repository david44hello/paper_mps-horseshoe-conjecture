/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Topology.Order.Basic
public import MPSHorseshoe.Proofs.EndDualBase

/-!
# Appendix B Bounds: Theorem B.3, Corollary B.4, and Lemma B.5

Establishes 100% unconditionally:
- **Theorem B.3 (`thm_B_3_outside_B`)**: `u - halfG1 R + LambdaTilde v ≤ Lend u v R` outside `ℬ(R)`;
- **Corollary B.4 (`cor_B_4_halfplane_limit`)**: `Tendsto (Lend u v ·) (nhdsWithin 1 (Ioi 1)) (nhds (Mfunc u v))`
  and `LambdaTilde v ≤ Mfunc u v - u + π/2 - 1` outside `ℬ_0`;
- **Lemma B.5 (`lem_B_5_lambda_dual`)**: Closed-form dual lower bound `min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real Filter

/-! ### 1. Disk/Half-Plane Support Bounds and Universal Cauchy–Schwarz Helper -/

lemma distDiskExt_nonneg {R θ : ℝ} {X : ℝ × ℝ} (hR : 1 < R) (hX : InOtildeOne X) :
    0 ≤ distDiskExt R θ X := by
  unfold distDiskExt distExtSet
  refine le_csInf ⟨dExt X (R1Val R, θ), (R1Val R, θ), center_inDiskExt hR, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact dExt_nonneg hX hQ.1

lemma distDiskExt_le_of_mem {R θ : ℝ} {X Q : ℝ × ℝ} (_hR : 1 < R) (hX : InOtildeOne X)
    (hQ : InDiskExt R θ Q) : distDiskExt R θ X ≤ dExt X Q := by
  unfold distDiskExt distExtSet
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨Q', hQ', rfl⟩
  exact dExt_nonneg hX hQ'.1

lemma distDiskExt_triangle {R θ : ℝ} {X Y : ℝ × ℝ} (hR : 1 < R)
    (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    distDiskExt R θ X ≤ dExt X Y + distDiskExt R θ Y := by
  have hle : distDiskExt R θ X - dExt X Y ≤ distDiskExt R θ Y := by
    unfold distDiskExt distExtSet
    refine le_csInf ⟨dExt Y (R1Val R, θ), (R1Val R, θ), center_inDiskExt hR, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have h1 : distDiskExt R θ X ≤ dExt X Q := distDiskExt_le_of_mem hR hX hQ
    have h2 : dExt X Q ≤ dExt X Y + dExt Y Q := dExt_triangle hX hY hQ.1
    dsimp only; unfold distDiskExt distExtSet at h1; linarith
  linarith

lemma inDiskExt_subset_inHalfPlaneExt {R θ : ℝ} {Q : ℝ × ℝ} (hR : 1 < R)
    (hQ : InDiskExt R θ Q) : InHalfPlaneExt θ Q := by
  refine ⟨hQ.1, lt_of_le_of_lt hQ.2.1 (alphaStar_lt_half_pi hR), ?_⟩
  set dx := (R1Val R • unitPt θ).re - (projExt Q).re with hdx_def
  set dy := (R1Val R • unitPt θ).im - (projExt Q).im with hdy_def
  have hdot : dx * Real.cos θ + dy * Real.sin θ = R1Val R - Q.1 * Real.cos (Q.2 - θ) := by
    rw [hdx_def, hdy_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, add_zero,
        unitPt_re, unitPt_im, projExt_re, projExt_im, Real.cos_sub Q.2 θ]
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    calc (R1Val R * Real.cos θ - Q.1 * Real.cos Q.2) * Real.cos θ +
          (R1Val R * Real.sin θ - Q.1 * Real.sin Q.2) * Real.sin θ
        = R1Val R * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
          Q.1 * (Real.cos Q.2 * Real.cos θ + Real.sin Q.2 * Real.sin θ) := by ring
      _ = R1Val R - Q.1 * (Real.cos Q.2 * Real.cos θ + Real.sin Q.2 * Real.sin θ) := by rw [hpyth, mul_one]
  have hcs : (dx * Real.cos θ + dy * Real.sin θ) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
    have := sq_nonneg (dx * Real.sin θ - dy * Real.cos θ)
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnorm_sq : dist (projExt Q) (R1Val R • unitPt θ) ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        ← hdx_def, ← hdy_def]; ring
  have hle : dx * Real.cos θ + dy * Real.sin θ ≤ r1Val R := by
    have hdist := hQ.2.2
    have hr := r1Val_pos hR
    nlinarith [dist_nonneg (x := projExt Q) (y := R1Val R • unitPt θ)]
  linarith [R1Val_eq_one_add_r1Val hR]

lemma distHalfPlaneExt_le_distDiskExt {R θ : ℝ} {X : ℝ × ℝ} (hR : 1 < R) (hX : InOtildeOne X) :
    distHalfPlaneExt θ X ≤ distDiskExt R θ X := by
  unfold distDiskExt distExtSet
  refine le_csInf ⟨dExt X (R1Val R, θ), (R1Val R, θ), center_inDiskExt hR, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact distHalfPlaneExt_le_of_mem hX (inDiskExt_subset_inHalfPlaneExt hR hQ)

lemma Lend_nonempty (u v R : ℝ) :
    {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
      L = dExt (1, 0) X + distDiskExt R (-u) X + distHalfPlaneExt v X}.Nonempty :=
  ⟨_, (1, 0), le_rfl, rfl⟩

lemma Lend_bddBelow {R : ℝ} (hR : 1 < R) (u v : ℝ) :
    BddBelow {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
      L = dExt (1, 0) X + distDiskExt R (-u) X + distHalfPlaneExt v X} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  linarith [dExt_nonneg (show InOtildeOne (1, 0) from le_rfl) hX,
    distDiskExt_nonneg (θ := -u) hR hX, distHalfPlaneExt_nonneg (θ := v) hX]

lemma Mfunc_le_Lend {R : ℝ} (hR : 1 < R) (u v : ℝ) : Mfunc u v ≤ Lend u v R := by
  unfold Lend
  refine le_csInf (Lend_nonempty u v R) ?_
  rintro _ ⟨X, hX, rfl⟩
  have hM := Mfunc_le_of_witness (u := u) (v := v) hX
  have hd := distHalfPlaneExt_le_distDiskExt (θ := -u) hR hX
  linarith

/-- Supporting half-plane bound at `Q_{-u}^*`: for EVERY `Q ∈ InDiskExt R (-u)` and `X ∈ Ω̃_1`,
    `t1Star R + X.1 * sin (X.2 + u - α*) ≤ dExt X Q`, hence also `≤ distDiskExt R (-u) X`. -/
lemma distDiskExt_ge_support_halfplane_pt {R u : ℝ} {X Q : ℝ × ℝ}
    (hR : 1 < R) (hX : InOtildeOne X) (hQ : InDiskExt R (-u) Q) :
    t1Star R + X.1 * Real.sin (X.2 + u - alphaStar R 1) ≤ dExt X Q := by
  set α := alphaStar R 1 with hα_def
  set θK := -u + α - Real.pi / 2 with hθK_def
  have hcosα : Real.cos α = 1 / R1Val R := cos_alphaStar_eq_inv_R1 hR
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [alphaStar_pos hR, Real.pi_pos], alphaStar_lt_half_pi hR⟩
  have hR1_sin : R1Val R * Real.sin α = Real.tan α := by
    rw [Real.tan_eq_sin_div_cos, hcosα]; field_simp [show R1Val R ≠ 0 by linarith [R1Val_gt_one hR]]
  have hQ_dot : t1Star R ≤ Q.1 * Real.cos (Q.2 - θK) := by
    set dx := (R1Val R • unitPt (-u)).re - (projExt Q).re with hdx_def
    set dy := (R1Val R • unitPt (-u)).im - (projExt Q).im with hdy_def
    have hdot : dx * Real.cos θK + dy * Real.sin θK =
        R1Val R * Real.cos (-u - θK) - Q.1 * Real.cos (Q.2 - θK) := by
      rw [hdx_def, hdy_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, add_zero,
          unitPt_re, unitPt_im, projExt_re, projExt_im, Real.cos_sub (-u) θK, Real.cos_sub Q.2 θK]; ring
    have hcos_c : Real.cos (-u - θK) = Real.sin α := by
      rw [show -u - θK = Real.pi / 2 - α by rw [hθK_def]; ring, Real.cos_pi_div_two_sub]
    have hcs : (dx * Real.cos θK + dy * Real.sin θK) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
      have := sq_nonneg (dx * Real.sin θK - dy * Real.cos θK)
      nlinarith [Real.sin_sq_add_cos_sq θK]
    have hnorm_sq : dist (projExt Q) (R1Val R • unitPt (-u)) ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          ← hdx_def, ← hdy_def]; ring
    have hle : dx * Real.cos θK + dy * Real.sin θK ≤ r1Val R := by
      have hdist := hQ.2.2
      have hr := r1Val_pos hR
      nlinarith [dist_nonneg (x := projExt Q) (y := R1Val R • unitPt (-u))]
    rw [hcos_c, hR1_sin] at hdot
    unfold t1Star; linarith
  have heuc : dist (projExt X) (projExt Q) ≤ dExt X Q := euclid_le_dExt hX hQ.1
  set dx := (projExt Q).re - (projExt X).re with hdx_def
  set dy := (projExt Q).im - (projExt X).im with hdy_def
  have hdot : dx * Real.cos θK + dy * Real.sin θK =
      Q.1 * Real.cos (Q.2 - θK) - X.1 * Real.cos (X.2 - θK) := by
    rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub Q.2 θK, Real.cos_sub X.2 θK]; ring
  have hcs : (dx * Real.cos θK + dy * Real.sin θK) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
    have := sq_nonneg (dx * Real.sin θK - dy * Real.cos θK)
    nlinarith [Real.sin_sq_add_cos_sq θK]
  have hnorm_sq : dist (projExt X) (projExt Q) ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        ← hdx_def, ← hdy_def]; ring
  have hle : dx * Real.cos θK + dy * Real.sin θK ≤ dist (projExt X) (projExt Q) := by
    nlinarith [dist_nonneg (x := projExt X) (y := projExt Q)]
  have hsin_eq : Real.cos (X.2 - θK) = -Real.sin (X.2 + u - α) := by
    rw [show X.2 - θK = (X.2 + u - α) + Real.pi / 2 by rw [hθK_def]; ring, Real.cos_add_pi_div_two]
  rw [hsin_eq] at hdot; linarith

lemma distDiskExt_ge_support_halfplane {R u : ℝ} {X : ℝ × ℝ}
    (hR : 1 < R) (hX : InOtildeOne X) :
    t1Star R + X.1 * Real.sin (X.2 + u - alphaStar R 1) ≤ distDiskExt R (-u) X := by
  unfold distDiskExt distExtSet
  refine le_csInf ⟨dExt X (R1Val R, -u), (R1Val R, -u), center_inDiskExt hR, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact distDiskExt_ge_support_halfplane_pt hR hX hQ

/-- Pure linear Cauchy–Schwarz step used across Part 1 and Part 2 of Theorem B.3. -/
lemma linear_dual_cs_bound {X : ℝ × ℝ} {α β lam mu : ℝ} (hX : InOtildeOne X)
    (hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1) :
    lam * (1 - Real.cos α) + mu * (1 - Real.cos β) ≤
      dExt (1, 0) X + lam * (1 - X.1 * Real.cos (X.2 + α)) + mu * (1 - X.1 * Real.cos (X.2 - β)) := by
  have h1 : dist (projExt (1, 0)) (projExt X) ≤ dExt (1, 0) X := euclid_le_dExt le_rfl hX
  set wx := X.1 * Real.cos X.2 - 1 with hwx_def
  set wy := X.1 * Real.sin X.2 with hwy_def
  set vx := lam * Real.cos α + mu * Real.cos β with hvx_def
  set vy := -lam * Real.sin α + mu * Real.sin β with hvy_def
  have hdot : lam * (1 - X.1 * Real.cos (X.2 + α)) + mu * (1 - X.1 * Real.cos (X.2 - β)) =
      lam * (1 - Real.cos α) + mu * (1 - Real.cos β) - (wx * vx + wy * vy) := by
    rw [Real.cos_add, Real.cos_sub, hwx_def, hwy_def, hvx_def, hvy_def]; ring
  have hvsq : vx ^ 2 + vy ^ 2 = lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) := by
    rw [hvx_def, hvy_def, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
  have hwsq : dist (projExt (1, 0)) (projExt X) ^ 2 = wx ^ 2 + wy ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        ← hwx_def, ← hwy_def]; ring
  have hcs : (wx * vx + wy * vy) ^ 2 ≤ (wx ^ 2 + wy ^ 2) * (vx ^ 2 + vy ^ 2) := by
    have := sq_nonneg (wx * vy - wy * vx); nlinarith
  have hle_w : wx * vx + wy * vy ≤ dist (projExt (1, 0)) (projExt X) := by
    have hnn : 0 ≤ wx ^ 2 + wy ^ 2 := by positivity
    have hv1 : vx ^ 2 + vy ^ 2 ≤ 1 := by linarith only [hvsq, hnorm]
    have hsq : (wx * vx + wy * vy) ^ 2 ≤ dist (projExt (1, 0)) (projExt X) ^ 2 := by
      rw [hwsq]; nlinarith only [hcs, hv1, hnn]
    nlinarith only [hsq, dist_nonneg (x := projExt (1, 0)) (y := projExt X)]
  linarith only [h1, hdot, hle_w]

lemma LambdaTilde_le_distHalfPlaneExt_base {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    LambdaTilde v ≤ distHalfPlaneExt v (1, 0) := by
  unfold LambdaTilde
  split_ifs with h1 h2
  · have hlin := distHalfPlaneExt_ge_linear (θ := v) (X := (1, 0)) le_rfl
    rw [zero_sub, Real.cos_neg, one_mul] at hlin
    have hs : 2 * Real.sin v ≤ 1 := by
      have := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
      rw [Real.sin_pi_div_six] at this; linarith
    have h1c : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    nlinarith
  · have hlin := distHalfPlaneExt_ge_linear (θ := v) (X := (1, 0)) le_rfl
    rw [zero_sub, Real.cos_neg, one_mul] at hlin; exact hlin
  · push Not at h2
    have h := (distHalfPlaneExt_real_axis_ge (s := 1) (η := v - Real.pi / 2) le_rfl
      (by linarith) (by linarith)).1
    rw [show Real.pi / 2 + (v - Real.pi / 2) = v by ring] at h
    linarith

lemma LambdaTilde_le_distHalfPlaneExt_of_lt_neg_gamma {X : ℝ × ℝ} {v : ℝ}
    (hX : InOtildeOne X) (hφ : X.2 < -gammaRad X.1) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    LambdaTilde v ≤ distHalfPlaneExt v X := by
  have hX1 : 1 ≤ X.1 := hX
  rcases le_or_gt v (Real.pi / 2) with hvle | hvgt
  · suffices h1c : 1 - Real.cos v ≤ distHalfPlaneExt v X by
      unfold LambdaTilde
      split_ifs with h1
      · have hs : 2 * Real.sin v ≤ 1 := by
          have := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
          rw [Real.sin_pi_div_six] at this; linarith
        nlinarith [Real.cos_le_one v]
      · exact h1c
    rcases le_or_gt (-(Real.pi / 2)) X.2 with hge | hlt
    · -- `-π/2 ≤ X.2 < -γ(X.1)`: `X.1 cos X.2 < 1` and `X.1 sin X.2 ≤ 0`!
      have hlin := distHalfPlaneExt_ge_linear (θ := v) hX
      have hcos_lt : Real.cos X.2 < 1 / X.1 := by
        rw [← cos_gammaRad hX1, ← Real.cos_neg X.2]
        exact Real.strictAntiOn_cos
          ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
          ⟨by linarith [gammaRad_nonneg X.1], by linarith [Real.pi_pos]⟩ (by linarith)
      have hXcos : X.1 * Real.cos X.2 < 1 := by
        have := mul_lt_mul_of_pos_left hcos_lt (by linarith : 0 < X.1)
        rwa [mul_one_div_cancel (by linarith : X.1 ≠ 0)] at this
      have hXsin : X.1 * Real.sin X.2 ≤ 0 := by
        have hs : Real.sin X.2 ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -X.2)
            (by linarith [gammaRad_nonneg X.1]) (by linarith [Real.pi_pos])
          rw [Real.sin_neg] at this; linarith
        nlinarith
      have hcv : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hvle⟩
      have hsv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith [Real.pi_pos])
      rw [Real.cos_sub] at hlin
      nlinarith
    · -- `X.2 < -π/2`
      unfold distHalfPlaneExt distExtSet
      refine le_csInf ⟨dExt X (1, v), (1, v), halfPlane_mem_base v, rfl⟩ ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hQφ : v - Real.pi / 2 < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
      by_cases hwrap : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1
      · dsimp only
        have hlt_pi : Q.2 - X.2 < Real.pi := by
          have h1 : Q.2 - X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by
            rw [abs_sub_comm, abs_of_pos (by linarith)] at hwrap; exact hwrap
          linarith [gammaRad_lt_half_pi hX1, gammaRad_lt_half_pi hQ.1]
        have hcos_neg : Real.cos (X.2 - v) < 0 := by
          rw [← Real.cos_neg, neg_sub]
          exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        have hcv : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hvle⟩
        have hlin : 1 - X.1 * Real.cos (X.2 - v) ≤ dExt X Q := by
          have heuc := euclid_le_dExt hX hQ.1
          set dx := (projExt Q).re - (projExt X).re with hdx_def
          set dy := (projExt Q).im - (projExt X).im with hdy_def
          have hdot : dx * Real.cos v + dy * Real.sin v =
              Q.1 * Real.cos (Q.2 - v) - X.1 * Real.cos (X.2 - v) := by
            rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub, Real.cos_sub]; ring
          have hcs : (dx * Real.cos v + dy * Real.sin v) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
            have := sq_nonneg (dx * Real.sin v - dy * Real.cos v)
            nlinarith [Real.sin_sq_add_cos_sq v]
          have hnorm_sq : dist (projExt X) (projExt Q) ^ 2 = dx ^ 2 + dy ^ 2 := by
            rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                ← hdx_def, ← hdy_def]; ring
          have hle : dx * Real.cos v + dy * Real.sin v ≤ dist (projExt X) (projExt Q) := by
            nlinarith [dist_nonneg (x := projExt X) (y := projExt Q)]
          linarith [hQ.2.2]
        nlinarith
      · dsimp only
        rw [dExt_eq_wrap (lt_of_not_ge hwrap), abs_sub_comm, abs_of_pos (by linarith)]
        have hpsi := psiPlus1_le_on_halfPlane hQ
        unfold psiPlus1 at hpsi
        have hcv : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hvle⟩
        linarith [F1_nonneg hX1]
  · -- `v > π/2`
    have hLT : LambdaTilde v = 1 + (v - Real.pi / 2) := by
      unfold LambdaTilde; split_ifs <;> linarith [Real.pi_pos]
    rw [hLT]
    have h := distHalfPlaneExt_neg_angle_ge (X := X) (η := v - Real.pi / 2)
      hX (by linarith [gammaRad_nonneg X.1]) (by linarith) (by linarith)
    rwa [show Real.pi / 2 + (v - Real.pi / 2) = v by ring] at h

/-- Bullet 4b universal bound: for `s ≥ 1` and `φ < -γ(s)`, `1 - φ + F1 s ≤ distHalfPlaneExt (π/2) (s, φ)`. -/
lemma distHalfPlaneExt_half_pi_ge_of_lt_neg_gamma {s φ : ℝ} (hs : 1 ≤ s) (hφ : φ < -gammaRad s) :
    1 - φ + F1 s ≤ distHalfPlaneExt (Real.pi / 2) (s, φ) := by
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt (s, φ) (1, Real.pi / 2), (1, Real.pi / 2), halfPlane_mem_base _, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hQφ : 0 < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
  by_cases hwrap : |φ - Q.2| ≤ gammaRad s + gammaRad Q.1
  · dsimp only; rw [dExt_eq_norm_sub (X := (s, φ)) (Y := Q) hwrap]
    have hQφ_sub : Q.2 - φ ≤ gammaRad s + gammaRad Q.1 := by
      rw [abs_sub_comm, abs_of_pos (by linarith [gammaRad_nonneg s])] at hwrap; exact hwrap
    set β := -φ - gammaRad s with hβ_def
    have hβ0 : 0 < β := by linarith
    have hQβ_le : Q.2 + β ≤ gammaRad Q.1 := by linarith
    have hQβ_lt : Q.2 + β < Real.pi / 2 := lt_of_le_of_lt hQβ_le (gammaRad_lt_half_pi hQ.1)
    have hβ_lt : β < Real.pi / 2 := by linarith
    have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩
    have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0.le (by linarith [Real.pi_pos])
    have hdot1 : 1 ≤ Q.1 * Real.cos (Q.2 - Real.pi / 2) := hQ.2.2
    have hdot2 : 1 ≤ Q.1 * Real.cos (Q.2 + β) := by
      have hcos := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨gammaRad_nonneg Q.1, by linarith [gammaRad_lt_half_pi hQ.1, Real.pi_pos]⟩ hQβ_le
      have h1 : Q.1 * Real.cos (gammaRad Q.1) = 1 := by
        rw [cos_gammaRad hQ.1]; field_simp [show Q.1 ≠ 0 by linarith [hQ.1]]
      nlinarith only [hcos, h1, hQ.1]
    set θu := Real.pi / 2 - β with hθu_def
    have hvec : Real.cos β * (Q.1 * Real.cos (Q.2 - θu)) =
        Q.1 * Real.cos (Q.2 - Real.pi / 2) + Real.sin β * (Q.1 * Real.cos (Q.2 + β)) := by
      set φ0 := Q.2 - θu
      have h1 : Q.2 - Real.pi / 2 = φ0 - β := by dsimp [φ0]; rw [hθu_def]; ring
      have h2 : Q.2 + β = φ0 + Real.pi / 2 := by dsimp [φ0]; rw [hθu_def]; ring
      rw [h1, Real.cos_sub φ0 β, h2, Real.cos_add_pi_div_two]; ring
    have hQ_proj : (1 + Real.sin β) / Real.cos β ≤ Q.1 * Real.cos (Q.2 - θu) := by
      rw [div_le_iff₀ hcβ]; nlinarith
    have hX_proj : s * Real.cos (φ - θu) = -√(s ^ 2 - 1) := by
      rw [show φ - θu = -(gammaRad s + Real.pi / 2) by rw [hθu_def, hβ_def]; ring,
          Real.cos_neg, Real.cos_add_pi_div_two, sin_gammaRad hs]
      field_simp [show s ≠ 0 by linarith]
    set dx := (projExt Q).re - (projExt (s, φ)).re with hdx_def
    set dy := (projExt Q).im - (projExt (s, φ)).im with hdy_def
    have hdot_u : dx * Real.cos θu + dy * Real.sin θu =
        Q.1 * Real.cos (Q.2 - θu) - s * Real.cos (φ - θu) := by
      rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub Q.2 θu, Real.cos_sub φ θu]; ring
    have hnorm_sq : ‖projExt (s, φ) - projExt Q‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          ← hdx_def, ← hdy_def]; ring
    have hcs : (dx * Real.cos θu + dy * Real.sin θu) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
      have := sq_nonneg (dx * Real.sin θu - dy * Real.cos θu)
      nlinarith [Real.sin_sq_add_cos_sq θu]
    have hle_norm : Q.1 * Real.cos (Q.2 - θu) - s * Real.cos (φ - θu) ≤ ‖projExt (s, φ) - projExt Q‖ := by
      rw [← hdot_u]; nlinarith [norm_nonneg (projExt (s, φ) - projExt Q)]
    have htrig := one_add_le_one_add_sin_div_cos hβ0.le hβ_lt
    have hF1 : F1 s = √(s ^ 2 - 1) - gammaRad s := rfl
    linarith
  · dsimp only
    rw [dExt_eq_wrap (lt_of_not_ge hwrap), abs_sub_comm, abs_of_pos (by linarith [gammaRad_nonneg s])]
    have hpsi := psiPlus1_le_on_halfPlane hQ
    unfold psiPlus1 at hpsi; linarith

/-- Explicit upper bound `distHalfPlaneExt (-π/2) X ≤ g_0(X) + 1` for `X.2 ≥ 0`. -/
lemma distHalfPlaneExt_neg_half_pi_le_of_nonneg {X : ℝ × ℝ} (hX : InOtildeOne X) (hφ : 0 ≤ X.2) :
    distHalfPlaneExt (-(Real.pi / 2)) X ≤
      (if gammaRad X.1 ≤ X.2 then X.2 + F1 X.1 else X.1 * Real.sin X.2) + 1 := by
  have hX1 : 1 ≤ X.1 := hX
  split_ifs with hge
  · set Q : ℝ × ℝ := (√2, -(Real.pi / 4))
    have hQ : InHalfPlaneExt (-(Real.pi / 2)) Q := by
      refine ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num, ?_, ?_⟩
      · dsimp [Q]; rw [show -(Real.pi / 4) - -(Real.pi / 2) = Real.pi / 4 by ring, abs_of_pos (by positivity)]
        linarith [Real.pi_pos]
      · dsimp [Q]; rw [show -(Real.pi / 4) - -(Real.pi / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
    have hgamQ : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
    have hFQ : F1 (√2) = 1 - Real.pi / 4 := by rw [h2', F1_sqrt_one_add_sq zero_le_one, Real.arctan_one]
    have habs : |X.2 - -(Real.pi / 4)| = X.2 + Real.pi / 4 := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]
    have hd : dExt X Q = X.2 + F1 X.1 + 1 := by
      rcases eq_or_lt_of_le hge with hseam | hgt
      · have hseam' : |X.2 - Q.2| = gammaRad X.1 + gammaRad Q.1 := by
          dsimp [Q]; rw [habs, hgamQ, hseam]
        rw [dExt_eq_chord hseam'.le, dExt_seam_eq hX hQ.1 hseam']
        dsimp [Q]; rw [habs, hFQ]; ring
      · have hgt' : gammaRad X.1 + gammaRad Q.1 < |X.2 - Q.2| := by
          dsimp [Q]; rw [habs, hgamQ]; linarith
        rw [dExt_eq_wrap hgt']; dsimp [Q]; rw [habs, hFQ]; ring
    linarith [distHalfPlaneExt_le_of_mem hX hQ]
  · push Not at hge
    set xx := X.1 * Real.cos X.2 with hxx_def
    set xy := X.1 * Real.sin X.2 with hxy_def
    have hxx_gt1 : 1 < xx := by
      have hcos := Real.strictAntiOn_cos ⟨hφ, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
        ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩ hge
      rw [cos_gammaRad hX1] at hcos
      have : 1 = X.1 * (1 / X.1) := by field_simp [show X.1 ≠ 0 by linarith]
      rw [hxx_def]; nlinarith
    have hxy0 : 0 ≤ xy :=
      mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]))
    set qs := √(xx ^ 2 + 1) with hqs_def
    have hqs_gt1 : 1 < qs := by rw [hqs_def, Real.lt_sqrt zero_le_one]; nlinarith
    set qφ := Real.arctan (-1 / xx) with hqφ_def
    set Q : ℝ × ℝ := (qs, qφ) with hQ_def
    have hqφ_neg : qφ < 0 := by rw [hqφ_def, Real.arctan_lt_zero]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    have hQ_proj : projExt Q = ⟨xx, -1⟩ := by
      have hcos_at : Real.cos qφ = 1 / √(1 + (-1 / xx) ^ 2) := Real.cos_arctan _
      have hsin_at : Real.sin qφ = (-1 / xx) / √(1 + (-1 / xx) ^ 2) := Real.sin_arctan _
      have hrad : √(1 + (-1 / xx) ^ 2) = qs / xx := by
        have h1' : 1 + (-1 / xx) ^ 2 = (xx ^ 2 + 1) / xx ^ 2 := by field_simp [show xx ≠ 0 by linarith]
        rw [h1', Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith), hqs_def]
      apply Complex.ext
      · rw [projExt_re]; dsimp [Q]; rw [hcos_at, hrad]; field_simp [show xx ≠ 0 by linarith, show qs ≠ 0 by linarith]
      · rw [projExt_im]; dsimp [Q]; rw [hsin_at, hrad]; field_simp [show xx ≠ 0 by linarith, show qs ≠ 0 by linarith]
    have hQ_re : qs * Real.cos qφ = xx := by have := congrArg Complex.re hQ_proj; rwa [projExt_re] at this
    have hQ_im : qs * Real.sin qφ = -1 := by have := congrArg Complex.im hQ_proj; rwa [projExt_im] at this
    have hQ_in : InHalfPlaneExt (-(Real.pi / 2)) Q := by
      refine ⟨hqs_gt1.le, ?_, ?_⟩
      · dsimp [Q]; rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.neg_pi_div_two_lt_arctan (-1 / xx)])]; linarith
      · dsimp [Q]; rw [sub_neg_eq_add, Real.cos_add_pi_div_two]; linarith
    have hXQ_gam : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1 := by
      dsimp [Q]; rw [abs_of_pos (by linarith)]
      have h1' : -qφ < gammaRad qs := by
        have hcos_gt : Real.cos (gammaRad qs) < Real.cos (-qφ) := by
          rw [cos_gammaRad hqs_gt1.le, Real.cos_neg, div_lt_iff₀ (by linarith : 0 < qs)]; linarith
        by_contra hgt; push Not at hgt
        have := Real.strictAntiOn_cos.antitoneOn
          ⟨gammaRad_nonneg qs, by linarith [gammaRad_lt_half_pi hqs_gt1.le, Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.neg_pi_div_two_lt_arctan (-1 / xx), hqφ_def, Real.pi_pos]⟩ hgt
        linarith
      linarith
    have hX_proj : projExt X = ⟨xx, xy⟩ := by apply Complex.ext <;> simp [projExt_re, projExt_im, hxx_def, hxy_def]
    have hd : dExt X Q = xy + 1 := by
      rw [dExt_eq_norm_sub hXQ_gam, hX_proj, hQ_proj, Complex.norm_def, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, sub_self, zero_mul, zero_add]
      rw [show (xy - -1) * (xy - -1) = (xy + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith [distHalfPlaneExt_le_of_mem hX hQ_in]

/-- Monotonicity of `t ↦ s * sin (φ + t) - t` on `[0, t₁]` whenever `-γ(s) ≤ φ` and `φ + t₁ ≤ γ(s)`. -/
lemma sin_shift_sub_mono {s φ t₁ : ℝ} (hs : 1 ≤ s) (hφ : -gammaRad s ≤ φ)
    (ht0 : 0 ≤ t₁) (ht1 : φ + t₁ ≤ gammaRad s) :
    s * Real.sin φ ≤ s * Real.sin (φ + t₁) - t₁ := by
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · simp
  · let f : ℝ → ℝ := fun t => s * Real.sin (φ + t) - t
    have hcont : ContinuousOn f (Set.Icc 0 t₁) := by fun_prop
    have hdiff : ∀ t ∈ Set.Ioo 0 t₁, HasDerivAt f (s * Real.cos (φ + t) - 1) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => φ + x) 1 t := (hasDerivAt_id' t).const_add φ
      have h2 : HasDerivAt (fun x : ℝ => s * Real.sin (φ + x)) (s * Real.cos (φ + t)) t := by
        simpa using ((Real.hasDerivAt_sin (φ + t)).comp t h1).const_mul s
      exact h2.sub (hasDerivAt_id' t)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
    have hcos_ge : 1 / s ≤ Real.cos (φ + c) := by
      have habs : |φ + c| ≤ gammaRad s := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [← cos_gammaRad hs, ← Real.cos_abs (φ + c)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [habs, gammaRad_lt_half_pi hs, Real.pi_pos]⟩
        ⟨gammaRad_nonneg s, by linarith [gammaRad_lt_half_pi hs, Real.pi_pos]⟩ habs
    have hder : 0 ≤ s * Real.cos (φ + c) - 1 := by
      have := mul_le_mul_of_nonneg_left hcos_ge (by linarith : 0 ≤ s)
      rw [mul_one_div_cancel (by linarith : s ≠ 0)] at this; linarith
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    dsimp [f] at hslope; rw [add_zero, sub_zero, sub_zero] at hslope; nlinarith

/-! ### 2. Proof of Theorem B.3 (`thm_B_3_outside_B`) -/

private lemma thm_B_3_part1 {R u v : ℝ} (hR : 1 < R) (hu : alphaStar R 1 ≤ u)
    (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    u - halfG1 R + LambdaTilde v ≤ Lend u v R := by
  set α := alphaStar R 1 with hα_def
  set τ0 := u - α with hτ0_def
  have hτ0 : 0 ≤ τ0 := by linarith
  unfold Lend
  refine le_csInf (Lend_nonempty u v R) ?_
  rintro _ ⟨X, hX, rfl⟩
  have hX1 : 1 ≤ X.1 := hX
  rcases lt_or_ge X.2 (-gammaRad X.1) with hlt | hge
  · -- `φ < -γ(s)`
    have hd0 : -X.2 + F1 X.1 = dExt (1, 0) X := by
      have hgt : gammaRad 1 + gammaRad X.1 < |0 - X.2| := by
        rw [gammaRad_one, zero_add, zero_sub, abs_neg, abs_of_neg (by linarith [gammaRad_nonneg X.1])]; linarith
      rw [dExt_eq_wrap (X := (1, 0)) (Y := X) hgt, zero_sub, abs_neg, abs_of_neg (by linarith [gammaRad_nonneg X.1]), F1_one, add_zero]
    have hcal := ((lem_2_2_calibrations R hR X hX).1 u (by linarith [alphaStar_pos hR])).1
    have hHv := LambdaTilde_le_distHalfPlaneExt_of_lt_neg_gamma hX hlt hv0 hvpi
    linarith
  · -- `φ ≥ -γ(s)`: compare `distDiskExt R (-u) X` against `(u - halfG1 R) + g_0(X)`!
    set g0 := if gammaRad X.1 ≤ X.2 then X.2 + F1 X.1 else X.1 * Real.sin X.2 with hg0_def
    have hg0_le : u - halfG1 R + g0 ≤ distDiskExt R (-u) X := by
      have hsup := distDiskExt_ge_support_halfplane (R := R) (u := u) hR hX
      rw [t1Star_eq_alphaStar_sub_halfG1 hR, ← hα_def, show X.2 + u - α = X.2 + τ0 by rw [hτ0_def]; ring] at hsup
      by_cases hwrap : gammaRad X.1 ≤ X.2 + τ0
      · have hδ0 : 0 ≤ u + X.2 := by linarith [alphaStar_pos hR, gammaRad_nonneg X.1]
        have hex := (lem_2_2_calibrations R hR X hX).2.1 u (by linarith [alphaStar_pos hR]) hδ0
        have hcond : alphaStar R 1 + gammaRad X.1 ≤ u + X.2 := by linarith
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hex
        have hg0_le_wrap : g0 ≤ X.2 + F1 X.1 := by
          rw [hg0_def]; split_ifs with h1
          · exact le_rfl
          · push Not at h1
            have hm := sin_shift_sub_mono hX1 hge (t₁ := gammaRad X.1 - X.2) (by linarith) (by linarith)
            rw [show X.2 + (gammaRad X.1 - X.2) = gammaRad X.1 by ring, sin_gammaRad hX1] at hm
            have h1' : X.1 * (√(X.1 ^ 2 - 1) / X.1) = √(X.1 ^ 2 - 1) := by field_simp [show X.1 ≠ 0 by linarith]
            rw [h1'] at hm; unfold F1 gammaRad at *; linarith
        linarith
      · push Not at hwrap
        have hnotge : ¬(gammaRad X.1 ≤ X.2) := by linarith
        rw [hg0_def, ite_eq_right_iff.mpr (fun h => absurd h hnotge)]
        have hm := sin_shift_sub_mono hX1 hge hτ0 hwrap.le
        linarith
    -- Now prove `LambdaTilde v ≤ dExt (1, 0) X + g0 + distHalfPlaneExt v X`!
    suffices hcore : LambdaTilde v ≤ dExt (1, 0) X + g0 + distHalfPlaneExt v X by linarith
    rcases le_or_gt 0 X.2 with hφ0 | hφneg
    · have hM := Mfunc_le_of_witness (u := Real.pi / 2) (v := v) hX
      rw [lem_B_2_M_half_pi v hv0 hvpi] at hM
      have hle := distHalfPlaneExt_neg_half_pi_le_of_nonneg hX hφ0
      rw [← hg0_def] at hle
      linarith
    · have hnotge : ¬(gammaRad X.1 ≤ X.2) := by linarith [gammaRad_nonneg X.1]
      rw [hg0_def, ite_eq_right_iff.mpr (fun h => absurd h hnotge)]
      rcases le_or_gt v (Real.pi / 2) with hvle | hvgt
      · set mu := min 1 (2 * Real.sin v) with hmu_def
        have hsinv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi
        have hmu0 : 0 ≤ mu := le_min zero_le_one (by linarith)
        have hmu1 : mu ≤ 1 := min_le_left _ _
        have hnorm : 1 ^ 2 + mu ^ 2 + 2 * 1 * mu * Real.cos (Real.pi / 2 + v) ≤ 1 := by
          rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
          nlinarith only [hmu0, min_le_right (1 : ℝ) (2 * Real.sin v)]
        have hcs := linear_dual_cs_bound (α := Real.pi / 2) (β := v) hX hnorm
        rw [Real.cos_pi_div_two, sub_zero, one_mul, one_mul, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at hcs
        have hHv_lin := distHalfPlaneExt_ge_linear (θ := v) hX
        have hHv_nn := distHalfPlaneExt_nonneg (θ := v) hX
        have hmul : mu * (1 - X.1 * Real.cos (X.2 - v)) ≤ distHalfPlaneExt v X := by
          nlinarith only [hmu0, hmu1, hHv_lin, hHv_nn]
        have hEq : mu * (1 - Real.cos v) = LambdaTilde v := by
          unfold LambdaTilde; split_ifs with h1
          · have hs : 2 * Real.sin v ≤ 1 := by
              have := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
              rw [Real.sin_pi_div_six] at this; linarith
            rw [hmu_def, min_eq_right hs]
          · push Not at h1
            have hs : 1 ≤ 2 * Real.sin v := by
              have := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1.le
              rw [Real.sin_pi_div_six] at this; linarith
            rw [hmu_def, min_eq_left hs, one_mul]
        linarith
      · -- `v > π/2` and `-γ ≤ φ < 0`
        have hLT : LambdaTilde v = 1 + (v - Real.pi / 2) := by
          unfold LambdaTilde; split_ifs <;> linarith [Real.pi_pos]
        have hHv := distHalfPlaneExt_neg_angle_ge (X := X) (η := v - Real.pi / 2)
          hX hφneg.le (by linarith) (by linarith)
        rw [show Real.pi / 2 + (v - Real.pi / 2) = v by ring] at hHv
        have h0X : -(X.1 * Real.sin X.2) ≤ dExt (1, 0) X := by
          have heuc := euclid_le_dExt (X := (1, 0)) (Y := X) le_rfl hX
          rw [dist_eq_norm] at heuc
          have him : |(projExt (1, 0) - projExt X).im| ≤ ‖projExt (1, 0) - projExt X‖ := Complex.abs_im_le_norm _
          have h1 : (projExt (1, 0) - projExt X).im = -(X.1 * Real.sin X.2) := by
            rw [Complex.sub_im, projExt_im, projExt_im, Real.sin_zero, mul_zero, zero_sub]
          rw [h1] at him; linarith [le_abs_self (-(X.1 * Real.sin X.2))]
        linarith

lemma halfG1_gt_alphaStar_sub_one {R : ℝ} (hR : 1 < R) :
    alphaStar R 1 - 1 < halfG1 R := by
  set α := alphaStar R 1 with hα_def
  have hα0 : 0 < α := alphaStar_pos hR
  have hαpi : α < Real.pi / 2 := alphaStar_lt_half_pi hR
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hsα : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith, hαpi.le⟩ ⟨by linarith, le_rfl⟩ hαpi
  have hR1 : R1Val R = 1 / Real.cos α := by rw [cos_alphaStar_eq_inv_R1 hR, one_div_one_div]
  have hrw : halfG1 R = α - 1 + (1 - Real.sin α) / Real.cos α := by
    rw [halfG1_eq_alpha_form hR, ← hα_def]
    have h1 := R1Val_eq_one_add_r1Val hR
    rw [hR1] at h1
    rw [Real.tan_eq_sin_div_cos, show r1Val R = 1 / Real.cos α - 1 by linarith]
    field_simp [ne_of_gt hcα]; ring
  rw [hrw]; linarith [div_pos (by linarith : 0 < 1 - Real.sin α) hcα]

/-- **Theorem B.3 (`thm_B_3_outside_B`):** 100% unconditional. -/
theorem thm_B_3_outside_B
    (R u v : ℝ) (hR : 1 < R) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    (hOut : ¬TrapezoidB R u v) :
    u - halfG1 R + LambdaTilde v ≤ Lend u v R := by
  rcases le_or_gt (alphaStar R 1) u with hu_ge | hu_lt
  · exact thm_B_3_part1 hR hu_ge hv0 hvpi
  · -- Part 2: `0 ≤ u < α*`, `¬TrapezoidB R u v`
    rcases le_or_gt u (halfG1 R) with hu_le | hu_gt
    · -- Subcase 1: `u ≤ halfG1 R`
      unfold Lend
      refine le_csInf (Lend_nonempty u v R) ?_
      rintro _ ⟨X, hX, rfl⟩
      have h1 := LambdaTilde_le_distHalfPlaneExt_base hv0 hvpi
      have htri := distHalfPlaneExt_triangle (θ := v) (X := (1, 0)) (Y := X) le_rfl hX
      linarith [distDiskExt_nonneg (θ := -u) hR hX]
    · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
      · -- Subcase 2: `v = 0`
        have hLT0 : LambdaTilde 0 = 0 := by
          unfold LambdaTilde; rw [ite_eq_left_iff.mpr (fun h => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h)]; simp
        rw [hLT0, add_zero]
        unfold Lend
        refine le_csInf (Lend_nonempty u 0 R) ?_
        rintro _ ⟨X, hX, rfl⟩
        have htri := distDiskExt_triangle (R := R) (θ := -u) (X := (1, 0)) (Y := X) hR le_rfl hX
        have hcal := ((lem_2_2_calibrations R hR (1, 0) le_rfl).1 u hu).1
        rw [F1_one] at hcal
        linarith [distHalfPlaneExt_nonneg (θ := 0) hX]
      · -- Now `halfG1 R < u < α*` and `0 < v`, so `α* + π/6 - u ≤ v`!
        have hsum : alphaStar R 1 + Real.pi / 6 ≤ u + v := by
          by_contra hlt; push Not at hlt
          exact hOut ⟨hu_gt, hu_lt, hv_pos, by linarith⟩
        set α := alphaStar R 1 with hα_def
        set η := α - u with hη_def
        have hη_pos : 0 < η := by linarith
        have hη_lt1 : η < 1 := by linarith [halfG1_gt_alphaStar_sub_one hR]
        have hη_lt_pi3 : η < Real.pi / 3 := by linarith [Real.pi_gt_three]
        rcases le_or_gt v (Real.pi / 2) with hvle | hvgt
        · -- Subcase 3: `v ∈ (0, π/2]` and `u + v ≥ α* + π/6`
          have hv_gt_pi6 : Real.pi / 6 < v := by linarith
          have hLT : LambdaTilde v = 1 - Real.cos v := by
            unfold LambdaTilde; split_ifs with h1 <;> linarith
          rw [hLT]
          unfold Lend
          refine le_csInf (Lend_nonempty u v R) ?_
          rintro _ ⟨X, hX, rfl⟩
          have hcos_le : Real.cos (Real.pi / 2 - η + v) ≤ -(1 / 2 : ℝ) := by
            rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
              rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
          have hcs := linear_dual_cs_bound (α := Real.pi / 2 - η) (β := v) (lam := 1) (mu := 1) hX (by linarith)
          rw [Real.cos_pi_div_two_sub, one_mul, one_mul, one_mul, one_mul] at hcs
          have hcos_eq : Real.cos (X.2 + (Real.pi / 2 - η)) = -Real.sin (X.2 - η) := by
            rw [show X.2 + (Real.pi / 2 - η) = (X.2 - η) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          rw [hcos_eq, mul_neg, sub_neg_eq_add] at hcs
          have hsup := distDiskExt_ge_support_halfplane (R := R) (u := u) hR hX
          rw [t1Star_eq_alphaStar_sub_halfG1 hR, ← hα_def, show X.2 + u - α = X.2 - η by rw [hη_def]; ring] at hsup
          have hHv := distHalfPlaneExt_ge_linear (θ := v) hX
          have hsin_le := sin_le_self_nonneg hη_pos.le
          linarith
        · -- Subcase 4: `v = π/2 + τ_1 ∈ (π/2, π]` and `halfG1 R < u < α*`
          set τ1 := v - Real.pi / 2 with hτ1_def
          have hτ1_pos : 0 < τ1 := by linarith
          have hτ1_le : τ1 ≤ Real.pi / 2 := by linarith
          have hLT : LambdaTilde v = 1 + τ1 := by
            unfold LambdaTilde; split_ifs <;> linarith [Real.pi_pos]
          rw [hLT]
          unfold Lend
          refine le_csInf (Lend_nonempty u v R) ?_
          rintro _ ⟨X, hX, rfl⟩
          have hX1 : 1 ≤ X.1 := hX
          rcases lt_or_ge (gammaRad X.1) X.2 with hgt_gam | hle_gam
          · -- Bullet 4a: `φ > γ(s)`
            have hd0 : X.2 + F1 X.1 = dExt (1, 0) X := by
              have hgt : gammaRad 1 + gammaRad X.1 < |0 - X.2| := by
                rw [gammaRad_one, zero_add, zero_sub, abs_neg, abs_of_pos (by linarith [gammaRad_nonneg X.1])]; linarith
              rw [dExt_eq_wrap (X := (1, 0)) (Y := X) hgt, zero_sub, abs_neg, abs_of_pos (by linarith [gammaRad_nonneg X.1]), F1_one, add_zero]
            have hcal := (lem_2_2_calibrations R hR X hX).2.2 v hv0
            have hdisk : u - halfG1 R ≤ distDiskExt R (-u) X := by
              rcases le_or_gt X.2 (Real.pi / 2) with hφle | hφgt
              · have hsup := distDiskExt_ge_support_halfplane (R := R) (u := u) hR hX
                rw [t1Star_eq_alphaStar_sub_halfG1 hR, ← hα_def, show X.2 + u - α = X.2 - η by rw [hη_def]; ring,
                    Real.sin_sub] at hsup
                have hcos_lt : Real.cos X.2 < 1 / X.1 := by
                  rw [← cos_gammaRad hX1]
                  exact Real.strictAntiOn_cos
                    ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
                    ⟨by linarith [gammaRad_nonneg X.1], by linarith [Real.pi_pos]⟩ hgt_gam
                have hXcos : X.1 * Real.cos X.2 < 1 := by
                  have := mul_lt_mul_of_pos_left hcos_lt (by linarith : 0 < X.1)
                  rwa [mul_one_div_cancel (by linarith : X.1 ≠ 0)] at this
                have hXsin : 0 ≤ X.1 * Real.sin X.2 :=
                  mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [gammaRad_nonneg X.1]) (by linarith [Real.pi_pos]))
                have hcη : 0 ≤ Real.cos η := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
                have hsη : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi hη_pos.le (by linarith [Real.pi_pos])
                have hsin_le := sin_le_self_nonneg hη_pos.le
                have hterm : X.1 * (Real.sin X.2 * Real.cos η - Real.cos X.2 * Real.sin η) =
                    (X.1 * Real.sin X.2) * Real.cos η - (X.1 * Real.cos X.2) * Real.sin η := by ring
                rw [hterm] at hsup
                nlinarith only [hsup, hXcos, hXsin, hcη, hsη, hsin_le, hη_def]
              · unfold distDiskExt distExtSet
                refine le_csInf ⟨dExt X (R1Val R, -u), (R1Val R, -u), center_inDiskExt hR, rfl⟩ ?_
                rintro _ ⟨Q, hQ, rfl⟩
                have hQφ : Q.2 ≤ η := by linarith [(abs_le.mp hQ.2.1).2]
                by_cases hwrap : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1
                · dsimp only
                  have hlt_pi : X.2 - Q.2 < Real.pi := by
                    have h1 : X.2 - Q.2 ≤ gammaRad X.1 + gammaRad Q.1 := by
                      rw [abs_of_pos (by linarith)] at hwrap; exact hwrap
                    linarith [gammaRad_lt_half_pi hX1, gammaRad_lt_half_pi hQ.1]
                  have hsin_pos : 0 < Real.sin (X.2 - η) :=
                    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
                  have hsup := distDiskExt_ge_support_halfplane_pt hR hX hQ
                  rw [t1Star_eq_alphaStar_sub_halfG1 hR, ← hα_def, show X.2 + u - α = X.2 - η by rw [hη_def]; ring] at hsup
                  nlinarith only [hsup, hX1, hsin_pos, hη_pos, hη_def]
                · dsimp only
                  rw [dExt_eq_wrap (lt_of_not_ge hwrap), abs_of_pos (by linarith)]
                  have hpsi := ((lem_2_2_calibrations R hR X hX).1 u hu).2.1 Q hQ
                  unfold psiMinus1 at hpsi
                  linarith [F1_nonneg hX1, Real.pi_pos]
            linarith
          · rcases lt_or_ge X.2 (-gammaRad X.1) with hlt_neg | hge_neg
            · -- Bullet 4b: `φ < -γ(s)`
              have hshift : distHalfPlaneExt v X = distHalfPlaneExt (Real.pi / 2) (X.1, X.2 - τ1) := by
                have := distHalfPlaneExt_shift (Real.pi / 2) τ1 (X.1, X.2 - τ1)
                simpa [show Real.pi / 2 + τ1 = v by linarith, sub_add_cancel] using this
              have hHv : 1 + τ1 - X.2 + F1 X.1 ≤ distHalfPlaneExt v X := by
                rw [hshift]
                have := distHalfPlaneExt_half_pi_ge_of_lt_neg_gamma hX1 (by linarith : X.2 - τ1 < -gammaRad X.1)
                linarith
              have hcal := ((lem_2_2_calibrations R hR X hX).1 u hu).1
              linarith [dExt_nonneg (show InOtildeOne (1, 0) from le_rfl) hX]
            · -- Bullet 4c: `|φ| ≤ γ(s)`
              have hHv : τ1 + (1 - X.1 * Real.sin X.2) ≤ distHalfPlaneExt v X := by
                have hgt_bound : τ1 + (if X.2 - τ1 ≤ -gammaRad X.1 then -X.2 + F1 X.1 + 1 else 1 - X.1 * Real.sin (X.2 - τ1) - τ1) ≤
                    distHalfPlaneExt v X := by
                  split_ifs with hle
                  · rcases eq_or_lt_of_le hle with heq | hlt
                    · have hlin := distHalfPlaneExt_ge_linear (θ := v) hX
                      rw [show X.2 - v = (X.2 - τ1) - Real.pi / 2 by linarith, Real.cos_sub_pi_div_two,
                          heq, Real.sin_neg, sin_gammaRad hX1] at hlin
                      have h1' : X.1 * (√(X.1 ^ 2 - 1) / X.1) = √(X.1 ^ 2 - 1) := by field_simp [show X.1 ≠ 0 by linarith]
                      rw [mul_neg, h1'] at hlin
                      unfold F1 gammaRad at *; linarith
                    · have hshift : distHalfPlaneExt v X = distHalfPlaneExt (Real.pi / 2) (X.1, X.2 - τ1) := by
                        have := distHalfPlaneExt_shift (Real.pi / 2) τ1 (X.1, X.2 - τ1)
                        simpa [show Real.pi / 2 + τ1 = v by linarith, sub_add_cancel] using this
                      rw [hshift]
                      have := distHalfPlaneExt_half_pi_ge_of_lt_neg_gamma hX1 hlt
                      linarith
                  · have hlin := distHalfPlaneExt_ge_linear (θ := v) hX
                    rw [show X.2 - v = (X.2 - τ1) - Real.pi / 2 by linarith, Real.cos_sub_pi_div_two] at hlin
                    linarith
                have hmono : 1 - X.1 * Real.sin X.2 ≤
                    (if X.2 - τ1 ≤ -gammaRad X.1 then -X.2 + F1 X.1 + 1 else 1 - X.1 * Real.sin (X.2 - τ1) - τ1) := by
                  split_ifs with hle
                  · have hm := sin_shift_sub_mono hX1 (φ := -X.2) (by linarith) (t₁ := gammaRad X.1 + X.2) (by linarith) (by linarith)
                    rw [Real.sin_neg, show -X.2 + (gammaRad X.1 + X.2) = gammaRad X.1 by ring, sin_gammaRad hX1] at hm
                    have h1' : X.1 * (√(X.1 ^ 2 - 1) / X.1) = √(X.1 ^ 2 - 1) := by field_simp [show X.1 ≠ 0 by linarith]
                    rw [h1'] at hm; unfold F1 gammaRad at *; linarith
                  · push Not at hle
                    have hm := sin_shift_sub_mono hX1 (φ := -X.2) (by linarith) (t₁ := τ1) hτ1_pos.le (by linarith)
                    rw [Real.sin_neg, show -X.2 + τ1 = -(X.2 - τ1) by ring, Real.sin_neg] at hm
                    linarith
                linarith
              have hcos_le : Real.cos (Real.pi / 2 - η + Real.pi / 2) ≤ -(1 / 2 : ℝ) := by
                rw [show Real.pi / 2 - η + Real.pi / 2 = Real.pi - η by ring, Real.cos_pi_sub,
                    show -(1 / 2 : ℝ) = -Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]]
                have := Real.strictAntiOn_cos.antitoneOn
                  ⟨hη_pos.le, by linarith [Real.pi_pos]⟩
                  ⟨by positivity, by linarith [Real.pi_pos]⟩ hη_lt_pi3.le
                linarith
              have hcs := linear_dual_cs_bound (α := Real.pi / 2 - η) (β := Real.pi / 2) (lam := 1) (mu := 1) hX (by linarith)
              rw [Real.cos_pi_div_two_sub, Real.cos_pi_div_two, sub_zero, one_mul, one_mul, one_mul, one_mul,
                  Real.cos_sub_pi_div_two] at hcs
              have hcos_eq : Real.cos (X.2 + (Real.pi / 2 - η)) = -Real.sin (X.2 - η) := by
                rw [show X.2 + (Real.pi / 2 - η) = (X.2 - η) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
              rw [hcos_eq, mul_neg, sub_neg_eq_add] at hcs
              have hsup := distDiskExt_ge_support_halfplane (R := R) (u := u) hR hX
              rw [t1Star_eq_alphaStar_sub_halfG1 hR, ← hα_def, show X.2 + u - α = X.2 - η by rw [hη_def]; ring] at hsup
              have hsin_le := sin_le_self_nonneg hη_pos.le
              linarith

/-! ### 3. Proof of Corollary B.4 (`cor_B_4_halfplane_limit`) -/

lemma tendsto_alphaStar_nhdsWithin_one :
    Tendsto (fun R : ℝ => alphaStar R 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.pi / 2)) := by
  have hdiv : Tendsto (fun R : ℝ => (R - 1) / R) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h1 : Tendsto (fun R : ℝ => (R - 1) / R) (nhds 1) (nhds ((1 - 1) / 1)) :=
      (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
    rw [sub_self, zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (Real.arccos ∘ fun R : ℝ => (R - 1) / R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.pi / 2)) := by
    simpa [Real.arccos_zero] using (Real.continuous_arccos.tendsto 0).comp hdiv
  exact hcomp

lemma tendsto_halfG1_nhdsWithin_one :
    Tendsto halfG1 (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.pi / 2 - 1)) := by
  have heq : ∀ᶠ R : ℝ in nhdsWithin 1 (Set.Ioi 1),
      halfG1 R = alphaStar R 1 - 1 + Real.cos (alphaStar R 1) / (1 + Real.sin (alphaStar R 1)) := by
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR1 : 1 < R := hR
    set α := alphaStar R 1 with hα_def
    have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [alphaStar_pos hR1, Real.pi_pos], alphaStar_lt_half_pi hR1⟩
    have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (alphaStar_pos hR1) (by linarith [alphaStar_lt_half_pi hR1, Real.pi_pos])
    have hR1_eq : R1Val R = 1 / Real.cos α := by rw [cos_alphaStar_eq_inv_R1 hR1, one_div_one_div]
    rw [halfG1_eq_alpha_form hR1, ← hα_def, Real.tan_eq_sin_div_cos,
        show r1Val R = 1 / Real.cos α - 1 by linarith [R1Val_eq_one_add_r1Val hR1, hR1_eq]]
    have h1 : 1 / Real.cos α - Real.sin α / Real.cos α = Real.cos α / (1 + Real.sin α) := by
      have hne1 : Real.cos α ≠ 0 := ne_of_gt hcα
      have hne2 : 1 + Real.sin α ≠ 0 := by linarith
      field_simp
      linarith only [Real.sin_sq_add_cos_sq α]
    linarith
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have ha := tendsto_alphaStar_nhdsWithin_one
  have hcos : Tendsto (fun R => Real.cos (alphaStar R 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := (Real.continuous_cos.tendsto (Real.pi / 2)).comp ha
    rw [Real.cos_pi_div_two] at h; exact h
  have hsin : Tendsto (fun R => 1 + Real.sin (alphaStar R 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 2) := by
    have h := (Real.continuous_sin.tendsto (Real.pi / 2)).comp ha
    rw [Real.sin_pi_div_two] at h
    have hadd : Tendsto (fun R => (1 : ℝ) + Real.sin (alphaStar R 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds ((1 : ℝ) + 1)) :=
      tendsto_const_nhds.add h
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hadd
  have hfrac : Tendsto (fun R => Real.cos (alphaStar R 1) / (1 + Real.sin (alphaStar R 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := hcos.div hsin (by norm_num)
    rw [zero_div] at h; exact h
  have hsub : Tendsto (fun R => alphaStar R 1 - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.pi / 2 - 1)) :=
    ha.sub tendsto_const_nhds
  simpa using hsub.add hfrac

/-- **Corollary B.4 (`cor_B_4_halfplane_limit`):** 100% unconditional. -/
theorem cor_B_4_halfplane_limit
    (u v : ℝ) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v)) ∧
    (¬TrapezoidB0 u v → LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1) := by
  have htend : Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- Pick `X ∈ Ω̃_1` within `ε/3` of `Mfunc u v`
    have hlt1 : Mfunc u v < Mfunc u v + ε / 3 := by linarith
    obtain ⟨_, ⟨X, hX, rfl⟩, hXlt⟩ := exists_lt_of_csInf_lt (Mfunc_nonempty u v) hlt1
    -- Pick `Q ∈ InHalfPlaneExt (-u)` within `ε/3` of `distHalfPlaneExt (-u) X`
    have hlt2 : distHalfPlaneExt (-u) X < distHalfPlaneExt (-u) X + ε / 3 := by linarith
    have hneQ : ((fun Q => dExt X Q) '' {Q : ℝ × ℝ | InHalfPlaneExt (-u) Q}).Nonempty :=
      ⟨dExt X (1, -u), (1, -u), halfPlane_mem_base (-u), rfl⟩
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQlt⟩ := exists_lt_of_csInf_lt hneQ hlt2
    -- Perturb radially: `Q' = (Q.1 + η, Q.2)` with `η = min (ε / 6) 1 > 0`
    set η := min (ε / 6) 1 with hη_def
    have hη_pos : 0 < η := lt_min (by linarith) zero_lt_one
    have hη_lt : η < ε / 3 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set Q' : ℝ × ℝ := (Q.1 + η, Q.2) with hQ'_def
    have hQ'1 : InOtildeOne Q' := by dsimp [InOtildeOne, Q']; linarith [hQ.1]
    have hdQQ' : dExt Q Q' = η := by
      have hgam : |Q.2 - Q'.2| ≤ gammaRad Q.1 + gammaRad Q'.1 := by
        dsimp [Q']; rw [sub_self, abs_zero]; linarith [gammaRad_nonneg Q.1, gammaRad_nonneg (Q.1 + η)]
      rw [dExt_eq_chord hgam]; dsimp [Q']; rw [sub_self, abs_zero, Real.cos_zero]
      rw [show Q.1 ^ 2 + (Q.1 + η) ^ 2 - 2 * Q.1 * (Q.1 + η) * 1 = η ^ 2 by ring, Real.sqrt_sq hη_pos.le]
    have hc0 : 0 < Real.cos (Q.2 + u) :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp (by simpa [sub_neg_eq_add] using hQ.2.1))
    set e0 := η * Real.cos (Q.2 + u) with he0_def
    have he0_pos : 0 < e0 := mul_pos hη_pos hc0
    set δ := min (Real.cos (Q.2 + u)) (e0 / (Q'.1 ^ 2 + 1)) with hδ_def
    have hδ_pos : 0 < δ := lt_min hc0 (div_pos he0_pos (by positivity))
    refine ⟨δ, hδ_pos, ?_⟩
    intro R hR_Ioi hR_dist
    have hR : 1 < R := hR_Ioi
    have hRm1_lt : R - 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < R - 1)] at hR_dist; exact hR_dist
    have hQ'_in : InDiskExt R (-u) Q' := by
      refine ⟨hQ'1, ?_, ?_⟩
      · have hcos_lt : Real.cos (alphaStar R 1) < Real.cos |Q.2 + u| := by
          rw [cos_alphaStar hR, Real.cos_abs]
          have h1 : (R - 1) / R < R - 1 := div_lt_self (by linarith) hR
          exact lt_trans h1 (lt_of_lt_of_le hRm1_lt (min_le_left _ _))
        have hlt_a : |Q.2 + u| < alphaStar R 1 := by
          by_contra hge; push Not at hge
          have := Real.strictAntiOn_cos.antitoneOn
            ⟨(alphaStar_pos hR).le, by linarith [alphaStar_lt_half_pi hR, Real.pi_pos]⟩
            ⟨abs_nonneg _, by linarith [(by simpa [sub_neg_eq_add] using hQ.2.1 : |Q.2 + u| < Real.pi / 2), Real.pi_pos]⟩ hge
          linarith
        dsimp [Q']; rw [sub_neg_eq_add]; exact hlt_a.le
      · have hdot_ge : 1 + e0 ≤ Q'.1 * Real.cos (Q.2 + u) := by
          dsimp [Q']; rw [add_mul, ← he0_def]
          have hQ2 := hQ.2.2; rw [sub_neg_eq_add] at hQ2; linarith
        have hr1_gt : (Q'.1 ^ 2 + 1) / e0 < r1Val R := by
          unfold r1Val
          rw [div_lt_div_iff₀ he0_pos (by linarith : 0 < R - 1), one_mul]
          have h1 : R - 1 < e0 / (Q'.1 ^ 2 + 1) := lt_of_lt_of_le hRm1_lt (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at h1; linarith
        have hsq : Q'.1 ^ 2 + R1Val R ^ 2 - 2 * Q'.1 * R1Val R * Real.cos (Q'.2 - -u) ≤ r1Val R ^ 2 := by
          dsimp [Q']; rw [sub_neg_eq_add, R1Val_eq_one_add_r1Val hR]
          have hprod : 2 * e0 * r1Val R > 2 * (Q'.1 ^ 2 + 1) := by
            have := mul_lt_mul_of_pos_left hr1_gt (by linarith : 0 < 2 * e0)
            have heq : 2 * e0 * ((Q'.1 ^ 2 + 1) / e0) = 2 * (Q'.1 ^ 2 + 1) := by field_simp [ne_of_gt he0_pos]
            linarith
          have hr1p := r1Val_pos hR
          dsimp [Q'] at hdot_ge hprod
          nlinarith only [hdot_ge, hprod, hr1p, he0_pos]
        have hnsq := norm_sub_projExt_sq Q' (R1Val R, -u)
        have hp : projExt (R1Val R, -u) = R1Val R • unitPt (-u) := rfl
        rw [hp] at hnsq
        rw [dist_eq_norm]
        nlinarith only [hnsq, hsq, norm_nonneg (projExt Q' - R1Val R • unitPt (-u)), r1Val_pos hR]
    have hL_le : Lend u v R ≤ dExt (1, 0) X + distDiskExt R (-u) X + distHalfPlaneExt v X :=
      csInf_le (Lend_bddBelow hR u v) ⟨X, hX, rfl⟩
    have hd_le : distDiskExt R (-u) X ≤ dExt X Q' := distDiskExt_le_of_mem hR hX hQ'_in
    have htri : dExt X Q' ≤ dExt X Q + dExt Q Q' := dExt_triangle hX hQ.1 hQ'1
    have hlow : Mfunc u v ≤ Lend u v R := Mfunc_le_Lend hR u v
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  refine ⟨htend, ?_⟩
  intro hOut
  rcases le_or_gt u (Real.pi / 2 - 1) with hu_le | hu_gt
  · have h1 := LambdaTilde_le_distHalfPlaneExt_base hv0 hvpi
    have hM : distHalfPlaneExt v (1, 0) ≤ Mfunc u v := by
      unfold Mfunc
      refine le_csInf (Mfunc_nonempty u v) ?_
      rintro _ ⟨X, hX, rfl⟩
      linarith [distHalfPlaneExt_triangle (θ := v) (X := (1, 0)) (Y := X) le_rfl hX,
        distHalfPlaneExt_nonneg (θ := -u) hX]
    linarith
  · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · have hLT0 : LambdaTilde 0 = 0 := by
        unfold LambdaTilde; rw [ite_eq_left_iff.mpr (fun h => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h)]; simp
      rw [hLT0]
      have hM : u + 1 - Real.pi / 2 ≤ Mfunc u 0 := by
        unfold Mfunc
        refine le_csInf (Mfunc_nonempty u 0) ?_
        rintro _ ⟨X, hX, rfl⟩
        have htri := distHalfPlaneExt_triangle (θ := -u) (X := (1, 0)) (Y := X) le_rfl hX
        have hcal := distHalfPlaneExt_neg_cal (u := u) (X := (1, 0)) le_rfl
        rw [F1_one] at hcal
        linarith [distHalfPlaneExt_nonneg (θ := 0) hX]
      linarith
    · have hcase : Real.pi / 2 ≤ u ∨ 2 * Real.pi / 3 - u ≤ v := by
        by_contra h; push Not at h
        exact hOut ⟨hu_gt, h.1, hv_pos, h.2⟩
      have hEv : ∀ᶠ R : ℝ in nhdsWithin 1 (Set.Ioi 1),
          u - halfG1 R + LambdaTilde v ≤ Lend u v R := by
        filter_upwards [self_mem_nhdsWithin] with R hR
        have hR1 : 1 < R := hR
        have hOutR : ¬TrapezoidB R u v := by
          intro hB
          rcases hcase with h1 | h2
          · linarith [hB.2.1, alphaStar_lt_half_pi hR1]
          · linarith [hB.2.2.2, alphaStar_lt_half_pi hR1]
        exact thm_B_3_outside_B R u v hR1 hu hv0 hvpi hOutR
      have hlim_lhs : Tendsto (fun R => u - halfG1 R + LambdaTilde v)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (u - (Real.pi / 2 - 1) + LambdaTilde v)) :=
        (tendsto_const_nhds.sub tendsto_halfG1_nhdsWithin_one).add tendsto_const_nhds
      have hlim := le_of_tendsto_of_tendsto hlim_lhs htend hEv
      linarith

/-! ### 4. Proof of Lemma B.5 (`lem_B_5_lambda_dual`) -/

private lemma Ddual_le_g_func {v ψ x : ℝ}
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2)
    (hx0 : 0 < x + v) (hxpi : x + v < Real.pi) :
    Ddual v ψ ≤ Real.cos ψ - Real.cos (v - ψ) + Real.sin ψ * Real.tan ((x + v) / 2) - x + Real.pi / 2 - 1 := by
  set s := Real.sin ψ with hs_def
  have hs_ge : √3 / 2 ≤ s := by
    rw [hs_def, ← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hψ2⟩ hψ1
  have hs_le1 : s ≤ 1 := Real.sin_le_one ψ
  have hs_pos : 0 < s := by
    have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num); linarith
  have h1s_nn : 0 ≤ 1 - s := by linarith
  have h1s_lt : 1 - s < 1 / 2 := by
    have : (1 : ℝ) < √3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  set a := Real.arcsin (1 - s) with ha_def
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.mpr h1s_nn
  have ha_lt : a < Real.pi / 6 := by
    have hhalf : Real.pi / 6 = Real.arcsin (1 / 2) := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [ha_def, hhalf]; exact Real.arcsin_lt_arcsin (by linarith) h1s_lt (by norm_num)
  set w0 := Real.pi / 4 + a / 2 with hw0_def
  have hw0_pos : 0 < w0 := by linarith [Real.pi_pos]
  have hw0_lt : w0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_2w0 : Real.cos (2 * w0) = s - 1 := by
    rw [show 2 * w0 = a + Real.pi / 2 by rw [hw0_def]; ring, Real.cos_add_pi_div_two,
        ha_def, Real.sin_arcsin (by linarith) (by linarith)]; ring
  have hcos_w0_sq : Real.cos w0 ^ 2 = s / 2 := by
    have h := Real.cos_two_mul w0; linarith
  have hsin_2w0 : Real.sin (2 * w0) = √(2 * s - s ^ 2) := by
    rw [show 2 * w0 = a + Real.pi / 2 by rw [hw0_def]; ring, Real.sin_add_pi_div_two,
        ha_def, Real.cos_arcsin]
    congr 1; ring
  have htan_w0 : s * Real.tan w0 = √(2 * s - s ^ 2) := by
    have hcw0 : Real.cos w0 ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hw0_lt⟩)
    rw [← hsin_2w0, Real.sin_two_mul, Real.tan_eq_sin_div_cos, show s = 2 * Real.cos w0 ^ 2 by linarith]
    field_simp
  set x0 := 2 * w0 - v with hx0_def
  let g : ℝ → ℝ := fun t => Real.cos ψ - Real.cos (v - ψ) + s * Real.tan ((t + v) / 2) - t + Real.pi / 2 - 1
  have hg_x0 : g x0 = Ddual v ψ := by
    dsimp [g]; unfold Ddual Kdual
    rw [show (x0 + v) / 2 = w0 by rw [hx0_def]; ring, htan_w0, ← hs_def, ← ha_def, hx0_def, hw0_def]; ring
  rw [← hg_x0]
  have hderiv : ∀ t : ℝ, 0 < t + v → t + v < Real.pi →
      HasDerivAt g ((s / 2) / Real.cos ((t + v) / 2) ^ 2 - 1) t := by
    intro t ht0 htpi
    have hc : Real.cos ((t + v) / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have h1 : HasDerivAt (fun y : ℝ => (y + v) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id' t).add_const v).div_const 2
    have h2 : HasDerivAt (fun y : ℝ => Real.tan ((y + v) / 2)) ((1 / Real.cos ((t + v) / 2) ^ 2) * (1 / 2)) t := by
      change HasDerivAt (Real.tan ∘ fun y : ℝ => (y + v) / 2) _ t
      exact (Real.hasDerivAt_tan hc).comp t h1
    have h3 : HasDerivAt (fun y : ℝ => Real.cos ψ - Real.cos (v - ψ) + s * Real.tan ((y + v) / 2) - y + Real.pi / 2 - 1)
        (0 + s * ((1 / Real.cos ((t + v) / 2) ^ 2) * (1 / 2)) - 1 + 0 - 0) t :=
      ((((hasDerivAt_const t _).add (h2.const_mul s)).sub (hasDerivAt_id' t)).add (hasDerivAt_const t _)).sub (hasDerivAt_const t _)
    convert h3 using 1; ring
  rcases lt_trichotomy x x0 with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc x x0) := fun t ht =>
      (hderiv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont
      (fun t ht => hderiv t (by linarith [ht.1]) (by linarith [ht.2]))
    have hcw_ge : Real.cos w0 ≤ Real.cos ((c + v) / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_pos]⟩
        ⟨hw0_pos.le, by linarith [Real.pi_pos]⟩ (by linarith [hc.2])
    have hcw_pos : 0 < Real.cos ((c + v) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hder_le : (s / 2) / Real.cos ((c + v) / 2) ^ 2 - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity), ← hcos_w0_sq]
      have hc0 : 0 < Real.cos w0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hw0_lt⟩
      nlinarith only [hcw_ge, hc0, hcw_pos]
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    have hgx : g x0 ≤ g x := by nlinarith only [hslope, hder_le, hlt]
    exact hgx
  · exact le_rfl
  · have hcont : ContinuousOn g (Set.Icc x0 x) := fun t ht =>
      (hderiv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt hcont
      (fun t ht => hderiv t (by linarith [ht.1]) (by linarith [ht.2]))
    have hcw_le : Real.cos ((c + v) / 2) ≤ Real.cos w0 :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hw0_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_pos]⟩ (by linarith [hc.1])
    have hcw_pos : 0 < Real.cos ((c + v) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hder_ge : 0 ≤ (s / 2) / Real.cos ((c + v) / 2) ^ 2 - 1 := by
      rw [sub_nonneg, one_le_div (by positivity), ← hcos_w0_sq]
      have hc0 : 0 < Real.cos w0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hw0_lt⟩
      nlinarith only [hcw_le, hc0, hcw_pos]
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
    have hgx : g x0 ≤ g x := by nlinarith only [hslope, hder_ge, hgt]
    exact hgx

/-- **Lemma B.5 (`lem_B_5_lambda_dual`):** 100% unconditional. -/
theorem lem_B_5_lambda_dual
    (v ψ : ℝ) (hv0 : 0 < v) (hv : v ≤ Real.pi / 2)
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2)
    (hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2)
    (hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ Real.sqrt 3 * (1 - Real.cos v)) :
    min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v := by
  unfold LambdaStar
  refine le_csInf ⟨Mfunc 0 v - 0 + Real.pi / 2 - 1, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  by_cases hOut : ¬TrapezoidB0 u v
  · exact le_trans (min_le_left _ _) ((cor_B_4_halfplane_limit u v hu hv0.le (by linarith)).2 hOut)
  · push Not at hOut
    refine le_trans (min_le_right _ _) ?_
    set θ := u + v with hθ_def
    have hθ_lo : Real.pi / 2 - 1 + v < θ := by linarith [hOut.1]
    have hθ_hi1 : θ < Real.pi / 2 + v := by linarith [hOut.2.1]
    have hθ_hi2 : θ < 2 * Real.pi / 3 := by linarith [hOut.2.2.2]
    rcases lt_or_ge θ ψ with hlt_ψ | hge_ψ
    · -- Lower range `θ < ψ`
      have hψv_le : ψ - v ≤ Real.pi / 2 := hLow (lt_trans hθ_lo hlt_ψ)
      have hM : 1 - Real.cos u ≤ Mfunc u v := by
        simpa using Mfunc_ge_dual (α := u) (β := v) (lam := 1) (mu := 0)
          zero_le_one le_rfl le_rfl zero_le_one (by norm_num)
      have hdec : Real.pi / 2 - (ψ - v) - Real.cos (ψ - v) ≤ Real.pi / 2 - u - Real.cos u := by
        let q : ℝ → ℝ := fun t => Real.pi / 2 - t - Real.cos t
        have hcont : ContinuousOn q (Set.Icc u (ψ - v)) := by fun_prop
        have hdiff : ∀ t ∈ Set.Ioo u (ψ - v), HasDerivAt q (-1 + Real.sin t) t := by
          intro t _
          have h1 := ((hasDerivAt_const t (Real.pi / 2)).sub (hasDerivAt_id' t)).sub (Real.hasDerivAt_cos t)
          convert h1 using 1; ring
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q _ (by linarith : u < ψ - v) hcont hdiff
        have hder : -1 + Real.sin c ≤ 0 := by linarith [Real.sin_le_one c]
        rw [eq_div_iff (ne_of_gt (by linarith : 0 < (ψ - v) - u))] at hslope
        dsimp [q] at hslope; nlinarith only [hslope, hder, hlt_ψ, hθ_def]
      have hsin_tan : Real.sin ψ * Real.tan (ψ / 2) = 1 - Real.cos ψ := by
        have hc : Real.cos (ψ / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        rw [Real.tan_eq_sin_div_cos, show ψ = 2 * (ψ / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
        field_simp; linarith only [Real.sin_sq_add_cos_sq (ψ / 2)]
      have hg := Ddual_le_g_func (v := v) (ψ := ψ) (x := ψ - v) hψ1 hψ2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hcos_comm : Real.cos (v - ψ) = Real.cos (ψ - v) := by rw [← Real.cos_neg (v - ψ), neg_sub]
      rw [show ψ - v + v = ψ by ring, hsin_tan, hcos_comm] at hg
      linarith
    · rcases le_or_gt θ (Real.pi - ψ) with hle_hi | hgt_hi
      · -- Middle range `ψ ≤ θ ≤ π - ψ`
        have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        have hsinψ_le : Real.sin ψ ≤ Real.sin θ := by
          rcases le_or_gt θ (Real.pi / 2) with hle | hgt
          · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hψ2⟩
              ⟨by linarith [Real.pi_pos], hle⟩ hge_ψ
          · rw [← Real.sin_pi_sub θ]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hψ2⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
        have hsin_diff_le : Real.sin (θ - ψ) ≤ Real.sin θ := by
          rcases le_or_gt θ (Real.pi / 2) with hle | hgt
          · exact Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], hle⟩ (by linarith [Real.pi_pos])
          · rw [← Real.sin_pi_sub θ]
            exact Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
        set lam := Real.sin ψ / Real.sin θ with hlam_def
        set mu := Real.sin (θ - ψ) / Real.sin θ with hmu_def
        have hlam0 : 0 ≤ lam := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)) hsinθ.le
        have hlam1 : lam ≤ 1 := (div_le_one hsinθ).mpr hsinψ_le
        have hmu0 : 0 ≤ mu := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) hsinθ.le
        have hmu1 : mu ≤ 1 := (div_le_one hsinθ).mpr hsin_diff_le
        have hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (u + v) ≤ 1 := by
          rw [hlam_def, hmu_def, ← hθ_def]
          have hne : Real.sin θ ≠ 0 := ne_of_gt hsinθ
          have heq : (Real.sin ψ / Real.sin θ) ^ 2 + (Real.sin (θ - ψ) / Real.sin θ) ^ 2 +
              2 * (Real.sin ψ / Real.sin θ) * (Real.sin (θ - ψ) / Real.sin θ) * Real.cos θ = 1 := by
            field_simp; rw [Real.sin_sub]
            have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith only [Real.sin_sq_add_cos_sq θ]
            calc _ = Real.sin ψ ^ 2 * (1 - Real.cos θ ^ 2) + Real.sin θ ^ 2 * Real.cos ψ ^ 2 := by ring
              _ = Real.sin θ ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by rw [← h1]; ring
              _ = Real.sin θ ^ 2 := by rw [Real.sin_sq_add_cos_sq ψ, mul_one]
          exact heq.le
        have hdual := Mfunc_ge_dual hlam0 hlam1 hmu0 hmu1 hnorm
        have hsin_tan : Real.sin θ * Real.tan (θ / 2) = 1 - Real.cos θ := by
          have hc : Real.cos (θ / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
          rw [Real.tan_eq_sin_div_cos, show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
          field_simp; linarith only [Real.sin_sq_add_cos_sq (θ / 2)]
        have hid : lam * (1 - Real.cos u) + mu * (1 - Real.cos v) =
            Real.cos ψ - Real.cos (v - ψ) + Real.sin ψ * Real.tan (θ / 2) := by
          rw [hlam_def, hmu_def]
          have hne : Real.sin θ ≠ 0 := ne_of_gt hsinθ
          suffices hmul : Real.sin ψ * (1 - Real.cos u) + Real.sin (θ - ψ) * (1 - Real.cos v) =
              Real.sin θ * (Real.cos ψ - Real.cos (v - ψ)) + Real.sin ψ * (Real.sin θ * Real.tan (θ / 2)) by
            have h1 : Real.sin θ * (Real.sin ψ / Real.sin θ * (1 - Real.cos u) + Real.sin (θ - ψ) / Real.sin θ * (1 - Real.cos v)) =
                Real.sin θ * (Real.cos ψ - Real.cos (v - ψ) + Real.sin ψ * Real.tan (θ / 2)) := by
              field_simp; linarith
            exact mul_left_cancel₀ hne h1
          rw [hsin_tan, hθ_def, Real.sin_sub, Real.sin_add, Real.cos_add, Real.cos_sub]
          calc Real.sin ψ * (1 - Real.cos u) +
                ((Real.sin u * Real.cos v + Real.cos u * Real.sin v) * Real.cos ψ -
                 (Real.cos u * Real.cos v - Real.sin u * Real.sin v) * Real.sin ψ) * (1 - Real.cos v)
              = (Real.sin u * Real.cos v + Real.cos u * Real.sin v) *
                  (Real.cos ψ - (Real.cos v * Real.cos ψ + Real.sin v * Real.sin ψ)) +
                Real.sin ψ * (1 - (Real.cos u * Real.cos v - Real.sin u * Real.sin v)) +
                Real.cos u * Real.sin ψ * (Real.sin v ^ 2 + Real.cos v ^ 2 - 1) := by ring
            _ = (Real.sin u * Real.cos v + Real.cos u * Real.sin v) *
                  (Real.cos ψ - (Real.cos v * Real.cos ψ + Real.sin v * Real.sin ψ)) +
                Real.sin ψ * (1 - (Real.cos u * Real.cos v - Real.sin u * Real.sin v)) := by
              rw [Real.sin_sq_add_cos_sq v]; ring
        have hg := Ddual_le_g_func (v := v) (ψ := ψ) (x := u) hψ1 hψ2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        linarith
      · -- Upper range `π - ψ < θ`
        have hH := hHigh (lt_min (lt_trans hgt_hi hθ_hi1) (lt_trans hgt_hi hθ_hi2))
        have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
        have hcos_gt : -(1 / 2 : ℝ) < Real.cos θ := by
          rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
          exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_hi2
        have hdual := Mfunc_ge_dual (α := u) (β := v) (lam := 1) (mu := -2 * Real.cos θ)
          zero_le_one le_rfl (by linarith) (by linarith) (by rw [← hθ_def]; nlinarith only [])
        set u0 := Real.pi - ψ - v with hu0_def
        have hu0_nn : 0 ≤ u0 := by linarith
        have hu0_lt : u0 < u := by linarith
        let hfun : ℝ → ℝ := fun t => (1 - Real.cos t) - 2 * Real.cos (t + v) * (1 - Real.cos v) - t + Real.pi / 2 - 1
        have hinc : hfun u0 ≤ hfun u := by
          have hcont : ContinuousOn hfun (Set.Icc u0 u) := by fun_prop
          have hdiff : ∀ t ∈ Set.Ioo u0 u, HasDerivAt hfun (Real.sin t - 1 + 2 * (1 - Real.cos v) * Real.sin (t + v)) t := by
            intro t _
            have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin t) t := by
              convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
            have h2 : HasDerivAt (fun x : ℝ => 2 * Real.cos (x + v) * (1 - Real.cos v))
                (2 * (-Real.sin (t + v)) * (1 - Real.cos v)) t := by
              have hc' := (Real.hasDerivAt_cos (t + v)).comp t ((hasDerivAt_id' t).add_const v)
              simpa using (hc'.const_mul 2).mul_const (1 - Real.cos v)
            have h3 := (((h1.sub h2).sub (hasDerivAt_id' t)).add (hasDerivAt_const t (Real.pi / 2))).sub (hasDerivAt_const t 1)
            convert h3 using 1; ring
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope hfun _ hu0_lt hcont hdiff
          have hsin_c : Real.sin u0 ≤ Real.sin c :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [hu0_nn, Real.pi_pos], by linarith [hOut.2.1]⟩
              ⟨by linarith [hc.1, hu0_nn, Real.pi_pos], by linarith [hc.2, hOut.2.1]⟩ hc.1.le
          have hsin_cv : √3 / 2 ≤ Real.sin (c + v) := by
            rw [← Real.sin_pi_div_three]
            rcases le_or_gt (c + v) (Real.pi / 2) with hle | hgt
            · exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [hc.1, hu0_nn, hv0, Real.pi_pos], hle⟩ (by linarith [hc.1])
            · rw [← Real.sin_pi_sub (c + v)]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [hc.2, Real.pi_pos], by linarith⟩ (by linarith [hc.2])
          have hder : 0 ≤ Real.sin c - 1 + 2 * (1 - Real.cos v) * Real.sin (c + v) := by
            have h1c : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
            nlinarith only [hH, hsin_c, hsin_cv, h1c, hu0_def]
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hu0_lt))] at hslope
          nlinarith only [hslope, hder, hu0_lt]
        have hsin_tan : Real.sin ψ * Real.tan ((Real.pi - ψ) / 2) = 1 + Real.cos ψ := by
          have hs : Real.sin (ψ / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
          rw [show (Real.pi - ψ) / 2 = Real.pi / 2 - ψ / 2 by ring, Real.tan_pi_div_two_sub,
              Real.tan_eq_sin_div_cos, inv_div, show ψ = 2 * (ψ / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
          field_simp; linarith only [Real.sin_sq_add_cos_sq (ψ / 2)]
        have hEq : hfun u0 = Real.cos ψ - Real.cos (v - ψ) + Real.sin ψ * Real.tan ((u0 + v) / 2) - u0 + Real.pi / 2 - 1 := by
          dsimp [hfun]
          rw [show u0 + v = Real.pi - ψ by rw [hu0_def]; ring, hsin_tan, Real.cos_pi_sub,
              show u0 = Real.pi - (ψ + v) by rw [hu0_def]; ring, Real.cos_pi_sub, Real.cos_add, Real.cos_sub]
          ring
        have hg := Ddual_le_g_func (v := v) (ψ := ψ) (x := u0) hψ1 hψ2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        dsimp [hfun] at hinc hEq
        rw [hθ_def] at hdual
        linarith

end MPSHorseshoe.Proofs
end
