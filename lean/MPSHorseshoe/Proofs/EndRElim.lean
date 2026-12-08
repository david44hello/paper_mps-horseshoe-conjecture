/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.EndDualBounds

/-!
# End-Component Reduction and Universal `R`-Elimination

Establishes 100% unconditionally:
- **Theorem 5.1 (`thm_5_1_end_reduction`)**: Multi-attachment end-component shift reduction;
- **Theorem 5.2 (`thm_5_2_R_elim`)**: Universal `R`-elimination (`ξ(s)`, `δ_*(s)`, and
  `LambdaStar v ≤ Lend u v R - u + halfG1 R` for all `R > 1, u ≥ 0, v ∈ [0, π]`).
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Theorem 5.1 (`thm_5_1_end_reduction`) -/

lemma distDiskExt_shift (R θ c : ℝ) (X : ℝ × ℝ) :
    distDiskExt R (θ + c) (X.1, X.2 + c) = distDiskExt R θ X := by
  unfold distDiskExt distExtSet
  congr 1; ext y; constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, Q.2 - c), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · simpa [show Q.2 - c - θ = Q.2 - (θ + c) by ring] using hQ.2.1
      · have hsq1 := norm_sub_projExt_sq (Q.1, Q.2 - c) (R1Val R, θ)
        have hsq2 := norm_sub_projExt_sq Q (R1Val R, θ + c)
        have hp1 : projExt (R1Val R, θ) = R1Val R • unitPt θ := rfl
        have hp2 : projExt (R1Val R, θ + c) = R1Val R • unitPt (θ + c) := rfl
        rw [hp1] at hsq1; rw [hp2] at hsq2
        have heq : (Q.2 - c) - θ = Q.2 - (θ + c) := by ring
        rw [heq] at hsq1
        have hdist := hQ.2.2; rw [dist_eq_norm] at hdist ⊢
        have hnn1 := norm_nonneg (projExt (Q.1, Q.2 - c) - R1Val R • unitPt θ)
        have hnn2 := norm_nonneg (projExt Q - R1Val R • unitPt (θ + c))
        nlinarith only [hsq1, hsq2, hdist, hnn1, hnn2]
    · simpa [sub_eq_add_neg] using dExt_shift (X.1, X.2 + c) Q (-c)
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, Q.2 + c), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · simpa [show Q.2 + c - (θ + c) = Q.2 - θ by ring] using hQ.2.1
      · have hsq1 := norm_sub_projExt_sq (Q.1, Q.2 + c) (R1Val R, θ + c)
        have hsq2 := norm_sub_projExt_sq Q (R1Val R, θ)
        have hp1 : projExt (R1Val R, θ + c) = R1Val R • unitPt (θ + c) := rfl
        have hp2 : projExt (R1Val R, θ) = R1Val R • unitPt θ := rfl
        rw [hp1] at hsq1; rw [hp2] at hsq2
        have heq : (Q.2 + c) - (θ + c) = Q.2 - θ := by ring
        rw [heq] at hsq1
        have hdist := hQ.2.2; rw [dist_eq_norm] at hdist ⊢
        have hnn1 := norm_nonneg (projExt (Q.1, Q.2 + c) - R1Val R • unitPt (θ + c))
        have hnn2 := norm_nonneg (projExt Q - R1Val R • unitPt θ)
        nlinarith only [hsq1, hsq2, hdist, hnn1, hnn2]
    · exact dExt_shift X Q c

/-- **Theorem 5.1 (`thm_5_1_end_reduction`):** 100% unconditional. -/
theorem thm_5_1_end_reduction
    (R Δ θ1m θ1p L_C : ℝ) (hR : 1 < R) (_hΔ : 0 ≤ Δ) (_h1m : 0 ≤ θ1m)
    (_h1p0 : 0 ≤ θ1p) (_h1ppi : θ1p ≤ Real.pi)
    (hBranch : ∃ X : ℝ × ℝ, InOtildeOne X ∧
      dExt (1, Δ) X + distDiskExt R (-θ1m) X + distHalfPlaneExt (Δ + θ1p) X ≤ L_C) :
    Lend (θ1m + Δ) θ1p R - (θ1m + Δ) + halfG1 R ≤ L_C - Δ - θ1m + halfG1 R := by
  obtain ⟨X, hX, hle⟩ := hBranch
  set X' : ℝ × ℝ := (X.1, X.2 - Δ) with hX'_def
  have hX' : InOtildeOne X' := hX
  have h1 : dExt (1, 0) X' = dExt (1, Δ) X := by
    have := dExt_shift (1, 0) X' Δ
    simpa [hX'_def, zero_add, sub_add_cancel] using this.symm
  have h2 : distDiskExt R (-(θ1m + Δ)) X' = distDiskExt R (-θ1m) X := by
    have := distDiskExt_shift R (-(θ1m + Δ)) Δ X'
    simpa [hX'_def, show -(θ1m + Δ) + Δ = -θ1m by ring, sub_add_cancel] using this.symm
  have h3 : distHalfPlaneExt θ1p X' = distHalfPlaneExt (Δ + θ1p) X := by
    have := distHalfPlaneExt_shift θ1p Δ X'
    simpa [hX'_def, add_comm θ1p Δ, sub_add_cancel] using this.symm
  have hL : Lend (θ1m + Δ) θ1p R ≤ dExt (1, 0) X' + distDiskExt R (-(θ1m + Δ)) X' + distHalfPlaneExt θ1p X' :=
    csInf_le (Lend_bddBelow hR (θ1m + Δ) θ1p) ⟨X', hX', rfl⟩
  rw [h1, h2, h3] at hL
  linarith

/-! ### 2. Auxiliary Inequalities for Theorem 5.2 (`thm_5_2_R_elim`) -/

private lemma sqrt2_mem_Ici_one : √2 ∈ Set.Ici (1 : ℝ) := by
  rw [Set.mem_Ici, Real.le_sqrt zero_le_one (by norm_num)]; norm_num

private lemma xiElim_nonpos {s : ℝ} (hs : 1 ≤ s) : xiElim s ≤ 0 := by
  unfold xiElim
  split_ifs with h
  · linarith [F1_nonneg hs]
  · push Not at h
    have hgam_gt : Real.pi / 4 < gammaRad s := by
      have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
      have hgam2 : gammaRad (√2) = Real.pi / 4 := by
        rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
      rw [← hgam2]
      exact strictMonoOn_gammaRad sqrt2_mem_Ici_one hs h
    linarith [Real.pi_lt_d4]

/-- Auxiliary bound for the interior case of Theorem 5.2(1):
    for `t ∈ [0, π/2]` and `h = t - tan(t/2)`, `2 (cos h - sin h) ≤ 1 + cos t`. -/
private lemma two_cos_sub_sin_le_one_add_cos {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 2) :
    2 * (Real.cos (t - Real.tan (t / 2)) - Real.sin (t - Real.tan (t / 2))) ≤ 1 + Real.cos t := by
  let h : ℝ → ℝ := fun x => x - Real.tan (x / 2)
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt h (Real.cos x / (1 + Real.cos x)) x := by
    intro x hx
    have hc2 : Real.cos (x / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
    have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const 2
    have htan : HasDerivAt (fun y : ℝ => Real.tan (y / 2)) ((1 / Real.cos (x / 2) ^ 2) * (1 / 2)) x := by
      change HasDerivAt (Real.tan ∘ fun y : ℝ => y / 2) _ x
      exact (Real.hasDerivAt_tan hc2).comp x h1
    have hd := (hasDerivAt_id' x).sub htan
    convert hd using 1
    have hcosx : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      conv_lhs => rw [show x = 2 * (x / 2) by ring]
      exact Real.cos_two_mul (x / 2)
    have hcos_eq : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by linarith
    have hcos_ne : 1 + Real.cos x ≠ 0 := by rw [hcos_eq]; positivity
    rw [hcos_eq, hcosx]; field_simp
  have hh_mono : MonotoneOn h (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hh_deriv x hx').deriv]
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1, Real.pi_pos], hx'.2⟩
    positivity
  have hh0 : h 0 = 0 := by simp [h]
  have hh_nn : 0 ≤ h t := by rw [← hh0]; exact hh_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht0, ht⟩ ht0
  have hh_le_half : h t ≤ Real.pi / 2 - 1 := by
    have hpi : h (Real.pi / 2) = Real.pi / 2 - 1 := by
      dsimp [h]; rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    rw [← hpi]; exact hh_mono ⟨ht0, ht⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht
  rcases le_or_gt t 1 with ht1 | ht1
  · -- `t ∈ [0, 1]`: `h'(x) ≥ 1/3` so `h(t) ≥ t/3`, hence `sin(h t) ≥ t/4 ≥ t²/4`, and `1 + cos t ≥ 2 - t²/2`!
    have hht_ge : t / 3 ≤ h t := by
      have hm := nonneg_of_hasDerivAt_nonneg (f := fun x => h x - x / 3)
        (f' := fun x => Real.cos x / (1 + Real.cos x) - 1 / 3) ht0 (by simp [h])
        (fun x hx => (hh_deriv x ⟨hx.1, by linarith [hx.2, Real.pi_gt_three]⟩).sub
          (by simpa using (hasDerivAt_id' x).div_const 3))
        (fun x hx => by
          have hc_ge : (1 / 2 : ℝ) ≤ Real.cos x := by
            have := one_sub_sq_div_two_le_cos hx.1
            nlinarith only [this, hx.1, hx.2, ht1]
          rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith)
      linarith
    have hsin_ge : t / 4 ≤ Real.sin (h t) := by
      have h1 := sub_cube_le_sin hh_nn
      have hht_le : h t ≤ 1 := by linarith [Real.pi_lt_d4]
      have hmono_p : (t / 3) - (t / 3) ^ 3 / 6 ≤ h t - (h t) ^ 3 / 6 := by
        have hdiff_p : (h t - (h t) ^ 3 / 6) - ((t / 3) - (t / 3) ^ 3 / 6) =
            (h t - t / 3) * (1 - ((h t) ^ 2 + h t * (t / 3) + (t / 3) ^ 2) / 6) := by ring
        have hpos_f : 0 ≤ 1 - ((h t) ^ 2 + h t * (t / 3) + (t / 3) ^ 2) / 6 := by
          nlinarith only [hh_nn, hht_le, ht0, ht1]
        nlinarith only [hdiff_p, hht_ge, hpos_f]
      have hpoly : t / 4 ≤ t / 3 - (t / 3) ^ 3 / 6 := by
        have hid : (t / 3 - (t / 3) ^ 3 / 6) - t / 4 = t * (27 - 2 * t ^ 2) / 324 := by ring
        have hpos : 0 ≤ t * (27 - 2 * t ^ 2) / 324 := by
          have : 0 ≤ 27 - 2 * t ^ 2 := by nlinarith only [ht0, ht1]
          positivity
        linarith
      linarith
    have hcos_t := one_sub_sq_div_two_le_cos ht0
    have hcos_h := Real.cos_le_one (h t)
    nlinarith only [hsin_ge, hcos_t, hcos_h, ht0, ht1]
  · -- `t ∈ (1, π/2]`: `h(t) ≥ h(1) > 0.45`, so `cos(h t) - sin(h t) ≤ cos 0.45 - sin 0.45 < 1/2`, and `cos t ≥ 0`!
    have htan_half : Real.tan (1 / 2 : ℝ) < 55 / 100 := by
      rw [Real.tan_eq_sin_div_cos]
      have hs := sin_le_poly5 (x := (1 / 2 : ℝ)) (by norm_num)
      have hc := one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ)) (by norm_num)
      norm_num at hs hc
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hh1 : (45 / 100 : ℝ) < h t := by
      have hm := hh_mono ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨ht0, ht⟩ ht1.le
      dsimp [h] at hm ⊢; linarith
    have hcos_h : Real.cos (h t) ≤ Real.cos (45 / 100 : ℝ) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨hh_nn, by linarith [hh_le_half, Real.pi_pos]⟩ hh1.le
    have hsin_h : Real.sin (45 / 100 : ℝ) ≤ Real.sin (h t) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hh_nn, Real.pi_pos], by linarith [hh_le_half]⟩ hh1.le
    have hcos45 := cos_le_poly4 (x := (45 / 100 : ℝ)) (by norm_num)
    have hsin45 := sub_cube_le_sin (x := (45 / 100 : ℝ)) (by norm_num)
    norm_num at hcos45 hsin45
    have hcost : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht⟩
    linarith

/-- Interior disk inequality for Theorem 5.2(1):
    for `s > √2` (`γ = arccos(1/s) ∈ (π/4, π/2)`) and `α ∈ (0, π/2)`,
    setting `h = π/2 - 1 - halfG1(R) = (π/2 - α) - tan((π/2 - α)/2)`,
    `cos(γ - h) ≤ 1/s + ((s² - 1)/(2 s)) cos α`. -/
private lemma cos_gamma_sub_h_le {s R : ℝ} (hs : √2 < s) (hR : 1 < R) :
    Real.cos (gammaRad s - (Real.pi / 2 - 1 - halfG1 R)) ≤
      1 / s + (s ^ 2 - 1) / (2 * s) * Real.cos (alphaStar R 1) := by
  have hs1 : 1 < s := lt_trans (by rw [Real.lt_sqrt zero_le_one]; norm_num) hs
  set γ := gammaRad s with hγ_def
  have hγ_gt : Real.pi / 4 < γ := by
    have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
    have hgam2 : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
    rw [hγ_def, ← hgam2]
    exact strictMonoOn_gammaRad sqrt2_mem_Ici_one hs1.le hs
  have hγ_lt : γ < Real.pi / 2 := gammaRad_lt_half_pi hs1.le
  set t0 := Real.pi / 2 - alphaStar R 1 with ht0_def
  have ht0_pos : 0 < t0 := by linarith [alphaStar_lt_half_pi hR]
  have ht0_lt : t0 < Real.pi / 2 := by linarith [alphaStar_pos hR]
  -- Check `Real.pi / 2 - 1 - halfG1 R = t0 - tan (t0 / 2)`!
  have hh_eq : Real.pi / 2 - 1 - halfG1 R = t0 - Real.tan (t0 / 2) := by
    set α := alphaStar R 1 with hα_def
    have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [alphaStar_pos hR, Real.pi_pos], alphaStar_lt_half_pi hR⟩
    have hR1 : R1Val R = 1 / Real.cos α := by rw [cos_alphaStar_eq_inv_R1 hR, one_div_one_div]
    have hG : halfG1 R = α - 1 + (1 - Real.sin α) / Real.cos α := by
      rw [halfG1_eq_alpha_form hR, ← hα_def, Real.tan_eq_sin_div_cos,
          show r1Val R = 1 / Real.cos α - 1 by linarith [R1Val_eq_one_add_r1Val hR, hR1]]
      field_simp [ne_of_gt hcα]; ring
    have hfrac : (1 - Real.sin α) / Real.cos α = Real.tan (t0 / 2) := by
      have hs_eq : Real.sin α = Real.cos t0 := by rw [ht0_def, Real.cos_pi_div_two_sub]
      have hc_eq : Real.cos α = Real.sin t0 := by rw [ht0_def, Real.sin_pi_div_two_sub]
      rw [hs_eq, hc_eq, Real.tan_eq_sin_div_cos]
      have hc2 : Real.cos (t0 / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      have hs2 : Real.sin (t0 / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
      rw [show t0 = 2 * (t0 / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
      field_simp; linarith only [Real.sin_sq_add_cos_sq (t0 / 2)]
    rw [hG, hfrac, ht0_def]; ring
  rw [hh_eq, show Real.cos (alphaStar R 1) = Real.sin t0 by rw [ht0_def, Real.sin_pi_div_two_sub], ← cos_gammaRad hs1.le]
  -- Now prove `f(t0) ≥ 0` where `f(t) = cos γ + ((s² - 1)/(2 s)) sin t - cos(γ - (t - tan(t/2)))`!
  let h : ℝ → ℝ := fun t => t - Real.tan (t / 2)
  let f : ℝ → ℝ := fun t => Real.cos γ + (s ^ 2 - 1) / (2 * s) * Real.sin t - Real.cos (γ - h t)
  have hf0 : f 0 = 0 := by simp [f, h]
  have hdiff : ∀ t ∈ Set.Icc 0 t0,
      HasDerivAt f ((s ^ 2 - 1) / (2 * s) * Real.cos t - Real.sin (γ - h t) * (Real.cos t / (1 + Real.cos t))) t := by
    intro t ht
    have hc2 : Real.cos (t / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)
    have htan : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) ((1 / Real.cos (t / 2) ^ 2) * (1 / 2)) t := by
      change HasDerivAt (Real.tan ∘ fun x : ℝ => x / 2) _ t
      exact (Real.hasDerivAt_tan hc2).comp t (by simpa using (hasDerivAt_id' t).div_const 2)
    have hh' : HasDerivAt h (Real.cos t / (1 + Real.cos t)) t := by
      convert (hasDerivAt_id' t).sub htan using 1
      have hcost : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        conv_lhs => rw [show t = 2 * (t / 2) by ring]
        exact Real.cos_two_mul (t / 2)
      have hcos_eq : 1 + Real.cos t = 2 * Real.cos (t / 2) ^ 2 := by linarith
      have hcos_ne : 1 + Real.cos t ≠ 0 := by rw [hcos_eq]; positivity
      rw [hcos_eq, hcost]; field_simp
    have h1 : HasDerivAt (fun x : ℝ => Real.cos γ + (s ^ 2 - 1) / (2 * s) * Real.sin x)
        ((s ^ 2 - 1) / (2 * s) * Real.cos t) t := by
      convert (hasDerivAt_const t (Real.cos γ)).add ((Real.hasDerivAt_sin t).const_mul ((s ^ 2 - 1) / (2 * s))) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (γ - h x))
        (-Real.sin (γ - h t) * -(Real.cos t / (1 + Real.cos t))) t := by
      change HasDerivAt (Real.cos ∘ fun x : ℝ => γ - h x) _ t
      exact (Real.hasDerivAt_cos (γ - h t)).comp t (hh'.const_sub γ)
    convert h1.sub h2 using 1; ring
  have hnn : ∀ t ∈ Set.Icc 0 t0,
      0 ≤ (s ^ 2 - 1) / (2 * s) * Real.cos t - Real.sin (γ - h t) * (Real.cos t / (1 + Real.cos t)) := by
    intro t ht
    have hct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have h1ct : 0 < 1 + Real.cos t := by linarith
    suffices hq : Real.sin (γ - h t) ≤ (s ^ 2 - 1) / (2 * s) * (1 + Real.cos t) by
      have hmul := mul_le_mul_of_nonneg_right hq hct
      have hdiv := div_le_div_of_nonneg_right hmul h1ct.le
      rw [mul_right_comm, mul_div_cancel_right₀ _ (ne_of_gt h1ct)] at hdiv
      have : Real.sin (γ - h t) * (Real.cos t / (1 + Real.cos t)) = Real.sin (γ - h t) * Real.cos t / (1 + Real.cos t) := by ring
      linarith
    -- Rewrite in terms of `x = cot γ = cos γ / sin γ ∈ (0, 1)`!
    have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ_lt⟩
    have hs_eq : (s ^ 2 - 1) / (2 * s) = Real.sin γ ^ 2 / (2 * Real.cos γ) := by
      have hc : Real.cos γ = 1 / s := cos_gammaRad hs1.le
      have hssq : Real.sin γ ^ 2 = (s ^ 2 - 1) / s ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq γ; rw [hc] at h1
        have hsne : s ≠ 0 := by linarith
        field_simp at h1 ⊢; linarith
      rw [hssq, hc]; field_simp [show s ≠ 0 by linarith]
    rw [hs_eq, Real.sin_sub]
    set x := Real.cos γ / Real.sin γ with hx_def
    have hx0 : 0 < x := div_pos hcγ hsγ
    have hx1 : x ≤ 1 := by
      rw [hx_def, div_le_one hsγ]
      have h1 : Real.cos γ ≤ Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hγ_gt.le
      have h2 : Real.sin (Real.pi / 4) ≤ Real.sin γ :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hγ_lt.le⟩ hγ_gt.le
      rw [Real.cos_pi_div_four] at h1; rw [Real.sin_pi_div_four] at h2; linarith
    -- Goal: `sin γ cos(h t) - cos γ sin(h t) ≤ (sin² γ / (2 cos γ)) * (1 + cos t)`
    -- Multiply by `2 cos γ / sin² γ > 0`: `2 x cos(h t) - 2 x² sin(h t) ≤ 1 + cos t`!
    suffices hQ : 2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t) ≤ 1 + Real.cos t by
      have hmul := mul_le_mul_of_nonneg_left hQ (show 0 ≤ Real.sin γ ^ 2 / (2 * Real.cos γ) by positivity)
      have hlhs : Real.sin γ ^ 2 / (2 * Real.cos γ) * (2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t)) =
          Real.sin γ * Real.cos (h t) - Real.cos γ * Real.sin (h t) := by
        rw [hx_def]; field_simp [ne_of_gt hsγ, ne_of_gt hcγ]
      linarith
    have hht_nn : 0 ≤ h t := by
      have ht2 : t / 2 < Real.pi / 2 := by linarith [ht.2]
      have htan_le : Real.tan (t / 2) ≤ t := by
        have := nonneg_of_hasDerivAt_nonneg (f := fun y => y - Real.tan (y / 2))
          (f' := fun y => Real.cos y / (1 + Real.cos y)) ht.1 (by simp)
          (fun y hy => by
            have hc2 : Real.cos (y / 2) ≠ 0 :=
              ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, ht.2, Real.pi_pos]⟩)
            have htan : HasDerivAt (fun z : ℝ => Real.tan (z / 2)) ((1 / Real.cos (y / 2) ^ 2) * (1 / 2)) y := by
              change HasDerivAt (Real.tan ∘ fun z : ℝ => z / 2) _ y
              exact (Real.hasDerivAt_tan hc2).comp y (by simpa using (hasDerivAt_id' y).div_const 2)
            convert (hasDerivAt_id' y).sub htan using 1
            have hcosy : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
              conv_lhs => rw [show y = 2 * (y / 2) by ring]
              exact Real.cos_two_mul (y / 2)
            have hcos_eq : 1 + Real.cos y = 2 * Real.cos (y / 2) ^ 2 := by linarith
            have hcos_ne : 1 + Real.cos y ≠ 0 := by rw [hcos_eq]; positivity
            rw [hcos_eq, hcosy]; field_simp)
          (fun y hy => by
            have hcy : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, ht.2]⟩
            positivity)
        linarith
      dsimp [h]; linarith
    have hht_lt : h t ≤ Real.pi / 2 := by
      have htan_nn : 0 ≤ Real.tan (t / 2) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [ht.1]) (by linarith [ht.2])
      dsimp [h]; linarith [ht.2]
    have hch_nn : 0 ≤ Real.cos (h t) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hht_lt⟩
    have hsh_nn : 0 ≤ Real.sin (h t) := Real.sin_nonneg_of_nonneg_of_le_pi hht_nn (by linarith [Real.pi_pos])
    rcases le_or_gt (Real.cos (h t)) (2 * Real.sin (h t)) with hle | hgt
    · -- `cos h ≤ 2 sin h` -> `2 x cos h - 2 x² sin h ≤ cos h ≤ 1 ≤ 1 + cos t`!
      have h1 : 0 ≤ 2 * Real.sin (h t) * (Real.cos (h t) - (2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t))) := by
        have hid : 2 * Real.sin (h t) * (Real.cos (h t) - (2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t))) =
            (2 * Real.sin (h t) - Real.cos (h t)) * Real.cos (h t) + (2 * x * Real.sin (h t) - Real.cos (h t)) ^ 2 := by ring
        rw [hid]
        have hsq := sq_nonneg (2 * x * Real.sin (h t) - Real.cos (h t))
        nlinarith only [hle, hch_nn, hsq]
      rcases eq_or_lt_of_le hsh_nn with hsh0 | hsh_pos
      · rw [← hsh0] at hle; have hch0 : Real.cos (h t) = 0 := le_antisymm (by linarith) hch_nn
        rw [← hsh0, hch0]; linarith
      · have hle_ch : 2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t) ≤ Real.cos (h t) := by
          nlinarith only [h1, hsh_pos]
        linarith [Real.cos_le_one (h t)]
    · -- `2 sin h < cos h` -> `2 x cos h - 2 x² sin h ≤ 2 (cos h - sin h) ≤ 1 + cos t`!
      have hle2 : 2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t) ≤ 2 * (Real.cos (h t) - Real.sin (h t)) := by
        have hid : 2 * (Real.cos (h t) - Real.sin (h t)) - (2 * x * Real.cos (h t) - 2 * x ^ 2 * Real.sin (h t)) =
            2 * (1 - x) * (Real.cos (h t) - (1 + x) * Real.sin (h t)) := by ring
        have hfac : 0 ≤ Real.cos (h t) - (1 + x) * Real.sin (h t) := by nlinarith only [hgt, hx1, hsh_nn]
        nlinarith only [hid, hx1, hfac]
      exact le_trans hle2 (two_cos_sub_sin_le_one_add_cos ht.1 (by linarith [ht.2]))
  have hres := nonneg_of_hasDerivAt_nonneg ht0_pos.le hf0 hdiff hnn
  dsimp [f, h] at hres; linarith

/-! ### 3. Proof of Theorem 5.2 (`thm_5_2_R_elim`) -/

private lemma thm_5_2_part1 (X : ℝ × ℝ) (R u : ℝ) (hX : InOtildeOne X) (hR : 1 < R) (hu : 0 ≤ u) :
    X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R := by
  have hX1 : 1 ≤ X.1 := hX
  set δ := u + X.2 with hδ_def
  rcases lt_or_ge δ 0 with hδneg | hδ0
  · linarith [distDiskExt_nonneg (θ := -u) hR hX, halfG1_pos hR, xiElim_nonpos hX1]
  · rcases le_or_gt X.1 (√2) with hsle | hsgt
    · -- Case 1: `1 ≤ s ≤ √2`
      unfold xiElim; rw [ite_eq_left_iff.mpr (fun h => absurd hsle h)]
      have hcal := ((lem_2_2_calibrations R hR X hX).1 u hu).1
      linarith
    · -- Case 2: `s > √2`
      unfold xiElim; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hsgt))]
      have hex := (lem_2_2_calibrations R hR X hX).2.1 u hu hδ0
      rw [hex]
      set s := X.1 with hs_def
      set α := alphaStar R 1 with hα_def
      set γ := gammaRad s with hγ_def
      have hs1 : 1 < s := lt_trans (by rw [Real.lt_sqrt zero_le_one]; norm_num) hsgt
      have hγ_gt : Real.pi / 4 < γ := by
        have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
        have hgam2 : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
        rw [hγ_def, ← hgam2]
        exact strictMonoOn_gammaRad sqrt2_mem_Ici_one hX1 hsgt
      have hγ_lt : γ < Real.pi / 2 := gammaRad_lt_half_pi hX1
      have hα_pos : 0 < α := alphaStar_pos hR
      have hα_lt : α < Real.pi / 2 := alphaStar_lt_half_pi hR
      split_ifs with hwrap
      · have hF := F1_nonneg hX1
        linarith [Real.pi_lt_d4]
      · push Not at hwrap
        set R1 := R1Val R with hR1_def
        set r1 := r1Val R with hr1_def
        have hR1_eq : R1 = 1 + r1 := R1Val_eq_one_add_r1Val hR
        have hr1_pos : 0 < r1 := r1Val_pos hR
        have hR1_pos : 0 < R1 := by linarith
        have hcos_α : Real.cos α = 1 / R1 := cos_alphaStar_eq_inv_R1 hR
        have hcos_γ : Real.cos γ = 1 / s := cos_gammaRad hX1
        -- Define radial distance function `d(t) = √(s² + R1² - 2 s R1 cos t)`
        let d : ℝ → ℝ := fun t => √(s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t)
        have hrad_nn : ∀ t : ℝ, 0 ≤ s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t := fun t => by
          have := sq_nonneg (s - R1)
          have hprod : 0 ≤ 2 * s * R1 := by positivity
          nlinarith only [this, Real.cos_le_one t, hprod]
        -- Interior bound: whenever `d t ≤ r1` and `0 ≤ t < α + γ`, `π/2 - 1 - γ ≤ -t + halfG1 R`!
        have hint : ∀ t : ℝ, 0 ≤ t → t < α + γ → d t ≤ r1 →
            Real.pi / 2 - 1 - γ ≤ -t + halfG1 R := by
          intro t ht0 htlt hdt
          have hsq : s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t ≤ r1 ^ 2 := by
            have := Real.sq_sqrt (hrad_nn t)
            have hnn := Real.sqrt_nonneg (s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t)
            dsimp [d] at hdt
            nlinarith only [this, hdt, hr1_pos, hnn]
          have hcos_ge : 1 / s + (s ^ 2 - 1) / (2 * s) * Real.cos α ≤ Real.cos t := by
            rw [hcos_α]
            have h1 : s ^ 2 + 1 + 2 * r1 ≤ 2 * s * R1 * Real.cos t := by nlinarith only [hsq, hR1_eq]
            have h2 : (1 / s + (s ^ 2 - 1) / (2 * s) * (1 / R1)) * (2 * s * R1) = s ^ 2 + 1 + 2 * r1 := by
              field_simp [show s ≠ 0 by linarith, show R1 ≠ 0 by linarith]; linarith
            have h2sR : 0 < 2 * s * R1 := by positivity
            nlinarith only [h1, h2, h2sR]
          have htarget := cos_gamma_sub_h_le hsgt hR
          set tStar := γ - (Real.pi / 2 - 1 - halfG1 R) with htStar_def
          have htStar_nn : 0 ≤ tStar := by linarith [halfG1_pos hR, Real.pi_lt_d4]
          have htStar_le : tStar ≤ Real.pi := by
            have hG_le : halfG1 R ≤ Real.pi / 2 := by
              have h1 := t1Star_pos hR; rw [t1Star_eq_alphaStar_sub_halfG1 hR] at h1; linarith
            linarith [hγ_lt, hG_le, Real.pi_gt_three]
          have ht_le : t ≤ tStar := by
            by_contra hgt; push Not at hgt
            have := Real.strictAntiOn_cos ⟨htStar_nn, htStar_le⟩ ⟨ht0, by linarith⟩ hgt
            linarith
          linarith
        -- Now handle `d δ ≤ r1` vs `r1 < d δ`!
        rcases le_or_gt (d δ) r1 with hle | hgt
        · rw [max_eq_left (by linarith)]
          have := hint δ hδ0 hwrap hle
          linarith
        · rw [max_eq_right (by linarith)]
          -- Exterior non-wrapping: show `π/2 - 1 - γ ≤ d δ - r1 - δ + halfG1 R = d δ - δ + α - tan α`!
          have hGr : halfG1 R - r1 = α - Real.tan α := by rw [halfG1_eq_alpha_form hR, ← hα_def]; ring
          suffices hH : Real.pi / 2 - 1 - γ ≤ d δ - δ + α - Real.tan α by linarith
          let H : ℝ → ℝ := fun t => d t - t + α - Real.tan α
          have hH_deriv : ∀ t : ℝ, 0 < d t →
              HasDerivAt H (s * R1 * Real.sin t / d t - 1) t := by
            intro t hdt
            have hpos : 0 < s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t := by
              by_contra hle0; push Not at hle0
              have : d t = 0 := Real.sqrt_eq_zero'.mpr hle0; linarith
            have h1 : HasDerivAt (fun x : ℝ => s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos x)
                (2 * s * R1 * Real.sin t) t := by
              have hc := (Real.hasDerivAt_cos t).const_mul (2 * s * R1)
              convert (hasDerivAt_const t (s ^ 2 + R1 ^ 2)).sub hc using 1; ring
            have h2 : HasDerivAt d (s * R1 * Real.sin t / d t) t := by
              have hsq := h1.sqrt (ne_of_gt hpos)
              convert hsq using 1; dsimp [d]; ring
            have h3 := ((h2.sub (hasDerivAt_id' t)).add (hasDerivAt_const t α)).sub (hasDerivAt_const t (Real.tan α))
            convert h3 using 1; ring
          -- Sign of `s² R1² sin² t - d(t)²`:
          have hsign_eq : ∀ t : ℝ, (s * R1 * Real.sin t) ^ 2 - (s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t) =
              -(s * R1) ^ 2 * (Real.cos t - Real.cos (α + γ)) * (Real.cos t - Real.cos (γ - α)) := by
            intro t
            have h1 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith only [Real.sin_sq_add_cos_sq t]
            have hca : Real.cos α ^ 2 = 1 / R1 ^ 2 := by rw [hcos_α]; ring
            have hcg : Real.cos γ ^ 2 = 1 / s ^ 2 := by rw [hcos_γ]; ring
            have hsa : Real.sin α ^ 2 = 1 - 1 / R1 ^ 2 := by linarith only [Real.sin_sq_add_cos_sq α, hca]
            have hsg : Real.sin γ ^ 2 = 1 - 1 / s ^ 2 := by linarith only [Real.sin_sq_add_cos_sq γ, hcg]
            rw [Real.cos_add, Real.cos_sub]
            have hprod : (Real.cos t - (Real.cos α * Real.cos γ - Real.sin α * Real.sin γ)) *
                (Real.cos t - (Real.cos γ * Real.cos α + Real.sin γ * Real.sin α)) =
                Real.cos t ^ 2 - 2 * Real.cos α * Real.cos γ * Real.cos t +
                Real.cos α ^ 2 * Real.cos γ ^ 2 - Real.sin α ^ 2 * Real.sin γ ^ 2 := by ring
            rw [mul_assoc (-(s * R1) ^ 2), hprod, hcos_α, hcos_γ, hsa, hsg]
            have hsne : s ≠ 0 := by linarith
            have hRne : R1 ≠ 0 := by linarith
            calc (s * R1 * Real.sin t) ^ 2 - (s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t)
                = s ^ 2 * R1 ^ 2 * (1 - Real.cos t ^ 2) - (s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos t) := by rw [← h1]; ring
              _ = -(s * R1) ^ 2 * (Real.cos t ^ 2 - 2 * (1 / R1) * (1 / s) * Real.cos t +
                    (1 / R1) ^ 2 * (1 / s) ^ 2 - (1 - 1 / R1 ^ 2) * (1 - 1 / s ^ 2)) := by field_simp; ring
          have hd_mono : ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 → t2 ≤ Real.pi → d t1 ≤ d t2 := fun t1 t2 h1 h12 h2 => by
            apply Real.sqrt_le_sqrt
            have hc := Real.strictAntiOn_cos.antitoneOn ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ h12
            have h2sR : 0 ≤ 2 * s * R1 := by positivity
            nlinarith only [hc, h2sR]
          set dm := |γ - α| with hdm_def
          have hdm_nn : 0 ≤ dm := abs_nonneg _
          have hdm_lt : dm < α + γ := by rw [hdm_def]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have hH_inc : ∀ a b : ℝ, dm ≤ a → a ≤ b → b ≤ δ → 0 < d a → H a ≤ H b := by
            intro a b ha hab hb hda
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            have hcont : ContinuousOn H (Set.Icc a b) := by
              unfold H d; fun_prop
            have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt H (s * R1 * Real.sin t / d t - 1) t := fun t ht =>
              hH_deriv t (lt_of_lt_of_le hda (hd_mono a t (by linarith) ht.1.le (by linarith [ht.2])))
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H _ hlt hcont hdiff
            have hdc : 0 < d c := lt_of_lt_of_le hda (hd_mono a c (by linarith) hc.1.le (by linarith [hc.2]))
            have hsin_c : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hc.1]) (by linarith [hc.2])
            have hcos1 : Real.cos (α + γ) < Real.cos c :=
              Real.strictAntiOn_cos ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hc.2])
            have hcos2 : Real.cos c < Real.cos (γ - α) := by
              rw [← Real.cos_abs (γ - α), ← hdm_def]
              exact Real.strictAntiOn_cos ⟨hdm_nn, by linarith⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ (by linarith [hc.1])
            have hsq_pos : 0 < (s * R1 * Real.sin c) ^ 2 - d c ^ 2 := by
              rw [show d c ^ 2 = s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos c from Real.sq_sqrt (hrad_nn c), hsign_eq c]
              have hp1 : 0 < Real.cos c - Real.cos (α + γ) := by linarith
              have hp2 : 0 < Real.cos (γ - α) - Real.cos c := by linarith
              have hp3 : 0 < (s * R1) ^ 2 := by positivity
              have hprod : 0 < (s * R1) ^ 2 * (Real.cos c - Real.cos (α + γ)) * (Real.cos (γ - α) - Real.cos c) := by positivity
              linarith
            have hder : 0 ≤ s * R1 * Real.sin c / d c - 1 := by
              rw [sub_nonneg, one_le_div hdc]
              have hsR : 0 ≤ s * R1 * Real.sin c := by positivity
              nlinarith only [hsq_pos, hdc, hsR]
            rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
            nlinarith only [hslope, hder, hlt]
          have hH_dec : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ dm → 0 < d a → H b ≤ H a := by
            intro a b ha hab hb hda
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            have hcont : ContinuousOn H (Set.Icc a b) := by unfold H d; fun_prop
            have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt H (s * R1 * Real.sin t / d t - 1) t := fun t ht =>
              hH_deriv t (lt_of_lt_of_le hda (hd_mono a t ha ht.1.le (by linarith [ht.2])))
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H _ hlt hcont hdiff
            have hdc : 0 < d c := lt_of_lt_of_le hda (hd_mono a c ha hc.1.le (by linarith [hc.2]))
            have hsin_c : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hc.1]) (by linarith [hc.2])
            have hcos1 : Real.cos (α + γ) < Real.cos c :=
              Real.strictAntiOn_cos ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hc.2])
            have hcos2 : Real.cos (γ - α) < Real.cos c := by
              rw [← Real.cos_abs (γ - α), ← hdm_def]
              exact Real.strictAntiOn_cos ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨hdm_nn, by linarith⟩ (by linarith [hc.2])
            have hsq_neg : (s * R1 * Real.sin c) ^ 2 - d c ^ 2 < 0 := by
              rw [show d c ^ 2 = s ^ 2 + R1 ^ 2 - 2 * s * R1 * Real.cos c from Real.sq_sqrt (hrad_nn c), hsign_eq c]
              have hp1 : 0 < Real.cos c - Real.cos (α + γ) := by linarith
              have hp2 : 0 < Real.cos c - Real.cos (γ - α) := by linarith
              have hp3 : 0 < (s * R1) ^ 2 := by positivity
              have hprod : 0 < (s * R1) ^ 2 * (Real.cos c - Real.cos (α + γ)) * (Real.cos c - Real.cos (γ - α)) := by positivity
              linarith
            have hder : s * R1 * Real.sin c / d c - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_one hdc]
              have hsR : 0 ≤ s * R1 * Real.sin c := by positivity
              nlinarith only [hsq_neg, hdc, hsR]
            rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
            nlinarith only [hslope, hder, hlt]
          -- Split on `d dm ≤ r1` vs `r1 < d dm`!
          rcases le_or_gt (d dm) r1 with hdm_le | hdm_gt
          · have hdm_lt_δ : dm < δ := by
              by_contra hle'; push Not at hle'
              have := hd_mono δ dm hδ0 hle' (by linarith); linarith
            have hd_cont : ContinuousOn d (Set.Icc dm δ) := by unfold d; fun_prop
            obtain ⟨δ0, hδ0_mem, hdδ0⟩ := intermediate_value_Icc hdm_lt_δ.le hd_cont ⟨hdm_le, hgt.le⟩
            have hH_le := hH_inc δ0 δ hδ0_mem.1 hδ0_mem.2 le_rfl (by rw [hdδ0]; exact hr1_pos)
            have hint0 := hint δ0 (by linarith [hδ0_mem.1]) (by linarith [hδ0_mem.2]) hdδ0.le
            dsimp [H] at hH_le; linarith
          · -- `r1 < d dm`: first compute `d dm = |tan γ - tan α|` and deduce `γ > α` and `tan γ - tan α > r1`!
            have hdm_val : d dm = |Real.tan γ - Real.tan α| := by
              dsimp [d]; rw [hdm_def, Real.cos_abs, Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
              have hcγ : Real.cos γ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ_lt⟩)
              have hcα : Real.cos α ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩)
              have hs_inv : s = 1 / Real.cos γ := by rw [hcos_γ, one_div_one_div]
              have hR_inv : R1 = 1 / Real.cos α := by rw [hcos_α, one_div_one_div]
              have hsq_eq : s ^ 2 + R1 ^ 2 - 2 * s * R1 * (Real.cos γ * Real.cos α + Real.sin γ * Real.sin α) =
                  (Real.sin γ / Real.cos γ - Real.sin α / Real.cos α) ^ 2 := by
                rw [hs_inv, hR_inv]
                have h1 := Real.sin_sq_add_cos_sq γ
                have h2 := Real.sin_sq_add_cos_sq α
                field_simp
                calc _ = (Real.cos α * Real.sin γ - Real.cos γ * Real.sin α) ^ 2 +
                      Real.cos α ^ 2 * (1 - Real.sin γ ^ 2 - Real.cos γ ^ 2) +
                      Real.cos γ ^ 2 * (1 - Real.sin α ^ 2 - Real.cos α ^ 2) := by ring
                  _ = (Real.cos α * Real.sin γ - Real.cos γ * Real.sin α) ^ 2 := by
                    rw [show 1 - Real.sin γ ^ 2 - Real.cos γ ^ 2 = 0 by linarith only [h1],
                        show 1 - Real.sin α ^ 2 - Real.cos α ^ 2 = 0 by linarith only [h2]]; ring
              rw [hsq_eq, Real.sqrt_sq_eq_abs]
            have htan_γ : 1 < Real.tan γ := by
              rw [← Real.tan_pi_div_four]
              exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], hγ_lt⟩ hγ_gt
            have htan_α_lt : Real.tan α < R1 := by
              rw [Real.tan_eq_sin_div_cos, show R1 = 1 / Real.cos α by rw [hcos_α, one_div_one_div]]
              have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
              have hsα : Real.sin α < 1 := by
                rw [← Real.sin_pi_div_two]
                exact Real.strictMonoOn_sin ⟨by linarith, hα_lt.le⟩ ⟨by linarith, le_rfl⟩ hα_lt
              exact div_lt_div_of_pos_right hsα hcα
            have hγ_gt_α : α < γ := by
              by_contra hle'; push Not at hle'
              have htan_le : Real.tan γ ≤ Real.tan α :=
                Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hγ_lt⟩
                  ⟨by linarith [Real.pi_pos], hα_lt⟩ hle'
              rw [hdm_val, abs_of_nonpos (by linarith)] at hdm_gt
              linarith
            have htan_diff : r1 < Real.tan γ - Real.tan α := by
              have htan_gt : Real.tan α < Real.tan γ :=
                Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hα_lt⟩ ⟨by linarith [Real.pi_pos], hγ_lt⟩ hγ_gt_α
              rw [hdm_val, abs_of_pos (by linarith)] at hdm_gt; exact hdm_gt
            have hH_dm : Real.pi / 2 - 1 - γ ≤ H dm := by
              dsimp [H]; rw [hdm_val, hdm_def, abs_of_pos (by linarith : 0 < γ - α)]
              have htan_gt : Real.tan α < Real.tan γ :=
                Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hα_lt⟩ ⟨by linarith [Real.pi_pos], hγ_lt⟩ hγ_gt_α
              rw [abs_of_pos (by linarith)]
              suffices hgoal : 0 ≤ Real.tan γ - 2 * Real.tan α + 2 * α + 1 - Real.pi / 2 by linarith
              rcases le_or_gt α (Real.pi / 4) with hαle | hαgt
              · have htan_sub : Real.tan α - α ≤ 1 - Real.pi / 4 := by
                  have h1 : Real.tan (Real.pi / 4) - Real.pi / 4 = 1 - Real.pi / 4 := by rw [Real.tan_pi_div_four]
                  rw [← h1]
                  rcases eq_or_lt_of_le hαle with heq | hlt
                  · rw [heq]
                  let g : ℝ → ℝ := fun x => Real.tan x - x
                  have hcont : ContinuousOn g (Set.Icc α (Real.pi / 4)) := fun x hx =>
                    ((Real.continuousAt_tan.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩))).sub
                      continuousAt_id).continuousWithinAt
                  have hdiff : ∀ x ∈ Set.Ioo α (Real.pi / 4), HasDerivAt g (1 / Real.cos x ^ 2 - 1) x := fun x hx =>
                    (Real.hasDerivAt_tan (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩))).sub (hasDerivAt_id' x)
                  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hdiff
                  have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1], by linarith [hc.2]⟩
                  have hder : 0 ≤ 1 / Real.cos c ^ 2 - 1 := by
                    rw [sub_nonneg, one_le_div (by positivity)]; nlinarith only [Real.cos_le_one c, hcc]
                  rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
                  dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
                linarith
              · -- `α > π/4`: `tan γ > tan α + r1 = tan α + 1/cos α - 1`, so `LHS > 1/cos α - tan α + 2 α - π/2 = cos α / (1 + sin α) + 2 α - π/2 > 0`!
                have hsec : r1 = 1 / Real.cos α - 1 := by
                  have h1 : R1 = 1 / Real.cos α := by rw [hcos_α, one_div_one_div]
                  linarith
                suffices hq : 0 ≤ 1 / Real.cos α - Real.tan α + 2 * α - Real.pi / 2 by linarith
                let q : ℝ → ℝ := fun x => Real.cos x / (1 + Real.sin x) + 2 * x - Real.pi / 2
                have hq_eq : 1 / Real.cos α - Real.tan α + 2 * α - Real.pi / 2 = q α := by
                  dsimp [q]; rw [Real.tan_eq_sin_div_cos]
                  have hcα : Real.cos α ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩)
                  have hsα : 1 + Real.sin α ≠ 0 := by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith [Real.pi_pos])]
                  have h1 : 1 / Real.cos α - Real.sin α / Real.cos α = Real.cos α / (1 + Real.sin α) := by
                    field_simp; linarith only [Real.sin_sq_add_cos_sq α]
                  linarith
                rw [hq_eq]
                have hq_pi4 : 0 ≤ q (Real.pi / 4) := by
                  dsimp [q]; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
                  have h2pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
                  have hden : 0 < 1 + √2 / 2 := by linarith
                  have hfrac : 0 < (√2 / 2) / (1 + √2 / 2) := div_pos (by linarith) hden
                  linarith
                have hcont : ContinuousOn q (Set.Icc (Real.pi / 4) α) := by
                  refine (((Real.continuous_cos.continuousOn.div (continuousOn_const.add Real.continuous_sin.continuousOn) ?_).add
                    (continuousOn_const.mul continuousOn_id)).sub continuousOn_const)
                  intro x hx
                  have hsx := Real.sin_nonneg_of_nonneg_of_le_pi (x := x) (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])
                  dsimp only [Pi.add_apply]; linarith
                have hdiff : ∀ x ∈ Set.Ioo (Real.pi / 4) α, HasDerivAt q (-1 / (1 + Real.sin x) + 2) x := by
                  intro x hx
                  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (x := x) (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])
                  have hden : 1 + Real.sin x ≠ 0 := by linarith
                  have hq1 := (Real.hasDerivAt_cos x).div ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_sin x) |>.congr_deriv (by ring)) hden
                  have hq2 := (hq1.add ((hasDerivAt_id' x).const_mul 2)).sub (hasDerivAt_const x (Real.pi / 2))
                  convert hq2 using 1
                  dsimp only [Pi.add_apply]
                  field_simp; linarith only [Real.sin_sq_add_cos_sq x]
                obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q _ hαgt hcont hdiff
                have hsc : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (x := c) (by linarith [hc.1, Real.pi_pos]) (by linarith [hc.2, Real.pi_pos])
                have hder : 0 ≤ -1 / (1 + Real.sin c) + 2 := by
                  have h1 : 1 / (1 + Real.sin c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                  have h2 : -1 / (1 + Real.sin c) = -(1 / (1 + Real.sin c)) := by ring
                  linarith
                rw [eq_div_iff (ne_of_gt (sub_pos.mpr hαgt))] at hslope
                nlinarith only [hslope, hder, hαgt, hq_pi4]
            rcases le_or_gt dm δ with hle' | hlt'
            · exact le_trans hH_dm (hH_inc dm δ le_rfl hle' le_rfl (lt_trans hr1_pos hdm_gt))
            · exact le_trans hH_dm (hH_dec δ dm hδ0 hlt'.le le_rfl (lt_trans hr1_pos hgt))

private lemma thm_5_2_part2 (X : ℝ × ℝ) (hX : InOtildeOne X) (hφ : X.2 ≤ deltaStar X.1) :
    let uStar := deltaStar X.1 - X.2
    0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1 := by
  have hX1 : 1 ≤ X.1 := hX
  set s := X.1 with hs_def
  set uStar := deltaStar s - X.2 with huStar_def
  refine ⟨by linarith, ?_⟩
  have hshift : distHalfPlaneExt (-uStar) X = distHalfPlaneExt 0 (s, deltaStar s) := by
    have := distHalfPlaneExt_shift (-uStar) uStar X
    simpa [huStar_def, show -uStar + uStar = 0 by ring, show X.2 + (deltaStar s - X.2) = deltaStar s by ring] using this.symm
  rw [hshift]
  rcases le_or_gt s (√2) with hsle | hsgt
  · have hgam_le : gammaRad s ≤ Real.pi / 4 := by
      have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
      have hgam2 : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
      rw [← hgam2]; exact monotoneOn_gammaRad hX1 sqrt2_mem_Ici_one hsle
    have hδs : deltaStar s = Real.pi / 2 - gammaRad s := max_eq_left (by linarith)
    have hxi : xiElim s = -F1 s := by unfold xiElim; exact ite_eq_left_iff.mpr (fun h => absurd hsle h)
    -- Witness `Q = (√2, π/4) ∈ InHalfPlaneExt 0`!
    set Q : ℝ × ℝ := (√2, Real.pi / 4)
    have hQ : InHalfPlaneExt 0 Q := by
      refine ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num, ?_, ?_⟩
      · dsimp [Q]; rw [sub_zero, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
      · dsimp [Q]; rw [sub_zero, Real.cos_pi_div_four]
        nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
    have hgamQ : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
    have hchord : |(Real.pi / 2 - gammaRad s) - Real.pi / 4| ≤ gammaRad s + gammaRad (√2) := by
      rw [hgamQ, show Real.pi / 2 - gammaRad s - Real.pi / 4 = Real.pi / 4 - gammaRad s by ring,
          abs_of_nonneg (by linarith)]
      linarith [gammaRad_nonneg s]
    have hdXQ : dExt (s, Real.pi / 2 - gammaRad s) Q = 1 - √(s ^ 2 - 1) := by
      rw [dExt_eq_norm_sub (X := (s, Real.pi / 2 - gammaRad s)) (Y := Q) hchord]
      have hP1 : projExt (s, Real.pi / 2 - gammaRad s) = ⟨√(s ^ 2 - 1), 1⟩ := by
        apply Complex.ext
        · rw [projExt_re, Real.cos_pi_div_two_sub, sin_gammaRad hX1]; field_simp [show s ≠ 0 by linarith]
        · rw [projExt_im, Real.sin_pi_div_two_sub, cos_gammaRad hX1]; field_simp [show s ≠ 0 by linarith]
      have hP2 : projExt Q = ⟨1, 1⟩ := by
        apply Complex.ext
        · rw [projExt_re]; dsimp [Q]; rw [Real.cos_pi_div_four]
          nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        · rw [projExt_im]; dsimp [Q]; rw [Real.sin_pi_div_four]
          nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      rw [hP1, hP2, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          sub_self, zero_mul, add_zero, show (√(s ^ 2 - 1) - 1) * (√(s ^ 2 - 1) - 1) = (1 - √(s ^ 2 - 1)) ^ 2 by ring]
      have hrt_le : √(s ^ 2 - 1) ≤ 1 := by
        rw [Real.sqrt_le_one]
        have hsq : s ^ 2 ≤ 2 := by nlinarith only [hsle, hX1, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith
      rw [Real.sqrt_sq (by linarith)]
    have hdist : distHalfPlaneExt 0 (s, Real.pi / 2 - gammaRad s) ≤ 1 - √(s ^ 2 - 1) := by
      linarith [distHalfPlaneExt_le_of_mem (θ := 0) (X := (s, Real.pi / 2 - gammaRad s)) hX1 hQ]
    rw [hδs, hxi]; rw [huStar_def, hδs]; unfold F1 gammaRad at *; linarith
  · have hgam_gt : Real.pi / 4 < gammaRad s := by
      have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
      have hgam2 : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
      rw [← hgam2]; exact strictMonoOn_gammaRad sqrt2_mem_Ici_one hX1 hsgt
    have hδs : deltaStar s = gammaRad s := max_eq_right (by linarith)
    have hxi : xiElim s = Real.pi / 2 - 1 - gammaRad s := by unfold xiElim; exact ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hsgt))
    have hX_in : InHalfPlaneExt 0 (s, gammaRad s) := by
      refine ⟨hX1, ?_, ?_⟩
      · rw [sub_zero, abs_of_nonneg (gammaRad_nonneg s)]; exact gammaRad_lt_half_pi hX1
      · rw [sub_zero, cos_gammaRad hX1]; field_simp [show s ≠ 0 by linarith]; exact le_rfl
    have hdist : distHalfPlaneExt 0 (s, gammaRad s) ≤ 0 := by
      simpa [dExt_self] using distHalfPlaneExt_le_of_mem (θ := 0) (X := (s, gammaRad s)) hX1 hX_in
    rw [hδs, hxi]; rw [huStar_def, hδs]; linarith

lemma LambdaStar_le_LambdaTilde {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    LambdaStar v ≤ LambdaTilde v := by
  have hbdd : BddBelow {L : ℝ | ∃ u : ℝ, 0 ≤ u ∧ L = Mfunc u v - u + Real.pi / 2 - 1} := by
    refine ⟨-(Real.pi / 2) - 1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hM : u + 1 - Real.pi / 2 ≤ Mfunc u v := by
      unfold Mfunc
      refine le_csInf (Mfunc_nonempty u v) ?_
      rintro _ ⟨X, hX, rfl⟩
      have htri := distHalfPlaneExt_triangle (θ := -u) (X := (1, 0)) (Y := X) le_rfl hX
      have hcal := distHalfPlaneExt_neg_cal (u := u) (X := (1, 0)) le_rfl
      rw [F1_one] at hcal
      linarith [distHalfPlaneExt_nonneg (θ := v) hX]
    linarith [Real.pi_pos]
  have hle : LambdaStar v ≤ Mfunc (Real.pi / 2) v - Real.pi / 2 + Real.pi / 2 - 1 :=
    csInf_le hbdd ⟨Real.pi / 2, by positivity, rfl⟩
  rw [lem_B_2_M_half_pi v hv0 hvpi] at hle
  linarith

/-- **Theorem 5.2 (`thm_5_2_R_elim`):** 100% unconditional. -/
theorem thm_5_2_R_elim :
    (∀ (X : ℝ × ℝ) (R u : ℝ), InOtildeOne X → 1 < R → 0 ≤ u →
      X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R) ∧
    (∀ (X : ℝ × ℝ), InOtildeOne X → X.2 ≤ deltaStar X.1 →
      let uStar := deltaStar X.1 - X.2
      0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1) ∧
    (∀ (R u v : ℝ), 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      LambdaStar v ≤ Lend u v R - u + halfG1 R) := by
  refine ⟨thm_5_2_part1, thm_5_2_part2, ?_⟩
  intro R u v hR hu hv0 hvpi
  rcases le_or_gt (Real.pi / 2) v with hv_ge | hv_lt
  · have hOut : ¬TrapezoidB R u v := by
      intro hB
      have h1 : alphaStar R 1 - u < 1 := by linarith [hB.1, halfG1_gt_alphaStar_sub_one hR]
      linarith [hB.2.2.2, Real.pi_gt_three]
    have hB3 := thm_B_3_outside_B R u v hR hu hv0 hvpi hOut
    linarith [LambdaStar_le_LambdaTilde hv0 hvpi]
  · have hLS_le1 : LambdaStar v ≤ 1 := by
      have h1 := LambdaStar_le_LambdaTilde hv0 hvpi
      have hLT_le1 : LambdaTilde v ≤ 1 := by
        unfold LambdaTilde
        split_ifs with h1 h2
        · have hs : 2 * Real.sin v ≤ 1 := by
            have := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
            rw [Real.sin_pi_div_six] at this; linarith
          have hcv : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hv_lt.le⟩
          have h1c : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
          nlinarith only [hs, hcv, h1c]
        · have hcv : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hv_lt.le⟩
          linarith
        · linarith
      linarith
    have hLS_bdd : BddBelow {L : ℝ | ∃ u' : ℝ, 0 ≤ u' ∧ L = Mfunc u' v - u' + Real.pi / 2 - 1} := by
      refine ⟨-(Real.pi / 2) - 1, ?_⟩
      rintro _ ⟨u', hu', rfl⟩
      have hM : u' + 1 - Real.pi / 2 ≤ Mfunc u' v := by
        unfold Mfunc
        refine le_csInf (Mfunc_nonempty u' v) ?_
        rintro _ ⟨X, hX, rfl⟩
        have htri := distHalfPlaneExt_triangle (θ := -u') (X := (1, 0)) (Y := X) le_rfl hX
        have hcal := distHalfPlaneExt_neg_cal (u := u') (X := (1, 0)) le_rfl
        rw [F1_one] at hcal
        linarith [distHalfPlaneExt_nonneg (θ := v) hX]
      linarith [Real.pi_pos]
    suffices hinf : LambdaStar v + u - halfG1 R ≤ Lend u v R by linarith
    unfold Lend
    refine le_csInf (Lend_nonempty u v R) ?_
    rintro _ ⟨X, hX, rfl⟩
    have hX1 : 1 ≤ X.1 := hX
    rcases le_or_gt X.2 (deltaStar X.1) with hle | hgt
    · have hp1 := thm_5_2_part1 X R u hX hR hu
      obtain ⟨huStar0, huStar_le⟩ := thm_5_2_part2 X hX hle
      set uStar := deltaStar X.1 - X.2
      have hM := Mfunc_le_of_witness (u := uStar) (v := v) hX
      have hLS : LambdaStar v ≤ Mfunc uStar v - uStar + Real.pi / 2 - 1 :=
        csInf_le hLS_bdd ⟨uStar, huStar0, rfl⟩
      linarith
    · -- `X.2 > deltaStar X.1 ≥ max(γ(X.1), π/4)`
      have hgam_lt : gammaRad X.1 < X.2 := lt_of_le_of_lt (le_max_right _ _) hgt
      have hpi4_lt : Real.pi / 4 < X.2 := by
        have : Real.pi / 4 ≤ deltaStar X.1 := by
          unfold deltaStar
          rcases le_total (gammaRad X.1) (Real.pi / 4) with h | h
          · exact le_trans (by linarith) (le_max_left _ _)
          · exact le_trans h (le_max_right _ _)
        linarith
      have hd0 : X.2 + F1 X.1 = dExt (1, 0) X := by
        have hgt' : gammaRad 1 + gammaRad X.1 < |0 - X.2| := by
          rw [gammaRad_one, zero_add, zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]; linarith
        rw [dExt_eq_wrap (X := (1, 0)) (Y := X) hgt', zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos]), F1_one, add_zero]
      have hF_xi : 0 ≤ F1 X.1 + xiElim X.1 := by
        unfold xiElim
        split_ifs with h
        · linarith
        · push Not at h
          set γ := gammaRad X.1
          have hγ_gt : Real.pi / 4 < γ := by
            have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
            have hgam2 : gammaRad (√2) = Real.pi / 4 := by rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
            rw [← hgam2]; exact strictMonoOn_gammaRad sqrt2_mem_Ici_one hX1 h
          have hγ_lt : γ < Real.pi / 2 := gammaRad_lt_half_pi hX1
          have htan_eq : √(X.1 ^ 2 - 1) = Real.tan γ := (tan_gammaRad hX1).symm
          have hF1_eq : F1 X.1 = Real.tan γ - γ := by unfold F1; rw [htan_eq]; rfl
          have hrew : F1 X.1 + (Real.pi / 2 - 1 - γ) = Real.tan γ - 2 * γ + Real.pi / 2 - 1 := by
            rw [hF1_eq]; ring
          rw [hrew]
          let g : ℝ → ℝ := fun t => Real.tan t - 2 * t + Real.pi / 2 - 1
          have hg0 : g (Real.pi / 4) = 0 := by dsimp [g]; rw [Real.tan_pi_div_four]; ring
          have hcont : ContinuousOn g (Set.Icc (Real.pi / 4) γ) := fun t ht =>
            (((Real.continuousAt_tan.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩))).sub
              (continuousAt_const.mul continuousAt_id)).add continuousAt_const |>.sub continuousAt_const).continuousWithinAt
          have hdiff : ∀ t ∈ Set.Ioo (Real.pi / 4) γ, HasDerivAt g (1 / Real.cos t ^ 2 - 2) t := fun t ht => by
            have h1 := ((Real.hasDerivAt_tan (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩))).sub
              ((hasDerivAt_id' t).const_mul 2)).add (hasDerivAt_const t (Real.pi / 2)) |>.sub (hasDerivAt_const t 1)
            convert h1 using 1; ring
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hγ_gt hcont hdiff
          have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2]⟩
          have hcos_le : Real.cos c ≤ √2 / 2 := by
            rw [← Real.cos_pi_div_four]
            exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_pos]⟩ hc.1.le
          have hder : 0 ≤ 1 / Real.cos c ^ 2 - 2 := by
            rw [sub_nonneg, le_div_iff₀ (by positivity)]
            nlinarith only [hcos_le, hcc, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hγ_gt))] at hslope
          dsimp [g] at hslope hg0; nlinarith only [hslope, hg0, hder, hγ_gt]
      have hp1 := thm_5_2_part1 X R u hX hR hu
      have hHv := distHalfPlaneExt_nonneg (θ := v) hX
      linarith [Real.pi_gt_three]

end MPSHorseshoe.Proofs
end
