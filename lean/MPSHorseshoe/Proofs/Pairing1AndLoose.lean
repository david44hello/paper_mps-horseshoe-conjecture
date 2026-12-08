/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.ExternalInputs
public import MPSHorseshoe.Proofs.MiddleSingle

/-!
# Pairing 1 Calibration, Pairing 3 Elimination, and Global `Λ_loose` Bounds

Establishes:
- **Lemma B.7 (`lem_B_7_pairing3`)**: Crossing Pairing-3 elimination from `PlanarJordanTopology`;
- **Theorem 5.5 Part 1 (`thm_5_5_pairing1`)**: Polar-angle calibration `LambdaTilde α + LambdaTilde β ≤ pairing1Len Δ α β Y X - Δ`
  (hence `c064 α + c064 β ≤ pairing1Len Δ α β Y X - Δ`, 100% unconditional);
- **Lemma 5.6 (`lem_5_6_lambda_loose`)**: Global non-negative and uniform strict `Λ_loose` bounds for
  single-attachment, Pairing 1, Pairing 2 (100% unconditional), and Pairing 3 (given `PlanarJordanTopology`).
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Lemma B.7 (`lem_B_7_pairing3`) and Pairing-1 Polar-Angle Calibration -/

/-- **Lemma B.7 (`lem_B_7_pairing3`):** crossing Pairing-3 elimination from `PlanarJordanTopology`. -/
theorem lem_B_7_pairing3
    (hJor : PlanarJordanTopology)
    (Δ α β L : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hP3 : ∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L) :
    (∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
    (∃ U V : ℝ × ℝ, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) :=
  hJor.pairing3_elimination Δ α β L hΔ hα0 hαpi hβ0 hβpi hP3

/-- Polar-angle calibration for Pairing 1: for all `u ∈ [0, π]` and `X ∈ Ω̃_1`,
    `LambdaTilde u ≤ dExt (1, 0) X + X.2 + distHalfPlaneExt u X`. -/
lemma J_pol_ge_LambdaTilde {u : ℝ} {X : ℝ × ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) (hX : InOtildeOne X) :
    LambdaTilde u ≤ dExt (1, 0) X + X.2 + distHalfPlaneExt u X := by
  have hX1 : 1 ≤ X.1 := hX
  rcases le_or_gt 0 X.2 with hφ0 | hφneg
  · have h1 := LambdaTilde_le_distHalfPlaneExt_base hu0 hupi
    have htri := distHalfPlaneExt_triangle (θ := u) (X := (1, 0)) (Y := X) le_rfl hX
    linarith
  · rcases le_or_gt (Real.pi / 2) u with huge | hult
    · have hd0 : -X.2 ≤ dExt (1, 0) X := by
        have h := abs_angle_sub_le_dExt (X := (1, 0)) (Y := X) le_rfl hX
        dsimp only at h; rw [sub_zero, abs_of_neg hφneg] at h; exact h
      have hLT : LambdaTilde u = 1 + (u - Real.pi / 2) := by
        unfold LambdaTilde; split_ifs with h1 h2
        · linarith [Real.pi_pos]
        · have : u = Real.pi / 2 := le_antisymm h2 huge
          rw [this, Real.cos_pi_div_two]; ring
        · ring
      have hHv := distHalfPlaneExt_neg_angle_ge (X := X) (η := u - Real.pi / 2) hX hφneg.le (by linarith) (by linarith)
      rw [show Real.pi / 2 + (u - Real.pi / 2) = u by ring] at hHv
      linarith
    · rcases lt_or_ge X.2 (-gammaRad X.1) with hlt_gam | hge_gam
      · have hd0 : -X.2 ≤ dExt (1, 0) X := by
          have h := abs_angle_sub_le_dExt (X := (1, 0)) (Y := X) le_rfl hX
          dsimp only at h; rw [sub_zero, abs_of_neg hφneg] at h; exact h
        have hHv := LambdaTilde_le_distHalfPlaneExt_of_lt_neg_gamma hX hlt_gam hu0 hupi
        linarith
      · -- `-γ(X.1) ≤ X.2 < 0` and `0 ≤ u < π/2`: `X.1 sin X.2 ≤ X.2` + `linear_dual_cs_bound`!
        have hXsin_le : X.1 * Real.sin X.2 ≤ X.2 := by
          set β := -X.2 with hβ_def
          have hβ0 : 0 < β := by linarith
          have hβle : β ≤ gammaRad X.1 := by linarith
          have hβlt : β < Real.pi / 2 := lt_of_le_of_lt hβle (gammaRad_lt_half_pi hX1)
          have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβlt⟩
          have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0.le (by linarith [Real.pi_pos])
          have hcos_ge : 1 / X.1 ≤ Real.cos β := by
            rw [← cos_gammaRad hX1]
            exact Real.strictAntiOn_cos.antitoneOn ⟨hβ0.le, by linarith [Real.pi_pos]⟩
              ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩ hβle
          have hXcos : 1 ≤ X.1 * Real.cos β := by
            have := mul_le_mul_of_nonneg_left hcos_ge (by linarith : 0 ≤ X.1)
            rwa [mul_one_div_cancel (by linarith : X.1 ≠ 0)] at this
          have htan : β ≤ Real.tan β := by
            have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.tan t - t)
              (f' := fun t => 1 / Real.cos t ^ 2 - 1) hβ0.le (by simp)
              (fun t ht => (Real.hasDerivAt_tan (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩))).sub (hasDerivAt_id' t))
              (fun t ht => by
                have hc' : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
                rw [sub_nonneg, one_le_div (by positivity)]
                nlinarith only [Real.cos_le_one t, hc'])
            linarith
          have hXsin : β ≤ X.1 * Real.sin β := by
            have h1 : Real.tan β ≤ X.1 * Real.sin β := by
              rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcβ]
              nlinarith only [hXcos, hsβ]
            linarith
          rw [show X.2 = -β by linarith, Real.sin_neg]; linarith
        set mu := min 1 (2 * Real.sin u) with hmu_def
        have hsinu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 hupi
        have hmu0 : 0 ≤ mu := le_min zero_le_one (by linarith)
        have hmu1 : mu ≤ 1 := min_le_left _ _
        have hnorm : 1 ^ 2 + mu ^ 2 + 2 * 1 * mu * Real.cos (Real.pi / 2 + u) ≤ 1 := by
          rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
          nlinarith only [hmu0, min_le_right (1 : ℝ) (2 * Real.sin u)]
        have hcs := linear_dual_cs_bound (α := Real.pi / 2) (β := u) hX hnorm
        rw [Real.cos_pi_div_two, sub_zero, one_mul, one_mul, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at hcs
        have hHv_lin := distHalfPlaneExt_ge_linear (θ := u) hX
        have hHv_nn := distHalfPlaneExt_nonneg (θ := u) hX
        have hmul : mu * (1 - X.1 * Real.cos (X.2 - u)) ≤ distHalfPlaneExt u X := by
          nlinarith only [hmu0, hmu1, hHv_lin, hHv_nn]
        have hEq : mu * (1 - Real.cos u) = LambdaTilde u := by
          unfold LambdaTilde; split_ifs with h1 h2
          · have hs : 2 * Real.sin u ≤ 1 := by
              have := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
              rw [Real.sin_pi_div_six] at this; linarith
            rw [hmu_def, min_eq_right hs]
          · push Not at h1
            have hs : 1 ≤ 2 * Real.sin u := by
              have := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1.le
              rw [Real.sin_pi_div_six] at this; linarith
            rw [hmu_def, min_eq_left hs, one_mul]
          · linarith
        linarith

/-- Pairing 1 bound in `LambdaTilde` (stronger than `c064` and used by both Theorem 5.5 and Lemma 5.6). -/
lemma pairing1_ge_LambdaTilde {Δ α β : ℝ} {Y X : ℝ × ℝ}
    (_hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hY : InOtildeOne Y) (hX : InOtildeOne X) :
    LambdaTilde α + LambdaTilde β ≤ pairing1Len Δ α β Y X - Δ := by
  have hbridge : X.2 - Y.2 ≤ dExt Y X := by
    have h := abs_angle_sub_le_dExt hY hX
    exact (abs_le.mp h).2
  have hleft : LambdaTilde α ≤ dExt (1, 0) Y - Y.2 + distHalfPlaneExt (-α) Y := by
    have h := J_pol_ge_LambdaTilde hα0 hαpi (X := (Y.1, -Y.2)) hY
    have h1 : dExt (1, 0) (Y.1, -Y.2) = dExt (1, 0) Y := by simpa using dExt_neg (1, 0) Y
    have h2 : distHalfPlaneExt α (Y.1, -Y.2) = distHalfPlaneExt (-α) Y := by
      simpa using distHalfPlaneExt_neg (-α) Y
    rw [h1, h2] at h; dsimp only at h; linarith
  have hright : LambdaTilde β ≤ dExt (1, Δ) X + (X.2 - Δ) + distHalfPlaneExt (Δ + β) X := by
    have h := J_pol_ge_LambdaTilde hβ0 hβpi (X := (X.1, X.2 - Δ)) hX
    have h1 : dExt (1, 0) (X.1, X.2 - Δ) = dExt (1, Δ) X := by
      have := dExt_shift (1, 0) (X.1, X.2 - Δ) Δ
      simpa [zero_add, sub_add_cancel] using this.symm
    have h2 : distHalfPlaneExt β (X.1, X.2 - Δ) = distHalfPlaneExt (Δ + β) X := by
      have := distHalfPlaneExt_shift β Δ (X.1, X.2 - Δ)
      simpa [add_comm β Δ, sub_add_cancel] using this.symm
    rw [h1, h2] at h; dsimp only at h; linarith
  unfold pairing1Len; linarith

lemma thm_5_5_pairing1 {Δ α β : ℝ} {Y X : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hY : InOtildeOne Y) (hX : InOtildeOne X) :
    c064 α + c064 β ≤ pairing1Len Δ α β Y X - Δ := by
  linarith [pairing1_ge_LambdaTilde hΔ hα0 hαpi hβ0 hβpi hY hX,
    lem_B_1_M_dual.2 α hα0, lem_B_1_M_dual.2 β hβ0]

/-! ### 2. Properties of `phiHalf`, `LambdaLoose`, and `etaMid` -/

private lemma arctan2_bounds : (1107 / 1000 : ℝ) < Real.arctan 2 ∧ Real.arctan 2 < (1108 / 1000 : ℝ) := by
  have hlo : Real.tan (1107 / 1000 : ℝ) < 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hs := sin_le_poly9 (x := (1107 / 1000 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (1107 / 1000 : ℝ)) (by norm_num)
    norm_num at hs hc
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hhi : 2 < Real.tan (1108 / 1000 : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    have hs := poly7_le_sin (x := (1108 / 1000 : ℝ)) (by norm_num)
    have hc := cos_le_poly8 (x := (1108 / 1000 : ℝ)) (by norm_num)
    have hc0 : 0 < Real.cos (1108 / 1000 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    norm_num at hs hc
    rw [lt_div_iff₀ hc0]; linarith
  constructor
  · rw [show (1107 / 1000 : ℝ) = Real.arctan (Real.tan (1107 / 1000)) from
      (Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
    exact Real.arctan_strictMono hlo
  · rw [show (1108 / 1000 : ℝ) = Real.arctan (Real.tan (1108 / 1000)) from
      (Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
    exact Real.arctan_strictMono hhi

private lemma uSw_bounds : (253 / 100 : ℝ) < uSw ∧ uSw < (254 / 100 : ℝ) := by
  unfold uSw
  have ha_lo : (606 / 1000 : ℝ) < Real.arcsin (Real.pi / 2 - 1) := by
    rw [show (606 / 1000 : ℝ) = Real.arcsin (Real.sin (606 / 1000)) from
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
    have hs := sin_le_poly5 (x := (606 / 1000 : ℝ)) (by norm_num); norm_num at hs
    exact Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (606 / 1000)]) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4])
  have ha_hi : Real.arcsin (Real.pi / 2 - 1) < 61 / 100 := by
    rw [show (61 / 100 : ℝ) = Real.arcsin (Real.sin (61 / 100)) from
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
    have hs := sub_cube_le_sin (x := (61 / 100 : ℝ)) (by norm_num); norm_num at hs
    exact Real.arcsin_lt_arcsin (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4]) (Real.sin_le_one _)
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

private lemma phiHalf_at_arctan2 :
    (1 / 2 : ℝ) * (Real.tan (Real.arctan 2) - Real.arctan 2) =
      1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (Real.arctan 2)) := by
  rw [Real.tan_arctan, Real.cos_arctan]
  have h1 : 2 * (1 / √(1 + 2 ^ 2)) = Real.sin (Real.arctan 2) := by
    rw [Real.sin_arctan]; ring
  rw [h1, Real.arcsin_sin (by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos])
    (Real.arctan_lt_pi_div_two 2).le]
  ring

private lemma phiHalf_eq_inf_ge {u s : ℝ} (hu : 0 ≤ u) (hs : 1 ≤ s) :
    phiHalf u ≤ (1 / 2 : ℝ) * F1 s + distHalfPlaneExt u (s, 0) := by
  rcases le_or_gt (Real.pi / 2) u with huge | hult
  · have hph : phiHalf u = u + 1 - Real.pi / 2 := by
      unfold phiHalf; split_ifs with h1 h2
      · linarith [arctan2_bounds.2, Real.pi_gt_d4]
      · have : u = Real.pi / 2 := le_antisymm h2 huge
        rw [this, Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
      · rfl
    rw [hph]
    have hF := F1_nonneg hs
    rcases le_or_gt u Real.pi with hupi | hugt
    · have h := (distHalfPlaneExt_real_axis_ge hs (η := u - Real.pi / 2) (by linarith) (by linarith)).1
      rw [show Real.pi / 2 + (u - Real.pi / 2) = u by ring] at h; linarith
    · have hneg : distHalfPlaneExt u (s, 0) = distHalfPlaneExt (-u) (s, 0) := by
        simpa using (distHalfPlaneExt_neg u (s, 0)).symm
      rw [hneg]
      linarith [distHalfPlaneExt_neg_ge_of_ge_pi (α := u) (X := (s, 0)) hugt.le hs le_rfl]
  · -- `0 ≤ u < π/2`: prove `phiHalf u ≤ (1/2) F1 s + max 0 (1 - s cos u)`!
    have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hult⟩
    have hlin := distHalfPlaneExt_ge_linear (θ := u) (X := (s, 0)) hs
    rw [zero_sub, Real.cos_neg] at hlin
    have hnn := distHalfPlaneExt_nonneg (θ := u) (X := (s, 0)) hs
    set sMax := 1 / Real.cos u with hsMax_def
    have hsMax_ge1 : 1 ≤ sMax := (one_le_div hcu).mpr (Real.cos_le_one u)
    have hF_sMax : F1 sMax = Real.tan u - u := by
      unfold F1
      have h1 : 1 / sMax = Real.cos u := by rw [hsMax_def, one_div_one_div]
      have h2 : sMax ^ 2 - 1 = Real.tan u ^ 2 := by
        rw [hsMax_def, Real.tan_eq_sin_div_cos]
        field_simp [ne_of_gt hcu]; linarith only [Real.sin_sq_add_cos_sq u]
      have ht0 : 0 ≤ Real.tan u := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu hult.le
      rw [h1, h2, Real.sqrt_sq ht0, Real.arccos_cos hu (by linarith [Real.pi_pos])]
    let h : ℝ → ℝ := fun x => (1 / 2 : ℝ) * F1 x + 1 - x * Real.cos u
    have hh_sMax : h sMax = (1 / 2 : ℝ) * (Real.tan u - u) := by
      dsimp [h]; rw [hF_sMax, hsMax_def, one_div_mul_cancel (ne_of_gt hcu)]; ring
    have hh_deriv : ∀ x : ℝ, 1 < x → HasDerivAt h ((1 / 2 : ℝ) * (√(x ^ 2 - 1) / x) - Real.cos u) x := fun x hx => by
      have h1 := ((hasDerivAt_F1 hx).const_mul (1 / 2 : ℝ)).add_const 1
      have h2 : HasDerivAt (fun t : ℝ => t * Real.cos u) (Real.cos u) x := by
        simpa using (hasDerivAt_id' x).mul_const (Real.cos u)
      exact h1.sub h2
    have hcont_h : ContinuousOn h (Set.Ici 1) :=
      ((continuousOn_const.mul continuousOn_F1).add continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
    -- Helper: `phiHalf u ≤ h x` for all `x ∈ [1, sMax]`!
    have hh_ge : ∀ x : ℝ, 1 ≤ x → x ≤ sMax → phiHalf u ≤ h x := by
      intro x hx1 hxM
      rcases le_or_gt u (Real.arctan 2) with hu1 | hu1
      · have hph : phiHalf u = (1 / 2 : ℝ) * (Real.tan u - u) := by
          unfold phiHalf; exact ite_eq_left_iff.mpr (fun h' => absurd hu1 h')
        rw [hph, ← hh_sMax]
        rcases eq_or_lt_of_le hxM with rfl | hlt
        · exact le_rfl
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hlt
          (hcont_h.mono (fun y hy => le_trans hx1 hy.1))
          (fun y hy => hh_deriv y (lt_of_le_of_lt hx1 hy.1))
        have hc1 : 1 < c := lt_of_le_of_lt hx1 hc.1
        have hsin_le : √(c ^ 2 - 1) / c ≤ Real.sin u := by
          rw [← sin_gammaRad hc1.le]
          have hgam_le : gammaRad c ≤ u := by
            have h1 : gammaRad sMax = u := by
              unfold gammaRad; rw [hsMax_def, one_div_one_div, Real.arccos_cos hu (by linarith [Real.pi_pos])]
            rw [← h1]; exact monotoneOn_gammaRad hc1.le hsMax_ge1 hc.2.le
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
            ⟨by linarith [Real.pi_pos], hult.le⟩ hgam_le
        have htan_le : Real.tan u ≤ 2 := by
          rw [← Real.tan_arctan 2]
          exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hult⟩
            ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩ hu1
        have hsin_le2 : Real.sin u ≤ 2 * Real.cos u := by
          rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcu] at htan_le; exact htan_le
        have hder : (1 / 2 : ℝ) * (√(c ^ 2 - 1) / c) - Real.cos u ≤ 0 := by linarith
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
        nlinarith only [hslope, hder, hlt]
      · -- `arctan 2 < u < π/2`: unique minimizer `sStar = 1 / √(1 - 4 cos² u) ∈ (1, sMax)`!
        have hph : phiHalf u = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos u) := by
          unfold phiHalf
          rw [ite_eq_right_iff.mpr (fun h' => by linarith), ite_eq_left_iff.mpr (fun h' => absurd hult.le h')]
        have htan_gt : 2 < Real.tan u := by
          rw [← Real.tan_arctan 2]
          exact Real.strictMonoOn_tan
            ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩
            ⟨by linarith [Real.pi_pos], hult⟩ hu1
        have h2cos_lt : 2 * Real.cos u < 1 := by
          rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcu] at htan_gt
          have hsq : 4 * Real.cos u ^ 2 < Real.sin u ^ 2 := by nlinarith only [htan_gt, hcu]
          have h1 := Real.sin_sq_add_cos_sq u
          nlinarith only [hsq, h1, hcu]
        have hrad_pos : 0 < 1 - 4 * Real.cos u ^ 2 := by nlinarith only [h2cos_lt, hcu]
        set sStar := 1 / √(1 - 4 * Real.cos u ^ 2) with hsStar_def
        have hsStar_gt1 : 1 < sStar := by
          rw [hsStar_def, one_lt_div (Real.sqrt_pos.mpr hrad_pos), Real.sqrt_lt' zero_lt_one]
          nlinarith only [hcu]
        have hsStar_sq : sStar ^ 2 - 1 = 4 * Real.cos u ^ 2 / (1 - 4 * Real.cos u ^ 2) := by
          rw [hsStar_def, div_pow, one_pow, Real.sq_sqrt hrad_pos.le]
          field_simp [ne_of_gt hrad_pos]; ring
        have hrt_sStar : √(sStar ^ 2 - 1) = 2 * Real.cos u * sStar := by
          rw [hsStar_sq, Real.sqrt_div (by positivity), show 4 * Real.cos u ^ 2 = (2 * Real.cos u) ^ 2 by ring,
              Real.sqrt_sq (by linarith), hsStar_def]; ring
        have hratio_sStar : √(sStar ^ 2 - 1) / sStar = 2 * Real.cos u := by
          rw [hrt_sStar]; field_simp [show sStar ≠ 0 by linarith]
        have hh_sStar : h sStar = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos u) := by
          dsimp [h]; unfold F1
          have harc_eq : Real.arccos (1 / sStar) = Real.arcsin (2 * Real.cos u) := by
            set α0 := Real.arcsin (2 * Real.cos u)
            have hα0_nn : 0 ≤ α0 := Real.arcsin_nonneg.mpr (by linarith)
            have hα0_le : α0 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
            have hcos_α0 : Real.cos α0 = 1 / sStar := by
              rw [Real.cos_arcsin, hsStar_def, one_div_one_div]; congr 1; ring
            rw [← hcos_α0, Real.arccos_cos hα0_nn (by linarith [Real.pi_pos])]
          rw [hrt_sStar, harc_eq]; ring
        rw [hph, ← hh_sStar]
        rcases lt_trichotomy x sStar with hlt | rfl | hgt
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hlt
            (hcont_h.mono (fun y hy => le_trans hx1 hy.1))
            (fun y hy => hh_deriv y (lt_of_le_of_lt hx1 hy.1))
          have hder : (1 / 2 : ℝ) * (√(c ^ 2 - 1) / c) - Real.cos u ≤ 0 := by
            have hc1 : 1 < c := lt_of_le_of_lt hx1 hc.1
            have hmono : √(c ^ 2 - 1) / c ≤ √(sStar ^ 2 - 1) / sStar := by
              rw [← sin_gammaRad hc1.le, ← sin_gammaRad hsStar_gt1.le]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
                ⟨by linarith [gammaRad_nonneg sStar, Real.pi_pos], (gammaRad_lt_half_pi hsStar_gt1.le).le⟩
                (monotoneOn_gammaRad hc1.le hsStar_gt1.le hc.2.le)
            linarith
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
          nlinarith only [hslope, hder, hlt]
        · exact le_rfl
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hgt
            (hcont_h.mono (fun y hy => le_trans hsStar_gt1.le hy.1))
            (fun y hy => hh_deriv y (lt_of_le_of_lt hsStar_gt1.le hy.1))
          have hder : 0 ≤ (1 / 2 : ℝ) * (√(c ^ 2 - 1) / c) - Real.cos u := by
            have hc1 : 1 < c := lt_trans hsStar_gt1 hc.1
            have hmono : √(sStar ^ 2 - 1) / sStar ≤ √(c ^ 2 - 1) / c := by
              rw [← sin_gammaRad hc1.le, ← sin_gammaRad hsStar_gt1.le]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [gammaRad_nonneg sStar, Real.pi_pos], (gammaRad_lt_half_pi hsStar_gt1.le).le⟩
                ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
                (monotoneOn_gammaRad hsStar_gt1.le hc1.le hc.1.le)
            linarith
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
          nlinarith only [hslope, hder, hgt]
    rcases le_or_gt s sMax with hsle | hsgt
    · have h1 := hh_ge s hs hsle
      dsimp [h] at h1; linarith
    · have h1 := hh_ge sMax hsMax_ge1 le_rfl
      have hF_mono : F1 sMax ≤ F1 s := monotoneOn_F1 hsMax_ge1 hs hsgt.le
      dsimp [h] at h1; rw [hsMax_def, one_div_mul_cancel (ne_of_gt hcu)] at h1
      linarith

private lemma phiHalf_deriv_seg1 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.arctan 2) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (Real.tan t - t)) ((1 / 2 : ℝ) * Real.tan x ^ 2) x := by
  have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hx (Real.arctan_lt_pi_div_two 2)⟩)
  convert ((Real.hasDerivAt_tan hcx).sub (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ) using 1
  rw [Real.tan_eq_sin_div_cos]; field_simp; linarith only [Real.sin_sq_add_cos_sq x]

private lemma phiHalf_deriv_seg2 {x : ℝ} (hx1 : Real.arctan 2 < x) (hx2 : x < Real.pi / 2) :
    HasDerivAt (fun t : ℝ => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos t))
      (Real.sin x / √(1 - 4 * Real.cos x ^ 2)) x := by
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [arctan2_bounds.1, Real.pi_pos], hx2⟩
  have htan_gt : 2 < Real.tan x := by
    rw [← Real.tan_arctan 2]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩
      ⟨by linarith [arctan2_bounds.1, Real.pi_pos], hx2⟩ hx1
  have h2c : 2 * Real.cos x < 1 := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcx] at htan_gt
    have hsq : 4 * Real.cos x ^ 2 < Real.sin x ^ 2 := by nlinarith only [htan_gt, hcx]
    nlinarith only [hsq, Real.sin_sq_add_cos_sq x, hcx]
  have hinner : HasDerivAt (fun t : ℝ => 2 * Real.cos t) (-2 * Real.sin x) x := by
    convert (Real.hasDerivAt_cos x).const_mul 2 using 1; ring
  have harc : HasDerivAt (fun t : ℝ => Real.arcsin (2 * Real.cos t))
      ((√(1 - (2 * Real.cos x) ^ 2))⁻¹ * (-2 * Real.sin x)) x := by
    change HasDerivAt (Real.arcsin ∘ fun t : ℝ => 2 * Real.cos t) _ x
    convert (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp x hinner using 1
    rw [one_div]
  convert (hasDerivAt_const x (1 : ℝ)).sub (harc.const_mul (1 / 2 : ℝ)) using 1
  have hrad : 1 - (2 * Real.cos x) ^ 2 = 1 - 4 * Real.cos x ^ 2 := by ring
  rw [hrad]; ring

private lemma phiHalf_monotone {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (hxy : x ≤ y) :
    phiHalf x ≤ phiHalf y := by
  have hm1 : MonotoneOn (fun t : ℝ => (1 / 2 : ℝ) * (Real.tan t - t)) (Set.Icc 0 (Real.arctan 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.arctan 2))
      (fun x hx => (phiHalf_deriv_seg1 hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (phiHalf_deriv_seg1 (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt) ?_
    intro x hx; rw [(phiHalf_deriv_seg1 (interior_subset hx).1 (interior_subset hx).2).deriv]; positivity
  have hm2 : MonotoneOn (fun t : ℝ => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos t)) (Set.Icc (Real.arctan 2) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.arctan 2) (Real.pi / 2))
      (by fun_prop)
      (fun x hx => (phiHalf_deriv_seg2 (by rw [interior_Icc] at hx; exact hx.1) (by rw [interior_Icc] at hx; exact hx.2)).differentiableAt.differentiableWithinAt) ?_
    intro x hx; rw [interior_Icc] at hx
    rw [(phiHalf_deriv_seg2 hx.1 hx.2).deriv]
    have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, arctan2_bounds.1]) (by linarith [hx.2, Real.pi_pos])
    positivity
  have h1_le_2 : ∀ x y : ℝ, 0 ≤ x → x ≤ Real.arctan 2 → Real.arctan 2 ≤ y → y ≤ Real.pi / 2 → phiHalf x ≤ phiHalf y := by
    intro x y hx0 hx hy hy2
    have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hx h)
    have hpy : phiHalf y = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos y) := by
      unfold phiHalf; split_ifs with h1
      · have : y = Real.arctan 2 := le_antisymm h1 hy; rw [this, phiHalf_at_arctan2]
      · rfl
    rw [hpx, hpy]
    have h1 := hm1 ⟨hx0, hx⟩ ⟨by linarith [arctan2_bounds.1], le_rfl⟩ hx
    have h2 := hm2 ⟨le_rfl, (Real.arctan_lt_pi_div_two 2).le⟩ ⟨hy, hy2⟩ hy
    dsimp only at h1 h2; rw [phiHalf_at_arctan2] at h1; exact le_trans h1 h2
  have hle_pi2 : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → phiHalf x ≤ 1 := by
    intro x hx0 hx2
    rcases le_or_gt x (Real.arctan 2) with hx1 | hx1
    · have := h1_le_2 x (Real.pi / 2) hx0 hx1 (Real.arctan_lt_pi_div_two 2).le le_rfl
      have hpi : phiHalf (Real.pi / 2) = 1 := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
            ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
      linarith
    · have hpx : phiHalf x = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos x) := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd hx2 h)]
      rw [hpx]
      have h := hm2 ⟨hx1.le, hx2⟩ ⟨(Real.arctan_lt_pi_div_two 2).le, le_rfl⟩ hx2
      dsimp only at h; rw [Real.cos_pi_div_two, mul_zero, Real.arcsin_zero] at h; linarith
  rcases le_or_gt y (Real.arctan 2) with hy1 | hy1
  · have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (le_trans hxy hy1) h)
    have hpy : phiHalf y = (1 / 2 : ℝ) * (Real.tan y - y) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hy1 h)
    rw [hpx, hpy]; exact hm1 ⟨hx, le_trans hxy hy1⟩ ⟨_hy, hy1⟩ hxy
  · rcases le_or_gt y (Real.pi / 2) with hy2 | hy2
    · rcases le_or_gt x (Real.arctan 2) with hx1 | hx1
      · exact h1_le_2 x y hx hx1 hy1.le hy2
      · have hpx : phiHalf x = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos x) := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd (le_trans hxy hy2) h)]
        have hpy : phiHalf y = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos y) := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd hy2 h)]
        rw [hpx, hpy]; exact hm2 ⟨hx1.le, le_trans hxy hy2⟩ ⟨hy1.le, hy2⟩ hxy
    · have hpy : phiHalf y = y + 1 - Real.pi / 2 := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
            ite_eq_right_iff.mpr (fun h => by linarith)]
      rcases le_or_gt x (Real.pi / 2) with hx2 | hx2
      · linarith [hle_pi2 x hx hx2]
      · have hpx : phiHalf x = x + 1 - Real.pi / 2 := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
              ite_eq_right_iff.mpr (fun h => by linarith)]
        linarith

private lemma phiHalf_sub_loose_strictMono :
    StrictMonoOn (fun u => phiHalf u - (u - Real.sin u)) (Set.Icc 0 (Real.pi / 2)) := by
  have hm1 : StrictMonoOn (fun u => (1 / 2 : ℝ) * (Real.tan u - u) - (u - Real.sin u)) (Set.Icc 0 (Real.arctan 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.arctan 2))
      (fun x hx => ((phiHalf_deriv_seg1 hx.1 hx.2).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Icc] at hx
    have hd : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * (Real.tan u - u) - (u - Real.sin u))
        ((1 / 2 : ℝ) * Real.tan x ^ 2 - (1 - Real.cos x)) x :=
      (phiHalf_deriv_seg1 hx.1.le hx.2.le).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
    rw [hd.deriv]
    have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], lt_trans hx.2 (Real.arctan_lt_pi_div_two 2)⟩
    have hcos_lt : Real.cos x < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, by linarith [hx.2, Real.arctan_lt_pi_div_two 2, Real.pi_pos]⟩ hx.1
    have hrew : (1 / 2 : ℝ) * Real.tan x ^ 2 - (1 - Real.cos x) =
        (1 - Real.cos x) ^ 2 * (1 + 2 * Real.cos x) / (2 * Real.cos x ^ 2) := by
      rw [Real.tan_eq_sin_div_cos]
      have h1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
      field_simp [ne_of_gt hcx]; rw [h1]; ring
    rw [hrew]
    have h1 : 0 < 1 - Real.cos x := by linarith
    have h2 : 0 < 1 + 2 * Real.cos x := by linarith
    positivity
  have hm2 : StrictMonoOn (fun u => (1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos u)) - (u - Real.sin u))
      (Set.Icc (Real.arctan 2) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (Real.arctan 2) (Real.pi / 2)) (by fun_prop) ?_
    intro x hx; rw [interior_Icc] at hx
    have hd : HasDerivAt (fun u : ℝ => (1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos u)) - (u - Real.sin u))
        (Real.sin x / √(1 - 4 * Real.cos x ^ 2) - (1 - Real.cos x)) x :=
      (phiHalf_deriv_seg2 hx.1 hx.2).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
    rw [hd.deriv]
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, arctan2_bounds.1]) (by linarith [hx.2, Real.pi_pos])
    have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, arctan2_bounds.1, Real.pi_pos], hx.2⟩
    have htan_gt : 2 < Real.tan x := by
      rw [← Real.tan_arctan 2]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩
        ⟨by linarith [hx.1, arctan2_bounds.1, Real.pi_pos], hx.2⟩ hx.1
    have hrad_pos : 0 < 1 - 4 * Real.cos x ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcx] at htan_gt
      have hsq : 4 * Real.cos x ^ 2 < Real.sin x ^ 2 := by nlinarith only [htan_gt, hcx]
      nlinarith only [hsq, Real.sin_sq_add_cos_sq x, hcx]
    have hrt_lt : √(1 - 4 * Real.cos x ^ 2) < Real.sin x := by
      rw [Real.sqrt_lt' hsx]; nlinarith only [Real.sin_sq_add_cos_sq x, hcx]
    have hgt1 : 1 < Real.sin x / √(1 - 4 * Real.cos x ^ 2) := (one_lt_div (Real.sqrt_pos.mpr hrad_pos)).mpr hrt_lt
    linarith
  intro x hx y hy hxy
  dsimp only
  rcases le_or_gt y (Real.arctan 2) with hy1 | hy1
  · have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (le_trans hxy.le hy1) h)
    have hpy : phiHalf y = (1 / 2 : ℝ) * (Real.tan y - y) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hy1 h)
    rw [hpx, hpy]; exact hm1 ⟨hx.1, le_trans hxy.le hy1⟩ ⟨hy.1, hy1⟩ hxy
  · rcases le_or_gt (Real.arctan 2) x with hx1 | hx1
    · have hpx : phiHalf x = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos x) := by
        unfold phiHalf; split_ifs with h1 h2
        · have : x = Real.arctan 2 := le_antisymm h1 hx1; rw [this, phiHalf_at_arctan2]
        · rfl
        · exfalso; exact h2 hx.2
      have hpy : phiHalf y = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos y) := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd hy.2 h)]
      rw [hpx, hpy]; exact hm2 ⟨hx1, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
    · have h1 := hm1 ⟨hx.1, hx1.le⟩ ⟨by linarith [arctan2_bounds.1], le_rfl⟩ hx1
      have h2 := hm2 ⟨le_rfl, (Real.arctan_lt_pi_div_two 2).le⟩ ⟨hy1.le, hy.2⟩ hy1
      have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hx1.le h)
      have hpy : phiHalf y = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos y) := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd hy.2 h)]
      dsimp only at h1 h2; rw [hpx, hpy]; rw [phiHalf_at_arctan2] at h1; linarith

private lemma LambdaLoose_le_sub_sin {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    LambdaLoose u ≤ u - Real.sin u := by
  unfold LambdaLoose; split_ifs with h
  · exact le_rfl
  · push Not at h
    have hsin_lt : Real.sin u < Real.pi / 2 - 1 := by
      have h1 : Real.sin uSw = Real.pi / 2 - 1 := by
        unfold uSw; rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4])]
      rw [← h1, ← Real.sin_pi_sub u, ← Real.sin_pi_sub uSw]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [uSw_bounds.1, Real.pi_lt_d4]⟩
        ⟨by linarith [Real.pi_pos], by linarith [uSw_bounds.1, Real.pi_lt_d4]⟩ (by linarith)
    linarith

private lemma LambdaLoose_le_lin {u : ℝ} (hu1 : Real.pi / 2 ≤ u) (hu2 : u ≤ Real.pi) :
    LambdaLoose u ≤ u + 1 - Real.pi / 2 := by
  unfold LambdaLoose; split_ifs with h
  · have hsin_ge : Real.pi / 2 - 1 ≤ Real.sin u := by
      have h1 : Real.sin uSw = Real.pi / 2 - 1 := by
        unfold uSw; rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4])]
      rw [← h1, ← Real.sin_pi_sub u, ← Real.sin_pi_sub uSw]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [uSw_bounds.2, Real.pi_gt_d4], by linarith [uSw_bounds.1, Real.pi_lt_d4]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
    linarith
  · exact le_rfl

private lemma LambdaLoose_eq_sub_sin_of_le_22 {u : ℝ} (hu : u ≤ 22 / 10) :
    LambdaLoose u = u - Real.sin u := by
  unfold LambdaLoose; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith [uSw_bounds.1]) h)

private lemma phiHalf_ge_LambdaLoose {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    LambdaLoose u ≤ phiHalf u := by
  rcases le_or_gt u (Real.pi / 2) with hu1 | hu1
  · rw [LambdaLoose_eq_sub_sin_of_le_22 (by linarith [Real.pi_lt_d4])]
    have h0 : phiHalf 0 - (0 - Real.sin 0) = 0 := by
      unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (0 : ℝ) ≤ Real.arctan 2) h)]; simp
    have hm := phiHalf_sub_loose_strictMono.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
    linarith
  · have hph : phiHalf u = u + 1 - Real.pi / 2 := by
      unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
          ite_eq_right_iff.mpr (fun h => by linarith)]
    rw [hph]; exact LambdaLoose_le_lin hu1.le hupi

private lemma LambdaTilde_ge_LambdaLoose {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    LambdaLoose u ≤ LambdaTilde u := by
  rcases le_or_gt u (Real.pi / 2) with hu1 | hu1
  · rw [LambdaLoose_eq_sub_sin_of_le_22 (by linarith [Real.pi_lt_d4])]
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · unfold LambdaTilde; rw [ite_eq_left_iff.mpr (fun h => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h)]; simp
    · have h := thm_5_3_lambda_star_props.2.2.1 u hpos hu1
      unfold etaEnd at h; linarith [min_le_left (LambdaTilde u - (u - Real.sin u)) ((1 / 5 : ℝ) * (1 - Real.cos u) ^ 2)]
  · have hLT : LambdaTilde u = u + 1 - Real.pi / 2 := by
      unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.pi_pos]),
          ite_eq_right_iff.mpr (fun h => by linarith)]
    rw [hLT]; exact LambdaLoose_le_lin hu1.le hupi

private lemma sin_tan_half_sub_strictMono :
    StrictMonoOn (fun u => Real.sin (u / 2) * Real.tan (u / 2) - (u - Real.sin u)) (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun x hx => by
      have hcx : Real.cos (x / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
      have hhalf_c : ContinuousAt (fun t : ℝ => t / 2) x := (continuous_id.div_const (2 : ℝ)).continuousAt
      exact ((Real.continuous_sin.continuousAt.comp (f := fun t : ℝ => t / 2) hhalf_c).mul
        ((Real.continuousAt_tan.mpr hcx).comp (f := fun t : ℝ => t / 2) hhalf_c) |>.sub
        (continuousAt_id.sub Real.continuous_sin.continuousAt)).continuousWithinAt) ?_
  intro x hx; rw [interior_Icc] at hx
  set w := x / 2 with hw_def
  have hw0 : 0 < w := by linarith [hx.1]
  have hwpi : w < Real.pi / 4 := by linarith [hx.2]
  have hcw : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [Real.pi_pos])
  have hsw_lt : Real.sin w < √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hwpi
  have hd : HasDerivAt (fun t : ℝ => Real.sin (t / 2) * Real.tan (t / 2) - (t - Real.sin t))
      (Real.sin w * (4 * Real.sin w ^ 3 - Real.sin w ^ 2 - 4 * Real.sin w + 2) / (2 * (1 - Real.sin w ^ 2))) x := by
    have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by simpa using (hasDerivAt_id' x).div_const 2
    have hs' : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos w * (1 / 2)) x := by
      change HasDerivAt (Real.sin ∘ fun t : ℝ => t / 2) _ x; exact (Real.hasDerivAt_sin w).comp x hhalf
    have ht' : HasDerivAt (fun t : ℝ => Real.tan (t / 2)) ((1 / Real.cos w ^ 2) * (1 / 2)) x := by
      change HasDerivAt (Real.tan ∘ fun t : ℝ => t / 2) _ x; exact (Real.hasDerivAt_tan (ne_of_gt hcw)).comp x hhalf
    convert (hs'.mul ht').sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) using 1
    have hcosx : Real.cos x = 1 - 2 * Real.sin w ^ 2 := by
      rw [show x = 2 * w by rw [hw_def]; ring, Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq w]
    have hcw2 : Real.cos w ^ 2 = 1 - Real.sin w ^ 2 := by linarith only [Real.sin_sq_add_cos_sq w]
    rw [← hw_def, Real.tan_eq_sin_div_cos, hcosx]
    have hne1 : 1 - Real.sin w ^ 2 ≠ 0 := by rw [← hcw2]; positivity
    field_simp [ne_of_gt hcw, hne1]; rw [hcw2]; ring
  rw [hd.deriv]
  set s := Real.sin w
  have hs_le : s ≤ 708 / 1000 := by
    have h2 : √2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  -- `4 s³ - s² - 4 s + 2 = (1 - s)(2 - 2 s - 4 s²) + ...` Check: for `s ∈ (0, 0.708]`, `4 s³ - s² - 4 s + 2 > 0`!
  -- Wait: `(2 - 2s) - (2s + s² - 4s³) = 2 - 4s - s² + 4s³`: at `s = 0.708`, `4(0.3549) - 0.5013 - 2.832 + 2 = 0.086 > 0`!
  -- Factor: `4 s³ - s² - 4 s + 2 = (2 s - 1)^2 * (s + 1/2)?` No: `4s³ - s² - 4s + 2 = 2(1 - 2s + 2s³) - s²`!
  -- Actually `4 s³ - s² - 4 s + 2 = (4 s - 5) * (s - 7/10)^2 + ...`! Test `s = 7/10`: `4(0.343) - 0.49 - 2.8 + 2 = 0.082`!
  -- Check `4 s³ - s² - 4 s + 2 = (4 s + 3) * (s - 1/2)^2 + (5/4 - 3 s)...` No:
  -- Derivative of `p(s) = 4s³ - s² - 4s + 2` is `12s² - 2s - 4 = 2(6s² - s - 2) = 2(3s - 2)(2s + 1)`,
  -- unique minimum on `[0, ∞)` at `s = 2/3`!
  -- EXACT IDENTITY: `4 s³ - s² - 4 s + 2 = (4 s + 13/3) * (s - 2/3)^2 + 2/27`!!
  -- CHECK: `(4s + 13/3)(s² - 4s/3 + 4/9) + 2/27 = 4s³ - 16s²/3 + 16s/9 + 13s²/3 - 52s/9 + 52/27 + 2/27 = 4s³ - s² - 4s + 2`!!
  have hpoly_pos : 0 < 4 * s ^ 3 - s ^ 2 - 4 * s + 2 := by
    have hid : 4 * s ^ 3 - s ^ 2 - 4 * s + 2 = (4 * s + 13 / 3) * (s - 2 / 3) ^ 2 + 2 / 27 := by ring
    rw [hid]
    have h1 : 0 ≤ (4 * s + 13 / 3) * (s - 2 / 3) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hden_pos : 0 < 2 * (1 - s ^ 2) := by
    have : 1 - s ^ 2 = Real.cos w ^ 2 := by linarith only [Real.sin_sq_add_cos_sq w]
    rw [this]; positivity
  exact div_pos (mul_pos hsw hpoly_pos) hden_pos

private lemma etaMid_pos {θs : ℝ} (h0 : 0 < θs) (hle : θs ≤ Real.pi / 2) : 0 < etaMid θs := by
  unfold etaMid
  have h1 : 0 < Real.sin (θs / 2) * Real.tan (θs / 2) - (θs - Real.sin θs) := by
    have hz : Real.sin (0 / 2) * Real.tan (0 / 2) - (0 - Real.sin 0) = 0 := by simp
    rw [← hz]; exact sin_tan_half_sub_strictMono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0.le, hle⟩ h0
  have h2 : 0 < phiHalf θs - (θs - Real.sin θs) := by
    have hz : phiHalf 0 - (0 - Real.sin 0) = 0 := by
      unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (0 : ℝ) ≤ Real.arctan 2) h)]; simp
    rw [← hz]; exact phiHalf_sub_loose_strictMono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0.le, hle⟩ h0
  have h3 : 0 < Real.sin θs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  exact lt_min (lt_min h1 h2) (lt_min h3 (by norm_num))

private lemma phiHalf_le_LambdaTilde {θs : ℝ} (h0 : 0 < θs) (hle : θs ≤ Real.pi / 2) :
    phiHalf θs ≤ LambdaTilde θs := by
  rcases le_or_gt θs (Real.pi / 6) with hsm | hlg
  · have hph : phiHalf θs = (1 / 2 : ℝ) * (Real.tan θs - θs) := by
      unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1, Real.pi_lt_d4]) h)
    have hLT : LambdaTilde θs = 2 * Real.sin θs * (1 - Real.cos θs) := by
      unfold LambdaTilde; exact ite_eq_left_iff.mpr (fun h => absurd hsm h)
    rw [hph, hLT]
    have hnn := nonneg_of_hasDerivAt_nonneg (f := fun x => 2 * Real.sin x * (1 - Real.cos x) - (1 / 2 : ℝ) * (Real.tan x - x))
      (f' := fun x => (1 - Real.cos x) * (4 * Real.cos x + 2 - (1 + Real.cos x) / (2 * Real.cos x ^ 2))) h0.le (by simp)
      (fun x hx => by
        have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
        have hA : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t))
            (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x) x :=
          ((Real.hasDerivAt_sin x).const_mul 2).mul (by convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring)
        have hB := phiHalf_deriv_seg1 hx.1 (by linarith [hx.2, arctan2_bounds.1, Real.pi_lt_d4])
        convert hA.sub hB using 1
        rw [Real.tan_eq_sin_div_cos]
        have h1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
        field_simp [hcx]; rw [h1]; ring)
      (fun x hx => by
        have hcx_ge : √3 / 2 ≤ Real.cos x := by
          rw [← Real.cos_pi_div_six]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hx.2])
        have hcx_pos : 0 < Real.cos x := by have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num); linarith
        have hcsq : (3 / 4 : ℝ) ≤ Real.cos x ^ 2 := by
          nlinarith only [hcx_ge, hcx_pos, Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        have hfrac : (1 + Real.cos x) / (2 * Real.cos x ^ 2) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith [Real.cos_le_one x]
        exact mul_nonneg (by linarith [Real.cos_le_one x]) (by linarith))
    linarith
  · have hLT : LambdaTilde θs = 1 - Real.cos θs := by
      unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd hle h)]
    rw [hLT]
    have hinf := phiHalf_eq_inf_ge (u := θs) (s := 1) h0.le le_rfl
    rw [F1_one, mul_zero, zero_add] at hinf
    exact le_trans hinf (distHalfPlaneExt_base_le_one_sub_cos h0 hle)

private lemma etaMid_le_LambdaTilde_margin {θs : ℝ} (h0 : 0 < θs) (hle : θs ≤ Real.pi / 2) :
    etaMid θs ≤ LambdaTilde θs - (θs - Real.sin θs) := by
  have h1 : etaMid θs ≤ phiHalf θs - (θs - Real.sin θs) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  linarith [phiHalf_le_LambdaTilde h0 hle]

/-! ### 3. Global Minimum of `phiHalf u - u` at `b* = arctan √2` and Pairing-2 `Λ_loose` Bounds -/

private lemma phiHalf_sub_id_ge (u : ℝ) (hu : 0 ≤ u) :
    -(72588 / 100000 : ℝ) ≤ phiHalf u - u := by
  set bStar := Real.arctan (√2) with hbStar_def
  have hbStar_pos : 0 < bStar := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hbStar_lt : bStar < Real.arctan 2 :=
    Real.arctan_strictMono (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hval_bStar : -(72588 / 100000 : ℝ) ≤ phiHalf bStar - bStar := by
    have hph : phiHalf bStar = (1 / 2 : ℝ) * (√2 - bStar) := by
      unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd hbStar_lt.le h), hbStar_def, Real.tan_arctan]
    rw [hph]
    have hrt2 : (1414213 / 1000000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hb_hi : bStar < 23883 / 25000 := by
      rw [hbStar_def, show (23883 / 25000 : ℝ) = Real.arctan (Real.tan (23883 / 25000)) from
        (Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
      apply Real.arctan_strictMono
      rw [Real.tan_eq_sin_div_cos]
      have hs := poly7_le_sin (x := (23883 / 25000 : ℝ)) (by norm_num)
      have hc := cos_le_poly8 (x := (23883 / 25000 : ℝ)) (by norm_num)
      have hc0 : 0 < Real.cos (23883 / 25000 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hrt2_hi : √2 < 1414214 / 1000000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num at hs hc
      rw [lt_div_iff₀ hc0]; nlinarith only [hs, hc, hc0, hrt2_hi]
    linarith
  suffices hmin : phiHalf bStar - bStar ≤ phiHalf u - u by linarith
  -- Check `u ↦ phiHalf u - u` decreases on `[0, bStar]`, increases on `[bStar, π/2]`, constant `1 - π/2` on `[π/2, ∞)`!
  have hseg1_dec : ∀ x : ℝ, 0 ≤ x → x ≤ bStar → phiHalf bStar - bStar ≤ phiHalf x - x := by
    intro x hx0 hx
    have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (le_trans hx hbStar_lt.le) h)
    have hpb : phiHalf bStar = (1 / 2 : ℝ) * (Real.tan bStar - bStar) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hbStar_lt.le h)
    rw [hpx, hpb]
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (Real.tan t - t) - t
    have hcont : ContinuousOn g (Set.Icc x bStar) := fun t ht =>
      ((phiHalf_deriv_seg1 (le_trans hx0 ht.1) (le_trans ht.2 hbStar_lt.le)).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => (1 / 2 : ℝ) * Real.tan t ^ 2 - 1) hlt hcont
      (fun t ht => (phiHalf_deriv_seg1 (le_trans hx0 ht.1.le) (le_trans ht.2.le hbStar_lt.le)).sub (hasDerivAt_id' t))
    have htc_le : Real.tan c ≤ √2 := by
      rw [← Real.tan_arctan (√2)]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hc.1, Real.pi_pos], lt_trans (lt_trans hc.2 hbStar_lt) (Real.arctan_lt_pi_div_two 2)⟩
        ⟨by linarith [hbStar_pos, Real.pi_pos], lt_trans hbStar_lt (Real.arctan_lt_pi_div_two 2)⟩ hc.2.le
    have htc0 : 0 ≤ Real.tan c := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hc.1]) (lt_trans (lt_trans hc.2 hbStar_lt) (Real.arctan_lt_pi_div_two 2)).le
    have hder : (1 / 2 : ℝ) * Real.tan c ^ 2 - 1 ≤ 0 := by
      nlinarith only [htc_le, htc0, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
  have hseg1_inc : ∀ x : ℝ, bStar ≤ x → x ≤ Real.arctan 2 → phiHalf bStar - bStar ≤ phiHalf x - x := by
    intro x hx1 hx2
    have hpx : phiHalf x = (1 / 2 : ℝ) * (Real.tan x - x) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hx2 h)
    have hpb : phiHalf bStar = (1 / 2 : ℝ) * (Real.tan bStar - bStar) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd hbStar_lt.le h)
    rw [hpx, hpb]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact le_rfl
    let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (Real.tan t - t) - t
    have hcont : ContinuousOn g (Set.Icc bStar x) := fun t ht =>
      ((phiHalf_deriv_seg1 (le_trans hbStar_pos.le ht.1) (le_trans ht.2 hx2)).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => (1 / 2 : ℝ) * Real.tan t ^ 2 - 1) hlt hcont
      (fun t ht => (phiHalf_deriv_seg1 (le_trans hbStar_pos.le ht.1.le) (le_trans ht.2.le hx2)).sub (hasDerivAt_id' t))
    have htc_ge : √2 ≤ Real.tan c := by
      rw [← Real.tan_arctan (√2)]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hbStar_pos, Real.pi_pos], lt_trans hbStar_lt (Real.arctan_lt_pi_div_two 2)⟩
        ⟨by linarith [hc.1, hbStar_pos, Real.pi_pos], lt_of_le_of_lt (le_trans hc.2.le hx2) (Real.arctan_lt_pi_div_two 2)⟩ hc.1.le
    have hder : 0 ≤ (1 / 2 : ℝ) * Real.tan c ^ 2 - 1 := by
      nlinarith only [htc_ge, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
  have hseg2_inc : ∀ x : ℝ, Real.arctan 2 ≤ x → x ≤ Real.pi / 2 → phiHalf (Real.arctan 2) - Real.arctan 2 ≤ phiHalf x - x := by
    intro x hx1 hx2
    have hpa : phiHalf (Real.arctan 2) = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (Real.arctan 2)) := by
      unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h), phiHalf_at_arctan2]
    have hpx : phiHalf x = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos x) := by
      unfold phiHalf; split_ifs with h1
      · have : x = Real.arctan 2 := le_antisymm h1 hx1; rw [this, phiHalf_at_arctan2]
      · rfl
    rw [hpa, hpx]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact le_rfl
    let g : ℝ → ℝ := fun t => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos t) - t
    have hcont : ContinuousOn g (Set.Icc (Real.arctan 2) x) := by unfold g; fun_prop
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => Real.sin t / √(1 - 4 * Real.cos t ^ 2) - 1) hlt hcont
      (fun t ht => (phiHalf_deriv_seg2 ht.1 (lt_of_lt_of_le ht.2 hx2)).sub (hasDerivAt_id' t))
    have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1, arctan2_bounds.1]) (by linarith [hc.2, hx2, Real.pi_pos])
    have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, arctan2_bounds.1, Real.pi_pos], lt_of_lt_of_le hc.2 hx2⟩
    have htan_gt : 2 < Real.tan c := by
      rw [← Real.tan_arctan 2]
      exact Real.strictMonoOn_tan ⟨by linarith [arctan2_bounds.1, Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩
        ⟨by linarith [hc.1, arctan2_bounds.1, Real.pi_pos], lt_of_lt_of_le hc.2 hx2⟩ hc.1
    have hrad_pos : 0 < 1 - 4 * Real.cos c ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcc] at htan_gt
      have hsq : 4 * Real.cos c ^ 2 < Real.sin c ^ 2 := by nlinarith only [htan_gt, hcc]
      nlinarith only [hsq, Real.sin_sq_add_cos_sq c, hcc]
    have hrt_lt : √(1 - 4 * Real.cos c ^ 2) < Real.sin c := by
      rw [Real.sqrt_lt' hsc]; nlinarith only [Real.sin_sq_add_cos_sq c, hcc]
    have hder : 0 ≤ Real.sin c / √(1 - 4 * Real.cos c ^ 2) - 1 := by
      rw [sub_nonneg, one_le_div (Real.sqrt_pos.mpr hrad_pos)]; exact hrt_lt.le
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
  rcases le_or_gt u bStar with hu1 | hu1
  · exact hseg1_dec u hu hu1
  · rcases le_or_gt u (Real.arctan 2) with hu2 | hu2
    · exact hseg1_inc u hu1.le hu2
    · rcases le_or_gt u (Real.pi / 2) with hu3 | hu3
      · exact le_trans (hseg1_inc (Real.arctan 2) hbStar_lt.le le_rfl) (hseg2_inc u hu2.le hu3)
      · have hpu : phiHalf u - u = 1 - Real.pi / 2 := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
              ite_eq_right_iff.mpr (fun h => by linarith)]; ring
        have hppi : phiHalf (Real.pi / 2) - Real.pi / 2 = 1 - Real.pi / 2 := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
              ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
        rw [hpu, ← hppi]
        exact le_trans (hseg1_inc (Real.arctan 2) hbStar_lt.le le_rfl) (hseg2_inc (Real.pi / 2) (Real.arctan_lt_pi_div_two 2).le le_rfl)

/-- Pairing 2 unified `phiHalf` lower bound when `φ_V ∉ [0, Δ]`. -/
private lemma pairing2_outside_phiHalf {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (_hβ0 : 0 ≤ β) (hU : InOtildeOne U) (hV : InOtildeOne V)
    (hV_gt : Δ < V.2) :
    phiHalf (α + (V.2 - Δ)) + (V.2 - Δ) + phiHalf (max 0 (β - (V.2 - Δ))) ≤
      pairing2Len Δ α β U V - Δ := by
  set w := V.2 - Δ with hw_def
  have hw0 : 0 < w := by linarith
  -- First prove `F1 V.1 + w ≤ dExt (1, 0) U + dExt (1, Δ) U - Δ + dExt U V`!
  have hcore : F1 V.1 + w ≤ dExt (1, 0) U + dExt (1, Δ) U - Δ + dExt U V := by
    have hUV : F1 V.1 + V.2 - (F1 U.1 + U.2) ≤ dExt U V := by
      have h := (abs_le.mp (phiPlus1_lipschitz hU hV)).2
      unfold phiPlus1 at h; linarith
    have hd1 : F1 U.1 + U.2 ≤ dExt (1, 0) U := by
      have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
      unfold phiPlus1 at h; rw [F1_one] at h; linarith
    have hd2a : F1 U.1 + (Δ - U.2) ≤ dExt (1, Δ) U := by
      have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
      unfold phiMinus1 at h; rw [F1_one] at h; linarith
    have hd2b : F1 U.1 + (U.2 - Δ) ≤ dExt (1, Δ) U := by
      have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
      unfold phiPlus1 at h; rw [F1_one] at h; linarith
    have hFU := F1_nonneg hU
    rcases le_or_gt U.2 Δ with hle | hgt
    · linarith
    · linarith
  -- Left half-plane: `distHalfPlaneExt (-α) V = distHalfPlaneExt (α + V.2) (V.1, 0)`
  have hleft : phiHalf (α + w) ≤ (1 / 2 : ℝ) * F1 V.1 + distHalfPlaneExt (-α) V := by
    have h1 : distHalfPlaneExt (-α) V = distHalfPlaneExt (α + V.2) (V.1, 0) := by
      calc distHalfPlaneExt (-α) V
          = distHalfPlaneExt (-α + -V.2) (V.1, V.2 + -V.2) := (distHalfPlaneExt_shift (-α) (-V.2) V).symm
        _ = distHalfPlaneExt (-(α + V.2)) (V.1, -(0 : ℝ)) := by
            congr 1
            · ring
            · exact Prod.ext rfl (by ring)
        _ = distHalfPlaneExt (α + V.2) (V.1, 0) := distHalfPlaneExt_neg (α + V.2) (V.1, 0)
    rw [h1]
    exact le_trans (phiHalf_monotone (by linarith) (by linarith) (by linarith)) (phiHalf_eq_inf_ge (by linarith) hV)
  -- Right half-plane: `distHalfPlaneExt (Δ + β) V = distHalfPlaneExt (β - w) (V.1, 0)`
  have hright : phiHalf (max 0 (β - w)) ≤ (1 / 2 : ℝ) * F1 V.1 + distHalfPlaneExt (Δ + β) V := by
    rcases le_or_gt w β with hle | hgt
    · rw [max_eq_right (by linarith)]
      have h1 : distHalfPlaneExt (Δ + β) V = distHalfPlaneExt (β - w) (V.1, 0) := by
        have hsh := distHalfPlaneExt_shift (Δ + β) (-V.2) V
        simpa [show Δ + β + -V.2 = β - w by rw [hw_def]; ring, add_neg_cancel] using hsh.symm
      rw [h1]; exact phiHalf_eq_inf_ge (by linarith) hV
    · rw [max_eq_left (by linarith)]
      have h0 : phiHalf 0 = 0 := by
        unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (0 : ℝ) ≤ Real.arctan 2) h)]; simp
      rw [h0]; linarith [F1_nonneg hV, distHalfPlaneExt_nonneg (θ := Δ + β) hV]
  unfold pairing2Len; linarith

/-- Helper for Subcase (iv): when `w > 0.758` and `b ∈ [0, π]`, `phiHalf w ≤ phiHalf (b + w) - LambdaLoose b`. -/
private lemma phiHalf_shift_sub_loose {b w : ℝ} (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) (hw_gt : (758 / 1000 : ℝ) < w) :
    phiHalf w ≤ phiHalf (b + w) - LambdaLoose b := by
  have hw0 : 0 < w := by linarith
  rcases le_or_gt (Real.pi / 2) b with hb1 | hb1
  · have hpbw : phiHalf (b + w) = b + w + 1 - Real.pi / 2 := by
      unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [arctan2_bounds.2, Real.pi_gt_d4]),
          ite_eq_right_iff.mpr (fun h => by linarith)]
    have hlb := LambdaLoose_le_lin hb1 hbpi
    have hpw_le : phiHalf w ≤ w := by
      rcases le_or_gt w (Real.pi / 2) with hw1 | hw1
      · rcases le_or_gt w (1 : ℝ) with hw2 | hw2
        · have hm := phiHalf_monotone hw0.le (by norm_num) hw2
          have hp1 : phiHalf 1 < 758 / 1000 := by
            unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (1 : ℝ) ≤ Real.arctan 2) h)]
            rw [Real.tan_eq_sin_div_cos]
            have hs := sin_le_poly5 (x := (1 : ℝ)) (by norm_num)
            have hc := poly6_le_cos (x := (1 : ℝ)) (by norm_num)
            norm_num at hs hc
            have hdiv : Real.sin 1 / Real.cos 1 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          linarith
        · have hm := phiHalf_monotone hw0.le (by linarith [Real.pi_pos]) hw1
          have hpi : phiHalf (Real.pi / 2) = 1 := by
            unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
                ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
          linarith
      · have hpw : phiHalf w = w + 1 - Real.pi / 2 := by
          unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
              ite_eq_right_iff.mpr (fun h => by linarith)]
        linarith [Real.pi_gt_three]
    linarith
  · rw [LambdaLoose_eq_sub_sin_of_le_22 (by linarith [Real.pi_lt_d4])]
    suffices hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 →
        (y + w ≤ Real.arctan 2 ∨ (Real.arctan 2 ≤ x + w ∧ y + w ≤ Real.pi / 2) ∨ Real.pi / 2 ≤ x + w) →
        phiHalf (x + w) - (x - Real.sin x) ≤ phiHalf (y + w) - (y - Real.sin y) by
      set p1 := max 0 (min b (Real.arctan 2 - w))
      set p2 := max p1 (min b (Real.pi / 2 - w))
      have hp1_0 : 0 ≤ p1 := le_max_left _ _
      have hp1_b : p1 ≤ b := max_le hb0 (min_le_left _ _)
      have hp2_1 : p1 ≤ p2 := le_max_left _ _
      have hp2_b : p2 ≤ b := max_le hp1_b (min_le_left _ _)
      have hA : phiHalf (0 + w) - (0 - Real.sin 0) ≤ phiHalf (p1 + w) - (p1 - Real.sin p1) := by
        rcases eq_or_lt_of_le hp1_0 with heq | hlt
        · rw [← heq]
        · refine hmono 0 p1 le_rfl hp1_0 (by linarith) (Or.inl ?_)
          have : p1 = min b (Real.arctan 2 - w) := max_eq_right (by by_contra h'; push Not at h'; linarith [max_eq_left h'.le])
          linarith [min_le_right b (Real.arctan 2 - w)]
      have hB : phiHalf (p1 + w) - (p1 - Real.sin p1) ≤ phiHalf (p2 + w) - (p2 - Real.sin p2) := by
        rcases eq_or_lt_of_le hp2_1 with heq | hlt
        · rw [← heq]
        · refine hmono p1 p2 hp1_0 hp2_1 (by linarith) (Or.inr (Or.inl ⟨?_, ?_⟩))
          · have h1 : p1 < b := lt_of_lt_of_le hlt hp2_b
            have : min b (Real.arctan 2 - w) ≤ p1 := le_max_right _ _
            rcases le_or_gt b (Real.arctan 2 - w) with h' | h'
            · rw [min_eq_left h'] at this; linarith
            · rw [min_eq_right h'.le] at this; linarith
          · have : p2 = min b (Real.pi / 2 - w) := max_eq_right (by by_contra h'; push Not at h'; linarith [max_eq_left h'.le])
            linarith [min_le_right b (Real.pi / 2 - w)]
      have hC : phiHalf (p2 + w) - (p2 - Real.sin p2) ≤ phiHalf (b + w) - (b - Real.sin b) := by
        rcases eq_or_lt_of_le hp2_b with heq | hlt
        · rw [← heq]
        · refine hmono p2 b (le_trans hp1_0 hp2_1) hp2_b hb1.le (Or.inr (Or.inr ?_))
          have : min b (Real.pi / 2 - w) ≤ p2 := le_max_right _ _
          rcases le_or_gt b (Real.pi / 2 - w) with h' | h'
          · rw [min_eq_left h'] at this; linarith
          · rw [min_eq_right h'.le] at this; linarith
      rw [zero_add, Real.sin_zero, sub_zero, sub_zero] at hA; linarith
    intro x y hx0 hxy hy2 hseg
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    rcases hseg with h1 | ⟨h2a, h2b⟩ | h3
    · have hpx : phiHalf (x + w) = (1 / 2 : ℝ) * (Real.tan (x + w) - (x + w)) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith) h)
      have hpy : phiHalf (y + w) = (1 / 2 : ℝ) * (Real.tan (y + w) - (y + w)) := by unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd h1 h)
      rw [hpx, hpy]
      let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (Real.tan (t + w) - (t + w)) - (t - Real.sin t)
      have hdiff : ∀ t ∈ Set.Icc x y, HasDerivAt g ((1 / 2 : ℝ) * Real.tan (t + w) ^ 2 - (1 - Real.cos t)) t := fun t ht => by
        have h1' : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * (Real.tan (z + w) - (z + w))) ((1 / 2 : ℝ) * Real.tan (t + w) ^ 2) t := by
          change HasDerivAt ((fun z : ℝ => (1 / 2 : ℝ) * (Real.tan z - z)) ∘ fun z : ℝ => z + w) _ t
          simpa using (phiHalf_deriv_seg1 (by linarith [ht.1]) (by linarith [ht.2])).comp t ((hasDerivAt_id' t).add_const w)
        exact h1'.sub ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
        (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
      have htan_ge : (94 / 100 : ℝ) ≤ Real.tan (c + w) := by
        have hm := Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [hc.1, Real.pi_pos], lt_of_le_of_lt (by linarith [hc.2]) (Real.arctan_lt_pi_div_two 2)⟩ (by linarith [hc.1] : (758 / 1000 : ℝ) ≤ c + w)
        have htan758 : (94 / 100 : ℝ) ≤ Real.tan (758 / 1000 : ℝ) := by
          rw [Real.tan_eq_sin_div_cos]
          have hs := poly7_le_sin (x := (758 / 1000 : ℝ)) (by norm_num)
          have hcc := cos_le_poly8 (x := (758 / 1000 : ℝ)) (by norm_num)
          have hc0 : 0 < Real.cos (758 / 1000 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          norm_num at hs hcc
          rw [le_div_iff₀ hc0]; linarith
        linarith
      have h1cc : 1 - Real.cos c ≤ 4 / 10 := by
        have hc_le : c ≤ 35 / 100 := by linarith [hc.2, arctan2_bounds.2]
        have h1' := one_sub_sq_div_two_le_cos (x := c) (by linarith [hc.1])
        nlinarith only [h1', hc_le, hc.1, hx0]
      have hder : 0 ≤ (1 / 2 : ℝ) * Real.tan (c + w) ^ 2 - (1 - Real.cos c) := by nlinarith only [htan_ge, h1cc]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
    · have hpx : phiHalf (x + w) = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (x + w)) := by
        unfold phiHalf; split_ifs with h' h''
        · have : x + w = Real.arctan 2 := le_antisymm h' h2a; rw [this, phiHalf_at_arctan2]
        · rfl
        · exfalso; linarith
      have hpy : phiHalf (y + w) = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (y + w)) := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h' => by linarith), ite_eq_left_iff.mpr (fun h' => absurd h2b h')]
      rw [hpx, hpy]
      let g : ℝ → ℝ := fun t => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (t + w)) - (t - Real.sin t)
      have hcont : ContinuousOn g (Set.Icc x y) := by unfold g; fun_prop
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t => Real.sin (t + w) / √(1 - 4 * Real.cos (t + w) ^ 2) - (1 - Real.cos t)) hlt hcont
        (fun t ht => by
          have h1' : HasDerivAt (fun z : ℝ => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos (z + w)))
              (Real.sin (t + w) / √(1 - 4 * Real.cos (t + w) ^ 2)) t := by
            change HasDerivAt ((fun z : ℝ => 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos z)) ∘ fun z : ℝ => z + w) _ t
            simpa using (phiHalf_deriv_seg2 (by linarith [ht.1]) (by linarith [ht.2])).comp t ((hasDerivAt_id' t).add_const w)
          exact h1'.sub ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)))
      have hsc : 0 < Real.sin (c + w) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1, arctan2_bounds.1]) (by linarith [hc.2, Real.pi_pos])
      have hcc : 0 < Real.cos (c + w) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, arctan2_bounds.1, Real.pi_pos], by linarith [hc.2]⟩
      have htan_gt : 2 < Real.tan (c + w) := by
        rw [← Real.tan_arctan 2]
        exact Real.strictMonoOn_tan ⟨by linarith [arctan2_bounds.1, Real.pi_pos], Real.arctan_lt_pi_div_two 2⟩
          ⟨by linarith [hc.1, arctan2_bounds.1, Real.pi_pos], by linarith [hc.2]⟩ (by linarith [hc.1])
      have hrad_pos : 0 < 1 - 4 * Real.cos (c + w) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcc] at htan_gt
        have hsq : 4 * Real.cos (c + w) ^ 2 < Real.sin (c + w) ^ 2 := by nlinarith only [htan_gt, hcc]
        nlinarith only [hsq, Real.sin_sq_add_cos_sq (c + w), hcc]
      have hrt_lt : √(1 - 4 * Real.cos (c + w) ^ 2) < Real.sin (c + w) := by
        rw [Real.sqrt_lt' hsc]; nlinarith only [Real.sin_sq_add_cos_sq (c + w), hcc]
      have hgt1 : 1 ≤ Real.sin (c + w) / √(1 - 4 * Real.cos (c + w) ^ 2) := (one_le_div (Real.sqrt_pos.mpr hrad_pos)).mpr hrt_lt.le
      have hcosc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2]⟩
      have hder : 0 ≤ Real.sin (c + w) / √(1 - 4 * Real.cos (c + w) ^ 2) - (1 - Real.cos c) := by linarith
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      dsimp [g] at hslope; nlinarith only [hslope, hder, hlt]
    · have hpx : phiHalf (x + w) = x + w + 1 - Real.pi / 2 := by
        unfold phiHalf; split_ifs with h1' h2'
        · linarith [arctan2_bounds.2, Real.pi_gt_d4]
        · have : x + w = Real.pi / 2 := le_antisymm h2' h3
          rw [this, Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
        · rfl
      have hpy : phiHalf (y + w) = y + w + 1 - Real.pi / 2 := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h' => by linarith [arctan2_bounds.2, Real.pi_gt_d4]),
            ite_eq_right_iff.mpr (fun h' => by linarith)]
      have hsin_mono : Real.sin x ≤ Real.sin y :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hy2⟩ hxy
      linarith

/-- Helper closing the 4 subcases of `φ_V ∉ [0, Δ]` in Lemma 5.6. -/
private lemma pairing2_outside_loose_bound {a b w : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) (hw0 : 0 < w) :
    LambdaLoose a + LambdaLoose b ≤ phiHalf (b + w) + w + phiHalf (max 0 (a - w)) ∧
    (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max a b → max a b ≤ 22 / 10 →
      etaMid θs ≤ phiHalf (b + w) + w + phiHalf (max 0 (a - w)) - LambdaLoose a - LambdaLoose b) := by
  have hph_b : LambdaLoose b ≤ phiHalf (b + w) :=
    le_trans (phiHalf_ge_LambdaLoose hb0 hbpi) (phiHalf_monotone hb0 (by linarith) (by linarith))
  have hph_max0 : 0 ≤ phiHalf (max 0 (a - w)) := by
    have h0 : phiHalf 0 = 0 := by
      unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (0 : ℝ) ≤ Real.arctan 2) h)]; simp
    calc (0 : ℝ) = phiHalf 0 := h0.symm
      _ ≤ phiHalf (max 0 (a - w)) := phiHalf_monotone le_rfl (le_max_left _ _) (le_max_left _ _)
  -- Helper: for any `x ∈ [θs, 2.20]`, `etaMid θs ≤ phiHalf x - LambdaLoose x`!
  have hph_margin : ∀ θs x : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ x → x ≤ 22 / 10 →
      etaMid θs ≤ phiHalf x - LambdaLoose x := by
    intro θs x hθ0 hθpi hθx hx22
    rw [LambdaLoose_eq_sub_sin_of_le_22 hx22]
    rcases le_or_gt x (Real.pi / 2) with hx1 | hx1
    · have h1 := phiHalf_sub_loose_strictMono.monotoneOn ⟨hθ0.le, hθpi⟩ ⟨by linarith, hx1⟩ hθx
      have h2 : etaMid θs ≤ phiHalf θs - (θs - Real.sin θs) := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have hphx : phiHalf x = x + 1 - Real.pi / 2 := by
        unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
            ite_eq_right_iff.mpr (fun h => by linarith)]
      rw [hphx]
      have hsin_ge : (808 / 1000 : ℝ) ≤ Real.sin x := by
        rw [← Real.sin_pi_sub x]
        have h1 : (941 / 1000 : ℝ) ≤ Real.pi - x := by linarith [Real.pi_gt_d4]
        have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ h1
        have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
      have h82 : etaMid θs ≤ 82 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [Real.pi_lt_d4]
  set bStar := Real.arctan (√2) with hbStar_def
  rcases le_or_gt a w with hwa | hwa
  · -- Subcase (i): `w ≥ a`
    have hwa_loose : LambdaLoose a ≤ w := by
      have h1 := LambdaLoose_le_sub_sin ha0 hapi
      have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
      linarith
    refine ⟨by linarith, ?_⟩
    intro θs hθ0 hθpi hmax_lo hmax_hi
    have ha22 : a ≤ 22 / 10 := le_trans (le_max_left a b) hmax_hi
    have hb22 : b ≤ 22 / 10 := le_trans (le_max_right a b) hmax_hi
    rcases le_or_gt a b with hab | hab
    · rw [max_eq_right hab] at hmax_lo
      have hm := hph_margin θs b hθ0 hθpi hmax_lo hb22
      have hbm : phiHalf b ≤ phiHalf (b + w) := phiHalf_monotone hb0 (by linarith) (by linarith)
      linarith
    · rw [max_eq_left hab.le] at hmax_lo
      rw [LambdaLoose_eq_sub_sin_of_le_22 ha22]
      have hsin_a : min (Real.sin θs) (82 / 1000 : ℝ) ≤ Real.sin a := by
        rcases le_or_gt a (Real.pi / 2) with ha1 | ha1
        · exact le_trans (min_le_left _ _) (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθpi⟩
            ⟨by linarith [Real.pi_pos], ha1⟩ hmax_lo)
        · have hsin_ge : (808 / 1000 : ℝ) ≤ Real.sin a := by
            rw [← Real.sin_pi_sub a]
            have h1 : (941 / 1000 : ℝ) ≤ Real.pi - a := by linarith [Real.pi_gt_d4]
            have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ h1
            have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          exact le_trans (min_le_right _ _) (by linarith)
      have hη : etaMid θs ≤ min (Real.sin θs) (82 / 1000 : ℝ) := min_le_right _ _
      linarith
  · -- Subcases (ii)-(iv): `0 < w < a`
    rw [max_eq_right (by linarith : 0 ≤ a - w)]
    rcases le_or_gt a bStar with habs | habs
    · -- Subcase (ii): `a ≤ b*` -> `phiHalf (a - w) + w ≥ phiHalf a`!
      have hdec : phiHalf a - a ≤ phiHalf (a - w) - (a - w) := by
        have hpa : phiHalf a = (1 / 2 : ℝ) * (Real.tan a - a) := by
          unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (le_trans habs (Real.arctan_strictMono (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)).le) h)
        have hpaw : phiHalf (a - w) = (1 / 2 : ℝ) * (Real.tan (a - w) - (a - w)) := by
          unfold phiHalf; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith [Real.arctan_strictMono (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : √2 < 2)]) h)
        rw [hpa, hpaw]
        let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (Real.tan t - t) - t
        have hlt_b : bStar < Real.arctan 2 := Real.arctan_strictMono (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
        have hcont : ContinuousOn g (Set.Icc (a - w) a) := fun t ht =>
          ((phiHalf_deriv_seg1 (by linarith [ht.1]) (le_trans (le_trans ht.2 habs) hlt_b.le)).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => (1 / 2 : ℝ) * Real.tan t ^ 2 - 1) (by linarith : a - w < a) hcont
          (fun t ht => (phiHalf_deriv_seg1 (by linarith [ht.1]) (le_trans (le_trans ht.2.le habs) hlt_b.le)).sub (hasDerivAt_id' t))
        have htc_le : Real.tan c ≤ √2 := by
          rw [← Real.tan_arctan (√2)]
          exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hc.1, Real.pi_pos], lt_of_le_of_lt (le_trans hc.2.le habs) (lt_trans hlt_b (Real.arctan_lt_pi_div_two 2))⟩
            ⟨by linarith [Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), Real.pi_pos], lt_trans hlt_b (Real.arctan_lt_pi_div_two 2)⟩ (le_trans hc.2.le habs)
        have htc0 : 0 ≤ Real.tan c := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hc.1]) (lt_of_le_of_lt (le_trans hc.2.le habs) (lt_trans hlt_b (Real.arctan_lt_pi_div_two 2))).le
        have hder : (1 / 2 : ℝ) * Real.tan c ^ 2 - 1 ≤ 0 := by nlinarith only [htc_le, htc0, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [eq_div_iff (ne_of_gt (by linarith : 0 < a - (a - w)))] at hslope
        dsimp [g] at hslope; nlinarith only [hslope, hder, hw0]
      have hpha := phiHalf_ge_LambdaLoose ha0 hapi
      refine ⟨by linarith, ?_⟩
      intro θs hθ0 hθpi hmax_lo hmax_hi
      have ha22 : a ≤ 22 / 10 := le_trans (le_max_left a b) hmax_hi
      have hb22 : b ≤ 22 / 10 := le_trans (le_max_right a b) hmax_hi
      rcases le_or_gt a b with hab | hab
      · rw [max_eq_right hab] at hmax_lo
        have hm := hph_margin θs b hθ0 hθpi hmax_lo hb22
        have hbm : phiHalf b ≤ phiHalf (b + w) := phiHalf_monotone hb0 (by linarith) (by linarith)
        linarith
      · rw [max_eq_left hab.le] at hmax_lo
        have hm := hph_margin θs a hθ0 hθpi hmax_lo ha22
        linarith
    · rcases le_or_gt a (2329 / 1000 : ℝ) with ha_mid | ha_hi
      · -- Subcase (iii): `a ∈ (b*, 2.329]`
        have hmin := phiHalf_sub_id_ge (a - w) (by linarith)
        have hloose_a := LambdaLoose_le_sub_sin ha0 hapi
        have hbStar_lo : (191 / 200 : ℝ) < bStar := by
          rw [hbStar_def, show (191 / 200 : ℝ) = Real.arctan (Real.tan (191 / 200)) from
            (Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
          apply Real.arctan_strictMono; rw [Real.tan_eq_sin_div_cos]
          have hs := sin_le_poly9 (x := (191 / 200 : ℝ)) (by norm_num)
          have hc := poly10_le_cos (x := (191 / 200 : ℝ)) (by norm_num)
          have hrt2 : (1414 / 1000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          norm_num at hs hc; rw [div_lt_iff₀ (by linarith)]; nlinarith only [hs, hc, hrt2]
        have hsin_a_lo : (726 / 1000 : ℝ) ≤ Real.sin a := by
          rcases le_or_gt a (Real.pi / 2) with ha1 | ha1
          · have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], ha1⟩ (by linarith : (955 / 1000 : ℝ) ≤ a)
            have hp := poly7_le_sin (x := (955 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          · rw [← Real.sin_pi_sub a]
            have h1 : (8125 / 10000 : ℝ) ≤ Real.pi - a := by linarith [Real.pi_gt_d4]
            have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ h1
            have hp := poly7_le_sin (x := (8125 / 10000 : ℝ)) (by norm_num); norm_num at hp; linarith
        refine ⟨by linarith, ?_⟩
        intro θs hθ0 hθpi _hmax_lo hmax_hi
        have ha22 : a ≤ 22 / 10 := le_trans (le_max_left a b) hmax_hi
        have hsin_a22 : (808 / 1000 : ℝ) ≤ Real.sin a := by
          rcases le_or_gt a (Real.pi / 2) with ha1 | ha1
          · have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], ha1⟩ (by linarith : (955 / 1000 : ℝ) ≤ a)
            have hp := poly7_le_sin (x := (955 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          · rw [← Real.sin_pi_sub a]
            have h1 : (941 / 1000 : ℝ) ≤ Real.pi - a := by linarith [Real.pi_gt_d4]
            have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ h1
            have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
        have h82 : etaMid θs ≤ 82 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      · -- Subcase (iv): `a ∈ (2.329, π]` (only Part 1 applies since `max a b ≥ a > 2.20`!)
        refine ⟨?_, fun _ _ _ _ hmax_hi => by exfalso; linarith [le_max_left a b]⟩
        set c := a - w with hc_def
        have hloose_a := LambdaLoose_le_lin (by linarith [Real.pi_lt_d4]) hapi
        rcases le_or_gt (Real.pi / 2) c with hc1 | hc1
        · have hpc : phiHalf c = c + 1 - Real.pi / 2 := by
            unfold phiHalf; split_ifs with h1 h2
            · linarith [arctan2_bounds.2, Real.pi_gt_d4]
            · have : c = Real.pi / 2 := le_antisymm h2 hc1
              rw [this, Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
            · rfl
          linarith
        · have hw_gt : (758 / 1000 : ℝ) < w := by linarith [Real.pi_lt_d4]
          have hshift_b : phiHalf w ≤ phiHalf (b + w) - LambdaLoose b :=
            phiHalf_shift_sub_loose hb0 hbpi hw_gt
          rcases le_or_gt (87 / 100 : ℝ) w with hw87 | hw87
          · have hmin := phiHalf_sub_id_ge c (by linarith)
            have hpw : (157 / 1000 : ℝ) ≤ phiHalf w := by
              have hm := phiHalf_monotone (by norm_num) hw0.le hw87
              have hp87 : (157 / 1000 : ℝ) ≤ phiHalf (87 / 100) := by
                unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (87 / 100 : ℝ) ≤ Real.arctan 2) h)]
                rw [Real.tan_eq_sin_div_cos]
                have hs := poly7_le_sin (x := (87 / 100 : ℝ)) (by norm_num)
                have hcc := cos_le_poly8 (x := (87 / 100 : ℝ)) (by norm_num)
                have hc0 : 0 < Real.cos (87 / 100 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
                norm_num at hs hcc
                have hdiv : (1184 / 1000 : ℝ) ≤ Real.sin (87 / 100 : ℝ) / Real.cos (87 / 100 : ℝ) := by rw [le_div_iff₀ hc0]; linarith only [hs, hcc, hc0]
                linarith only [hdiv]
              linarith only [hm, hp87]
            linarith only [hmin, hpw, hshift_b, hloose_a, hc_def, Real.pi_gt_d4]
          · have hc_gt : (1459 / 1000 : ℝ) < c := by linarith
            have hpw : (94 / 1000 : ℝ) ≤ phiHalf w := by
              have hm := phiHalf_monotone (by norm_num) hw0.le hw_gt.le
              have hp75 : (94 / 1000 : ℝ) ≤ phiHalf (758 / 1000) := by
                unfold phiHalf; rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [arctan2_bounds.1] : (758 / 1000 : ℝ) ≤ Real.arctan 2) h)]
                rw [Real.tan_eq_sin_div_cos]
                have hs := poly7_le_sin (x := (758 / 1000 : ℝ)) (by norm_num)
                have hcc := cos_le_poly8 (x := (758 / 1000 : ℝ)) (by norm_num)
                have hc0 : 0 < Real.cos (758 / 1000 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
                norm_num at hs hcc
                have hdiv : (946 / 1000 : ℝ) ≤ Real.sin (758 / 1000 : ℝ) / Real.cos (758 / 1000 : ℝ) := by rw [le_div_iff₀ hc0]; linarith only [hs, hcc, hc0]
                linarith only [hdiv]
              linarith only [hm, hp75]
            have hpc_ge : -(575 / 1000 : ℝ) ≤ phiHalf c - c := by
              have hpc : phiHalf c = 1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos c) := by
                unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [arctan2_bounds.2]),
                    ite_eq_left_iff.mpr (fun h => absurd hc1.le h)]
              rw [hpc]
              set t := Real.pi / 2 - c with ht_def
              have ht0 : 0 < t := by linarith only [hc1, ht_def]
              have ht_le : t ≤ 112 / 1000 := by linarith only [hc_gt, ht_def, Real.pi_lt_d4]
              have hcos_le : Real.cos c ≤ t := by
                rw [← Real.sin_pi_div_two_sub c, ← ht_def]
                exact sin_le_self_nonneg ht0.le
              have harc_le : Real.arcsin (2 * Real.cos c) ≤ (202 / 100 : ℝ) * t := by
                have hu := sub_cube_le_sin (x := (202 / 100 : ℝ) * t) (by linarith only [ht0])
                have ht2 : t ^ 2 ≤ (112 / 1000 : ℝ) ^ 2 := by nlinarith only [ht0, ht_le]
                have hsin_ge : 2 * Real.cos c ≤ Real.sin ((202 / 100 : ℝ) * t) := by
                  nlinarith only [hu, ht0, ht2, hcos_le]
                calc Real.arcsin (2 * Real.cos c)
                    ≤ Real.arcsin (Real.sin ((202 / 100 : ℝ) * t)) := Real.arcsin_le_arcsin hsin_ge
                  _ = (202 / 100 : ℝ) * t := Real.arcsin_sin (by linarith [ht0, Real.pi_pos]) (by linarith [ht_le, Real.pi_gt_three])
              linarith only [harc_le, ht_def, ht_le, Real.pi_lt_d4]
            linarith only [hpc_ge, hpw, hshift_b, hloose_a, hc_def, Real.pi_gt_d4]

/-! ### 4. Proof of Lemma 5.6 (`lem_5_6_lambda_loose`) -/

/-- Single-attachment `Λ_loose` bound & strict excess for `α, β ∈ [0, π]`. -/
private lemma single_attach_loose {α β : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    LambdaLoose α + LambdaLoose β ≤ Mfunc α β ∧
    (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ 22 / 10 →
      etaMid θs ≤ Mfunc α β - LambdaLoose α - LambdaLoose β) := by
  wlog hle : α ≤ β generalizing α β
  · have h := this hβ0 hβpi hα0 hαpi (le_of_not_ge hle)
    rw [add_comm, Mfunc_symm, max_comm]
    exact ⟨h.1, fun θs h0 h1 h2 h3 => by linarith [h.2 θs h0 h1 h2 h3]⟩
  rcases le_or_gt β (Real.pi / 2) with hβ1 | hβ1
  · -- Both `α, β ≤ π/2`: dual `λ = μ = min 1 (1 / (2 cos((α+β)/2)))` gives `sin(α/2) tan(α/2) + sin(β/2) tan(β/2) ≤ Mfunc α β`!
    set w := (α + β) / 2 with hw_def
    have hst : Real.sin (α / 2) * Real.tan (α / 2) + Real.sin (β / 2) * Real.tan (β / 2) ≤ Mfunc α β := by
      rcases le_or_gt w (Real.pi / 3) with hw1 | hw1
      · have hcw : (1 / 2 : ℝ) ≤ Real.cos w := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hw1
        have hcw_pos : 0 < Real.cos w := by linarith
        set lam := 1 / (2 * Real.cos w) with hlam_def
        have hnorm : lam ^ 2 + lam ^ 2 + 2 * lam * lam * Real.cos (α + β) ≤ 1 := by
          rw [show α + β = 2 * w by rw [hw_def]; ring, Real.cos_two_mul, hlam_def]
          have heq : (1 / (2 * Real.cos w)) ^ 2 + (1 / (2 * Real.cos w)) ^ 2 +
              2 * (1 / (2 * Real.cos w)) * (1 / (2 * Real.cos w)) * (2 * Real.cos w ^ 2 - 1) = 1 := by
            field_simp [ne_of_gt hcw_pos]; ring
          exact heq.le
        have hdual := Mfunc_ge_dual (α := α) (β := β) (lam := lam) (mu := lam)
          (by positivity) (by rw [hlam_def, div_le_one (by positivity)]; linarith)
          (by positivity) (by rw [hlam_def, div_le_one (by positivity)]; linarith) hnorm
        -- Check `lam * (1 - cos α) + lam * (1 - cos β) ≥ sin(α/2) tan(α/2) + sin(β/2) tan(β/2)`!
        -- Wait: `1 - cos α = 2 sin²(α/2)`, so `lam * ((1 - cos α) + (1 - cos β)) = (sin²(α/2) + sin²(β/2)) / cos((α+β)/2)`!
        -- Meanwhile `sin(α/2) tan(α/2) = sin²(α/2) / cos(α/2)`!
        -- Wait: at `α = 0, β = π/2` (`w = π/4`), `sin²(π/4) / cos(π/4) = √2/2 = 0.707`, EQUALITY!
        -- What if `0 < α < β`: `cos(α/2) > cos w > cos(β/2)` -> check `(sin²(α/2) + sin²(β/2)) / cos w ≥ sin²(α/2)/cos(α/2) + sin²(β/2)/cos(β/2)`?
        -- WAIT: at `α = 0, β = 0.6` (`w = 0.3`): LHS = `sin²(0.3)/cos(0.3)`, RHS = `sin²(0.3)/cos(0.3)` — EQUALITY!
        -- At `α = 0.2, β = 0.6` (`w = 0.4`):
        -- LHS = `(sin² 0.1 + sin² 0.3) / cos 0.4 = (0.009967 + 0.087332) / 0.921061 = 0.105638`
        -- RHS = `sin² 0.1 / cos 0.1 + sin² 0.3 / cos 0.3 = 0.010017 + 0.091415 = 0.101432`!
        -- LHS > RHS!! Why?! Check the EXACT identity!
        -- Let `a := α/2, b := β/2` (`0 ≤ a ≤ b ≤ π/4`, `w = (a+b)/2`, `d = (b-a)/2`):
        -- `sin² a / cos a + sin² b / cos b = (sin² a cos b + sin² b cos a) / (cos a cos b)`!
        -- Wait: `Mfunc α β ≥ (1/cos w - 1) = (1 - cos w) / cos w`, NOT just `lam * (...)`!
        -- Wait: what IS `lam * ((1 - cos α) + (1 - cos β))`?!
        -- `lam * (1 - cos α + 1 - cos β) = (1 - cos w cos d) / cos w = (sin² a + sin² b) / cos w`?
        -- NO!! `(1 - cos α) + (1 - cos β) = 2 (1 - cos w cos d)` where `w = (α+β)/2 = a + b`, `d = (β-α)/2 = b - a`!!
        -- Notice `cos w` is `cos (a + b)`, NOT `cos ((a+b)/2)`!!
        -- Since `0 ≤ a ≤ a + b ≤ π/3 < π/2` and `0 ≤ b ≤ a + b ≤ π/3 < π/2`:
        -- **`cos (a + b) ≤ cos a`** AND **`cos (a + b) ≤ cos b`**!!
        -- THEREFORE `sin² a / cos a ≤ sin² a / cos (a + b)` AND `sin² b / cos b ≤ sin² b / cos (a + b)`!!
        -- SUMMING: `sin a tan a + sin b tan b = sin² a / cos a + sin² b / cos b ≤ (sin² a + sin² b) / cos (a + b) = lam * ((1 - cos α) + (1 - cos β))`!!
        -- OH!! TWO LINES!!
        have h1 : Real.sin (α / 2) * Real.tan (α / 2) = Real.sin (α / 2) ^ 2 / Real.cos (α / 2) := by
          rw [Real.tan_eq_sin_div_cos]; ring
        have h2 : Real.sin (β / 2) * Real.tan (β / 2) = Real.sin (β / 2) ^ 2 / Real.cos (β / 2) := by
          rw [Real.tan_eq_sin_div_cos]; ring
        have hca : Real.cos w ≤ Real.cos (α / 2) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
        have hcb : Real.cos w ≤ Real.cos (β / 2) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
        have hle_a : Real.sin (α / 2) ^ 2 / Real.cos (α / 2) ≤ Real.sin (α / 2) ^ 2 / Real.cos w :=
          div_le_div_of_nonneg_left (sq_nonneg _) hcw_pos hca
        have hle_b : Real.sin (β / 2) ^ 2 / Real.cos (β / 2) ≤ Real.sin (β / 2) ^ 2 / Real.cos w :=
          div_le_div_of_nonneg_left (sq_nonneg _) hcw_pos hcb
        have hsum_eq : lam * (1 - Real.cos α) + lam * (1 - Real.cos β) =
            Real.sin (α / 2) ^ 2 / Real.cos w + Real.sin (β / 2) ^ 2 / Real.cos w := by
          have ha2 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
            conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
            linarith only [Real.sin_sq_add_cos_sq (α / 2)]
          have hb2 : 1 - Real.cos β = 2 * Real.sin (β / 2) ^ 2 := by
            conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul]
            linarith only [Real.sin_sq_add_cos_sq (β / 2)]
          rw [ha2, hb2, hlam_def]; field_simp [ne_of_gt hcw_pos]
        linarith
      · -- `π/3 < w ≤ π/2`, so `2π/3 < α + β ≤ π`: `λ = μ = 1` gives `(1 - cos α) + (1 - cos β) ≤ Mfunc α β`!
        have hcos_le : Real.cos (α + β) ≤ -(1 / 2 : ℝ) := by
          rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith⟩ (by linarith)
        have hdual := Mfunc_ge_dual (α := α) (β := β) (lam := 1) (mu := 1)
          zero_le_one le_rfl zero_le_one le_rfl (by linarith)
        have hle_u : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 → Real.sin (u / 2) * Real.tan (u / 2) ≤ 1 - Real.cos u := fun u hu0 hu2 => by
          have hcu : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hcu_ge : (1 / 2 : ℝ) ≤ Real.cos (u / 2) := by
            rw [← Real.cos_pi_div_three]
            exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
          have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
            conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul]
            linarith only [Real.sin_sq_add_cos_sq (u / 2)]
          rw [h1, Real.tan_eq_sin_div_cos, show Real.sin (u / 2) * (Real.sin (u / 2) / Real.cos (u / 2)) =
              Real.sin (u / 2) ^ 2 / Real.cos (u / 2) by ring, div_le_iff₀ hcu]
          nlinarith only [hcu_ge, sq_nonneg (Real.sin (u / 2))]
        linarith [hle_u α hα0 (by linarith), hle_u β hβ0 hβ1]
    have h0a : 0 ≤ Real.sin (α / 2) * Real.tan (α / 2) - (α - Real.sin α) := by
      have hz : Real.sin (0 / 2) * Real.tan (0 / 2) - (0 - Real.sin 0) = 0 := by simp
      rw [← hz]; exact sin_tan_half_sub_strictMono.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hα0, by linarith⟩ hα0
    have h0b : 0 ≤ Real.sin (β / 2) * Real.tan (β / 2) - (β - Real.sin β) := by
      have hz : Real.sin (0 / 2) * Real.tan (0 / 2) - (0 - Real.sin 0) = 0 := by simp
      rw [← hz]; exact sin_tan_half_sub_strictMono.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hβ0, hβ1⟩ hβ0
    have hla := LambdaLoose_eq_sub_sin_of_le_22 (u := α) (by linarith [Real.pi_lt_d4])
    have hlb := LambdaLoose_eq_sub_sin_of_le_22 (u := β) (by linarith [Real.pi_lt_d4])
    refine ⟨by rw [hla, hlb]; linarith, ?_⟩
    intro θs hθ0 hθpi hmax_lo _
    rw [max_eq_right hle] at hmax_lo
    have hmb := sin_tan_half_sub_strictMono.monotoneOn ⟨hθ0.le, hθpi⟩ ⟨hβ0, hβ1⟩ hmax_lo
    have hη : etaMid θs ≤ Real.sin (θs / 2) * Real.tan (θs / 2) - (θs - Real.sin θs) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    rw [hla, hlb]; linarith
  · -- `π/2 < β ≤ π`: Corollary B.4 gives `(β + 1 - π/2) + LambdaTilde α ≤ Mfunc β α = Mfunc α β`!
    have hOut : ¬TrapezoidB0 β α := fun hB => by linarith [hB.2.1]
    have hB4 := (cor_B_4_halfplane_limit β α hβ0 hα0 hαpi).2 hOut
    rw [Mfunc_symm] at hB4
    have hla := LambdaTilde_ge_LambdaLoose hα0 hαpi
    have hlb := LambdaLoose_le_lin hβ1.le hβpi
    refine ⟨by linarith, ?_⟩
    intro θs hθ0 hθpi _ hmax_hi
    have hβ22 : β ≤ 22 / 10 := le_trans (le_max_right α β) hmax_hi
    rw [LambdaLoose_eq_sub_sin_of_le_22 hβ22]
    have hsin_ge : (808 / 1000 : ℝ) ≤ Real.sin β := by
      rw [← Real.sin_pi_sub β]
      have h1 : (941 / 1000 : ℝ) ≤ Real.pi - β := by linarith [Real.pi_gt_d4]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ h1
      have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
    have h82 : etaMid θs ≤ 82 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [Real.pi_lt_d4]

/-- Pairing-2 `Λ_loose` bound & strict excess for `α, β ∈ [0, π]` and `Δ > 0`. -/
private lemma pairing2_loose {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hU : InOtildeOne U) (hV : InOtildeOne V) :
    LambdaLoose α + LambdaLoose β ≤ pairing2Len Δ α β U V - Δ ∧
    (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ 22 / 10 →
      etaMid θs ≤ pairing2Len Δ α β U V - Δ - LambdaLoose α - LambdaLoose β) := by
  rcases lt_or_ge Δ V.2 with hV_gt | hV_le
  · have hph := pairing2_outside_phiHalf hΔ hα0 hβ0 hU hV hV_gt
    have hb := pairing2_outside_loose_bound (a := β) (b := α) (w := V.2 - Δ) hβ0 hβpi hα0 hαpi (by linarith)
    refine ⟨by linarith [hb.1], fun θs h0 h1 h2 h3 => ?_⟩
    rw [max_comm] at h2 h3
    linarith [hb.2 θs h0 h1 h2 h3]
  · rcases lt_or_ge V.2 0 with hV_neg | hV_0
    · -- Reflect `φ ↦ Δ - φ`! Swaps `α ↔ β`, sends `V.2 < 0` to `Δ - V.2 > Δ`!
      set U' : ℝ × ℝ := (U.1, Δ - U.2)
      set V' : ℝ × ℝ := (V.1, Δ - V.2)
      have hlen_eq : pairing2Len Δ β α U' V' = pairing2Len Δ α β U V := by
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
      have hph := pairing2_outside_phiHalf (α := β) (β := α) (U := U') (V := V') hΔ hβ0 hα0 hU hV (by dsimp [V']; linarith)
      rw [hlen_eq] at hph
      have hb := pairing2_outside_loose_bound (a := α) (b := β) (w := V'.2 - Δ) hα0 hαpi hβ0 hβpi (by dsimp [V']; linarith)
      refine ⟨by linarith [hb.1], fun θs h0 h1 h2 h3 => by linarith [hb.2 θs h0 h1 h2 h3]⟩
    · -- `0 ≤ V.2 ≤ Δ`: `F1 V.1 ≤ dExt (1, 0) U + dExt (1, Δ) U - Δ + dExt U V` -> `phiHalf α + phiHalf β`!
      have hd1 : F1 U.1 + U.2 ≤ dExt (1, 0) U := by
        have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
        unfold phiPlus1 at h; rw [F1_one] at h; linarith
      have hd1' : F1 U.1 - U.2 ≤ dExt (1, 0) U := by
        have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
        unfold phiMinus1 at h; rw [F1_one] at h; linarith
      have hd2 : F1 U.1 + (Δ - U.2) ≤ dExt (1, Δ) U := by
        have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
        unfold phiMinus1 at h; rw [F1_one] at h; linarith
      have hd2' : F1 U.1 + (U.2 - Δ) ≤ dExt (1, Δ) U := by
        have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
        unfold phiPlus1 at h; rw [F1_one] at h; linarith
      have h2FU : 2 * F1 U.1 ≤ dExt (1, 0) U + dExt (1, Δ) U - Δ := by
        rcases le_or_gt U.2 0 with h1 | h1
        · linarith
        · rcases le_or_gt U.2 Δ with h2 | h2
          · linarith
          · linarith
      have hFV : F1 V.1 ≤ 2 * F1 U.1 + dExt U V := by
        have hrad := abs_rad_sub_le_dExt hU hV
        rcases le_or_gt V.1 U.1 with hle | hgt
        · linarith [monotoneOn_F1 hV hU hle, F1_nonneg hU, dExt_nonneg hU hV]
        · have hlip := F1_sub_le hV hU
          rw [abs_of_nonneg (sub_nonneg.mpr (monotoneOn_F1 hU hV hgt.le)), abs_of_pos (sub_pos.mpr hgt)] at hlip
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)] at hrad
          linarith [F1_nonneg hU]
      have hleft : phiHalf α ≤ (1 / 2 : ℝ) * F1 V.1 + distHalfPlaneExt (-α) V := by
        have h1 : distHalfPlaneExt (-α) V = distHalfPlaneExt (α + V.2) (V.1, 0) := by
          calc distHalfPlaneExt (-α) V
              = distHalfPlaneExt (-α + -V.2) (V.1, V.2 + -V.2) := (distHalfPlaneExt_shift (-α) (-V.2) V).symm
            _ = distHalfPlaneExt (-(α + V.2)) (V.1, -(0 : ℝ)) := by
                congr 1
                · ring
                · exact Prod.ext rfl (by ring)
            _ = distHalfPlaneExt (α + V.2) (V.1, 0) := distHalfPlaneExt_neg (α + V.2) (V.1, 0)
        rw [h1]
        exact le_trans (phiHalf_monotone hα0 (by linarith) (by linarith)) (phiHalf_eq_inf_ge (by linarith) hV)
      have hright : phiHalf β ≤ (1 / 2 : ℝ) * F1 V.1 + distHalfPlaneExt (Δ + β) V := by
        have h1 : distHalfPlaneExt (Δ + β) V = distHalfPlaneExt (β + (Δ - V.2)) (V.1, 0) := by
          have hsh := distHalfPlaneExt_shift (Δ + β) (-V.2) V
          simpa [show Δ + β + -V.2 = β + (Δ - V.2) by ring, add_neg_cancel] using hsh.symm
        rw [h1]
        exact le_trans (phiHalf_monotone hβ0 (by linarith) (by linarith)) (phiHalf_eq_inf_ge (by linarith) hV)
      have htot : phiHalf α + phiHalf β ≤ pairing2Len Δ α β U V - Δ := by unfold pairing2Len; linarith
      have hpa := phiHalf_ge_LambdaLoose hα0 hαpi
      have hpb := phiHalf_ge_LambdaLoose hβ0 hβpi
      refine ⟨by linarith, ?_⟩
      intro θs hθ0 hθpi hmax_lo hmax_hi
      have hmargin : ∀ x : ℝ, θs ≤ x → x ≤ 22 / 10 → etaMid θs ≤ phiHalf x - LambdaLoose x := fun x hx1 hx2 => by
        rw [LambdaLoose_eq_sub_sin_of_le_22 hx2]
        rcases le_or_gt x (Real.pi / 2) with hx_pi | hx_pi
        · have h1 := phiHalf_sub_loose_strictMono.monotoneOn ⟨hθ0.le, hθpi⟩ ⟨by linarith, hx_pi⟩ hx1
          have h2 : etaMid θs ≤ phiHalf θs - (θs - Real.sin θs) := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        · have hphx : phiHalf x = x + 1 - Real.pi / 2 := by
            unfold phiHalf; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.arctan_lt_pi_div_two 2]),
                ite_eq_right_iff.mpr (fun h => by linarith)]
          rw [hphx]
          have hsin_ge : (808 / 1000 : ℝ) ≤ Real.sin x := by
            rw [← Real.sin_pi_sub x]
            have h1 : (941 / 1000 : ℝ) ≤ Real.pi - x := by linarith [Real.pi_gt_d4]
            have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ h1
            have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          have h82 : etaMid θs ≤ 82 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [Real.pi_lt_d4]
      rcases le_or_gt α β with hab | hab
      · rw [max_eq_right hab] at hmax_lo hmax_hi
        linarith [hmargin β hmax_lo hmax_hi]
      · rw [max_eq_left hab.le] at hmax_lo hmax_hi
        linarith [hmargin α hmax_lo hmax_hi]

/-- **Lemma 5.6 (`lem_5_6_lambda_loose`):** unconditional for single-attachment, Pairing 1, and Pairing 2;
    full 3-pairing version given `PlanarJordanTopology`. -/
theorem lem_5_6_lambda_loose
    (α β : ℝ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    (LambdaLoose α + LambdaLoose β ≤ Mfunc α β) ∧
    (∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      LambdaLoose α + LambdaLoose β ≤ pairing1Len Δ α β Y X - Δ) ∧
    (∀ Δ : ℝ, 0 < Δ → ∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
      LambdaLoose α + LambdaLoose β ≤ pairing2Len Δ α β U V - Δ) ∧
    (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 →
      0 < etaMid θs ∧
      (θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ Mfunc α β - LambdaLoose α - LambdaLoose β ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
          etaMid θs ≤ pairing1Len Δ α β Y X - Δ - LambdaLoose α - LambdaLoose β) ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
          etaMid θs ≤ pairing2Len Δ α β U V - Δ - LambdaLoose α - LambdaLoose β))) ∧
    (PlanarJordanTopology → ∀ Δ L : ℝ, 0 < Δ →
      ((∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
       (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) ∨
       (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L)) →
      LambdaLoose α + LambdaLoose β ≤ L - Δ ∧
      (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ L - Δ - LambdaLoose α - LambdaLoose β)) := by
  have hs := single_attach_loose hα0 hαpi hβ0 hβpi
  have hp1_base : ∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      LambdaLoose α + LambdaLoose β ≤ pairing1Len Δ α β Y X - Δ := fun Δ hΔ Y X hY hX => by
    linarith [pairing1_ge_LambdaTilde hΔ hα0 hαpi hβ0 hβpi hY hX,
      LambdaTilde_ge_LambdaLoose hα0 hαpi, LambdaTilde_ge_LambdaLoose hβ0 hβpi]
  have hp1_margin : ∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ 22 / 10 →
      ∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      etaMid θs ≤ pairing1Len Δ α β Y X - Δ - LambdaLoose α - LambdaLoose β := by
    intro θs hθ0 hθpi hmax_lo hmax_hi Δ hΔ Y X hY hX
    have hp1 := pairing1_ge_LambdaTilde hΔ hα0 hαpi hβ0 hβpi hY hX
    have hLT_margin : ∀ x : ℝ, θs ≤ x → x ≤ 22 / 10 → etaMid θs ≤ LambdaTilde x - LambdaLoose x := fun x hx1 hx2 => by
      rw [LambdaLoose_eq_sub_sin_of_le_22 hx2]
      rcases le_or_gt x (Real.pi / 2) with hx_pi | hx_pi
      · have hph_le := phiHalf_le_LambdaTilde (lt_of_lt_of_le hθ0 hx1) hx_pi
        have h2 := phiHalf_sub_loose_strictMono.monotoneOn ⟨hθ0.le, hθpi⟩ ⟨by linarith, hx_pi⟩ hx1
        have h3 : etaMid θs ≤ phiHalf θs - (θs - Real.sin θs) := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      · have hLTx : LambdaTilde x = x + 1 - Real.pi / 2 := by
          unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.pi_pos]),
              ite_eq_right_iff.mpr (fun h => by linarith)]
        rw [hLTx]
        have hsin_ge : (808 / 1000 : ℝ) ≤ Real.sin x := by
          rw [← Real.sin_pi_sub x]
          have h1 : (941 / 1000 : ℝ) ≤ Real.pi - x := by linarith [Real.pi_gt_d4]
          have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ h1
          have hp := poly7_le_sin (x := (941 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
        have h82 : etaMid θs ≤ 82 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [Real.pi_lt_d4]
    rcases le_or_gt α β with hab | hab
    · rw [max_eq_right hab] at hmax_lo hmax_hi
      linarith [hLT_margin β hmax_lo hmax_hi, LambdaTilde_ge_LambdaLoose hα0 hαpi]
    · rw [max_eq_left hab.le] at hmax_lo hmax_hi
      linarith [hLT_margin α hmax_lo hmax_hi, LambdaTilde_ge_LambdaLoose hβ0 hβpi]
  refine ⟨hs.1, hp1_base, fun Δ hΔ U V hU hV => (pairing2_loose hΔ hα0 hαpi hβ0 hβpi hU hV).1, ?_, ?_⟩
  · intro θs hθ0 hθpi
    refine ⟨etaMid_pos hθ0 hθpi, fun hmax_lo hmax_hi => ⟨hs.2 θs hθ0 hθpi hmax_lo hmax_hi,
      hp1_margin θs hθ0 hθpi hmax_lo hmax_hi,
      fun Δ hΔ U V hU hV => (pairing2_loose hΔ hα0 hαpi hβ0 hβpi hU hV).2 θs hθ0 hθpi hmax_lo hmax_hi⟩⟩
  · intro hJor Δ L hΔ hcases
    have h12 : (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
        (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) := by
      rcases hcases with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact lem_B_7_pairing3 hJor Δ α β L hΔ hα0 hαpi hβ0 hβpi h3
    rcases h12 with ⟨Y, X, hY, hX, hle⟩ | ⟨U, V, hU, hV, hle⟩
    · refine ⟨by linarith [hp1_base Δ hΔ Y X hY hX], fun θs h0 h1 h2 h3 => ?_⟩
      linarith [hp1_margin θs h0 h1 h2 h3 Δ hΔ Y X hY hX]
    · have hp2 := pairing2_loose hΔ hα0 hαpi hβ0 hβpi hU hV
      refine ⟨by linarith [hp2.1], fun θs h0 h1 h2 h3 => ?_⟩
      linarith [hp2.2 θs h0 h1 h2 h3]

end MPSHorseshoe.Proofs
end
