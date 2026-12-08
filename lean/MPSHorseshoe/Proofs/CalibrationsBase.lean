/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.HorseshoeGeom

/-!
# Universal Exterior Cover Metric and Global Involute Calibrations (Foundations)

Pure Lean proofs for:
- Basic identities for `unitPt`, `projExt`, `gammaRad`, `F1`, `R1Val`, `r1Val`, `alphaStar`, `halfG1`, `t1Star`;
- Global `1`-Lipschitz bounds for `phiPlus1`, `phiMinus1`, `psiMinus1`, `psiPlus1`;
- Exact triangle inequality `dExt_triangle` on `Ω̃_1 = [1, ∞) × ℝ`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Basic Geometry of `unitPt`, `projExt`, `gammaRad`, `F1` -/

lemma unitPt_re (θ : ℝ) : (unitPt θ).re = Real.cos θ := rfl
lemma unitPt_im (θ : ℝ) : (unitPt θ).im = Real.sin θ := rfl

lemma projExt_re (X : ℝ × ℝ) : (projExt X).re = X.1 * Real.cos X.2 := by
  simp [projExt, unitPt]

lemma projExt_im (X : ℝ × ℝ) : (projExt X).im = X.1 * Real.sin X.2 := by
  simp [projExt, unitPt]

lemma norm_unitPt (θ : ℝ) : ‖unitPt θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, unitPt_re, unitPt_im]
  have h : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, Real.sqrt_one]

lemma norm_projExt {X : ℝ × ℝ} (hX : 0 ≤ X.1) : ‖projExt X‖ = X.1 := by
  simp [projExt, Real.norm_of_nonneg hX, norm_unitPt]

lemma norm_sub_projExt_sq (X Y : ℝ × ℝ) :
    ‖projExt X - projExt Y‖ ^ 2 =
      X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos (X.2 - Y.2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq X.2, Real.sin_sq_add_cos_sq Y.2]

lemma norm_sub_projExt (X Y : ℝ × ℝ) :
    ‖projExt X - projExt Y‖ =
      √(X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |X.2 - Y.2|) := by
  rw [Real.cos_abs, ← norm_sub_projExt_sq, Real.sqrt_sq (norm_nonneg _)]

lemma dist_projExt (X Y : ℝ × ℝ) :
    dist (projExt X) (projExt Y) =
      √(X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |X.2 - Y.2|) := by
  rw [dist_eq_norm, norm_sub_projExt]

lemma projExt_inj_on_strip {X Y : ℝ × ℝ} (hX : 0 < X.1) (hY : 0 < Y.1)
    (hEq : projExt X = projExt Y) (hAng : |X.2 - Y.2| < Real.pi) : X = Y := by
  have h1 : X.1 = Y.1 := by
    have := congrArg norm hEq
    rw [norm_projExt hX.le, norm_projExt hY.le] at this
    exact this
  have hcos : Real.cos (X.2 - Y.2) = 1 := by
    have hsq := norm_sub_projExt_sq X Y
    rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, h1] at hsq
    nlinarith [sq_pos_of_pos hY]
  have hd : X.2 - Y.2 = 0 := by
    have hmem : |X.2 - Y.2| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, hAng.le⟩
    have h0 : Real.cos |X.2 - Y.2| = Real.cos 0 := by rw [Real.cos_abs, hcos, Real.cos_zero]
    exact abs_eq_zero.mp (Real.injOn_cos hmem ⟨le_rfl, Real.pi_pos.le⟩ h0)
  exact Prod.ext h1 (by linarith)

lemma gammaRad_one : gammaRad 1 = 0 := by simp [gammaRad]

lemma gammaRad_nonneg (s : ℝ) : 0 ≤ gammaRad s := Real.arccos_nonneg _

lemma gammaRad_lt_half_pi {s : ℝ} (hs : 1 ≤ s) : gammaRad s < Real.pi / 2 := by
  unfold gammaRad
  rw [Real.arccos_lt_pi_div_two]
  positivity

lemma gammaRad_pos {s : ℝ} (hs : 1 < s) : 0 < gammaRad s := by
  unfold gammaRad
  rw [Real.arccos_pos]
  exact (div_lt_one (by linarith)).mpr hs

lemma cos_gammaRad {s : ℝ} (hs : 1 ≤ s) : Real.cos (gammaRad s) = 1 / s := by
  apply Real.cos_arccos
  · have : 0 ≤ 1 / s := by positivity
    linarith
  · exact (div_le_one (by linarith)).mpr hs

lemma sin_gammaRad {s : ℝ} (hs : 1 ≤ s) : Real.sin (gammaRad s) = √(s ^ 2 - 1) / s := by
  unfold gammaRad
  rw [Real.sin_arccos]
  have hs0 : 0 < s := by linarith
  have h : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp
  rw [h, Real.sqrt_div (by nlinarith), Real.sqrt_sq hs0.le]

lemma tan_gammaRad {s : ℝ} (hs : 1 ≤ s) : Real.tan (gammaRad s) = √(s ^ 2 - 1) := by
  rw [Real.tan_eq_sin_div_cos, sin_gammaRad hs, cos_gammaRad hs]
  have hs0 : s ≠ 0 := by linarith
  field_simp

lemma gammaRad_inv_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi / 2) :
    gammaRad (1 / Real.cos θ) = θ := by
  unfold gammaRad
  rw [one_div_one_div, Real.arccos_cos h0 (by linarith)]

lemma F1_one : F1 1 = 0 := by simp [F1]

lemma F1_eq_tan_sub {s : ℝ} (hs : 1 ≤ s) : F1 s = Real.tan (gammaRad s) - gammaRad s := by
  unfold F1; rw [tan_gammaRad hs, gammaRad]

lemma F1_inv_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi / 2) :
    F1 (1 / Real.cos θ) = Real.tan θ - θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hge : 1 ≤ 1 / Real.cos θ := (one_le_div hc).mpr (Real.cos_le_one θ)
  rw [F1_eq_tan_sub hge, gammaRad_inv_cos h0 hpi]

lemma F1_sqrt_one_add_sq {t : ℝ} (ht : 0 ≤ t) :
    F1 (√(1 + t ^ 2)) = t - Real.arctan t := by
  have hsq : (√(1 + t ^ 2)) ^ 2 - 1 = t ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  unfold F1
  rw [hsq, Real.sqrt_sq ht]
  have hcos : 1 / √(1 + t ^ 2) = Real.cos (Real.arctan t) := (Real.cos_arctan t).symm
  rw [hcos, Real.arccos_cos (Real.arctan_nonneg.mpr ht)
    (le_of_lt (lt_trans (Real.arctan_lt_pi_div_two t) (by linarith [Real.pi_pos])))]

lemma gammaRad_sqrt_one_add_sq {t : ℝ} (ht : 0 ≤ t) :
    gammaRad (√(1 + t ^ 2)) = Real.arctan t := by
  unfold gammaRad
  have hcos : 1 / √(1 + t ^ 2) = Real.cos (Real.arctan t) := (Real.cos_arctan t).symm
  rw [hcos, Real.arccos_cos (Real.arctan_nonneg.mpr ht)
    (le_of_lt (lt_trans (Real.arctan_lt_pi_div_two t) (by linarith [Real.pi_pos])))]

lemma hasDerivAt_gammaRad {s : ℝ} (hs : 1 < s) :
    HasDerivAt gammaRad (1 / (s * √(s ^ 2 - 1))) s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / s ^ 2)) s := by
    have h := hasDerivAt_inv (ne_of_gt hs0)
    have hf : (fun x : ℝ => 1 / x) = Inv.inv := by ext x; simp [one_div]
    rw [hf]; simpa [one_div] using h
  have hlt1 : 1 / s < 1 := (div_lt_one hs0).mpr hs
  have hgt : -1 < 1 / s := by linarith [div_pos one_pos hs0]
  have harc := (Real.hasDerivAt_arccos (ne_of_gt hgt) (ne_of_lt hlt1)).comp s hinv
  have hfg : gammaRad = Real.arccos ∘ (fun x : ℝ => 1 / x) := rfl
  rw [hfg]
  convert harc using 1
  have hsq : √(1 - (1 / s) ^ 2) = √(s ^ 2 - 1) / s := by
    have : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp
    rw [this, Real.sqrt_div hs2.le, Real.sqrt_sq hs0.le]
  rw [hsq]
  have hrt : √(s ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs2)
  field_simp

lemma hasDerivAt_F1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt F1 (√(s ^ 2 - 1) / s) s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const 1
  have hsqrt : HasDerivAt (fun x : ℝ => √(x ^ 2 - 1)) (s / √(s ^ 2 - 1)) s := by
    have h := hsub.sqrt (ne_of_gt hs2)
    convert h using 1; ring
  have hgam := hasDerivAt_gammaRad hs
  have hfg : F1 = (fun x : ℝ => √(x ^ 2 - 1)) - gammaRad := rfl
  rw [hfg]
  convert hsqrt.sub hgam using 1
  have hrt : √(s ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs2)
  have hsq : √(s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hs2.le
  field_simp
  nlinarith

lemma continuousOn_gammaRad : ContinuousOn gammaRad (Set.Ici 1) := by
  unfold gammaRad
  refine Real.continuous_arccos.comp_continuousOn ?_
  exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))

lemma continuousOn_F1 : ContinuousOn F1 (Set.Ici 1) := by
  unfold F1
  refine (Real.continuous_sqrt.comp (continuous_pow 2 |>.sub continuous_const)).continuousOn.sub ?_
  exact continuousOn_gammaRad

lemma strictMonoOn_gammaRad : StrictMonoOn gammaRad (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_gammaRad ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_gammaRad hx).deriv]
  have h1 : 0 < x := by linarith
  have h2 : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  positivity

lemma monotoneOn_gammaRad : MonotoneOn gammaRad (Set.Ici 1) :=
  strictMonoOn_gammaRad.monotoneOn

lemma strictMonoOn_F1 : StrictMonoOn F1 (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_F1 ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_F1 hx).deriv]
  have h1 : 0 < x := by linarith
  have h2 : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  positivity

lemma monotoneOn_F1 : MonotoneOn F1 (Set.Ici 1) :=
  strictMonoOn_F1.monotoneOn

lemma F1_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ F1 s := by
  rw [← F1_one]
  exact monotoneOn_F1 (Set.mem_Ici.mpr le_rfl) hs hs

lemma F1_pos {s : ℝ} (hs : 1 < s) : 0 < F1 s := by
  rw [← F1_one]
  exact strictMonoOn_F1 (Set.mem_Ici.mpr le_rfl) hs.le hs

lemma F1_sub_le {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h2 : 1 ≤ s₂) :
    |F1 s₁ - F1 s₂| ≤ |s₁ - s₂| := by
  suffices h : ∀ a b : ℝ, 1 ≤ a → a ≤ b → F1 b - F1 a ≤ b - a by
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (monotoneOn_F1 h1 h2 hle)), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h s₁ s₂ h1 hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (monotoneOn_F1 h2 h1 hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h s₂ s₁ h2 hle
  intro a b ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn F1 (Set.Icc a b) :=
      continuousOn_F1.mono (fun x hx => le_trans ha hx.1)
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt F1 (√(x ^ 2 - 1) / x) x :=
      fun x hx => hasDerivAt_F1 (lt_of_le_of_lt ha hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F1 _ hlt hcont hdiff
    have hbound : √(c ^ 2 - 1) / c ≤ 1 := by
      have hc1 : 1 < c := lt_of_le_of_lt ha hc.1
      rw [div_le_one (by linarith)]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hba)] at hslope
    nlinarith

/-! ### 2. Horseshoe Normalization Parameters (`R_1, r_1, α^*, G_1, t_1^*`) -/

lemma R1Val_gt_one {R : ℝ} (hR : 1 < R) : 1 < R1Val R := by
  unfold R1Val; rw [one_lt_div (by linarith)]; linarith

lemma r1Val_pos {R : ℝ} (hR : 1 < R) : 0 < r1Val R := by
  unfold r1Val; positivity

lemma R1Val_eq_one_add_r1Val {R : ℝ} (hR : 1 < R) : R1Val R = 1 + r1Val R := by
  unfold R1Val r1Val
  have hRm1 : R - 1 ≠ 0 := by linarith
  rw [one_add_div hRm1]; ring_nf

lemma alphaStar_eq_gammaRad_R1Val {R : ℝ} (hR : 1 < R) :
    alphaStar R 1 = gammaRad (R1Val R) := by
  unfold alphaStar gammaRad R1Val
  have hRm1 : R - 1 ≠ 0 := by linarith
  have hRne : R ≠ 0 := by linarith
  congr 1; field_simp

lemma alphaStar_pos {R : ℝ} (hR : 1 < R) : 0 < alphaStar R 1 := by
  rw [alphaStar_eq_gammaRad_R1Val hR]; exact gammaRad_pos (R1Val_gt_one hR)

lemma alphaStar_lt_half_pi {R : ℝ} (hR : 1 < R) : alphaStar R 1 < Real.pi / 2 := by
  rw [alphaStar_eq_gammaRad_R1Val hR]; exact gammaRad_lt_half_pi (R1Val_gt_one hR).le

lemma cos_alphaStar {R : ℝ} (hR : 1 < R) : Real.cos (alphaStar R 1) = (R - 1) / R := by
  rw [alphaStar_eq_gammaRad_R1Val hR, cos_gammaRad (R1Val_gt_one hR).le]
  unfold R1Val
  rw [one_div_div]

lemma cos_alphaStar_eq_inv_R1 {R : ℝ} (hR : 1 < R) :
    Real.cos (alphaStar R 1) = 1 / R1Val R := by
  rw [alphaStar_eq_gammaRad_R1Val hR, cos_gammaRad (R1Val_gt_one hR).le]

lemma tan_alphaStar {R : ℝ} (hR : 1 < R) :
    Real.tan (alphaStar R 1) = √(R1Val R ^ 2 - 1) := by
  rw [alphaStar_eq_gammaRad_R1Val hR, tan_gammaRad (R1Val_gt_one hR).le]

lemma t1Star_pos {R : ℝ} (hR : 1 < R) : 0 < t1Star R := by
  unfold t1Star
  rw [tan_alphaStar hR]
  have hR1 : R1Val R = 1 + r1Val R := R1Val_eq_one_add_r1Val hR
  have hr : 0 < r1Val R := r1Val_pos hR
  rw [sub_pos, Real.lt_sqrt hr.le, hR1]; nlinarith

lemma t1Star_eq_alphaStar_sub_halfG1 {R : ℝ} (hR : 1 < R) :
    t1Star R = alphaStar R 1 - halfG1 R := by
  unfold t1Star halfG1 F1
  rw [tan_alphaStar hR, alphaStar_eq_gammaRad_R1Val hR, gammaRad]; ring

lemma halfG1_eq_alpha_form {R : ℝ} (hR : 1 < R) :
    halfG1 R = alphaStar R 1 + r1Val R - Real.tan (alphaStar R 1) := by
  have h := t1Star_eq_alphaStar_sub_halfG1 hR; unfold t1Star at h; linarith

lemma halfG1_pos {R : ℝ} (hR : 1 < R) : 0 < halfG1 R := by
  set α := alphaStar R 1 with hα_def
  have hα0 : 0 < α := alphaStar_pos hR
  have hαpi : α < Real.pi / 2 := alphaStar_lt_half_pi hR
  have hcos : Real.cos α = 1 / R1Val R := cos_alphaStar_eq_inv_R1 hR
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hsec : R1Val R = 1 / Real.cos α := by
    have hR1 : R1Val R ≠ 0 := by linarith [R1Val_gt_one hR]
    have hcne : Real.cos α ≠ 0 := ne_of_gt hc
    rw [hcos, one_div_one_div]
  have hrewrite : halfG1 R = α - 1 + 1 / Real.cos α - Real.tan α := by
    rw [halfG1_eq_alpha_form hR, ← hα_def]
    linarith [R1Val_eq_one_add_r1Val hR]
  rw [hrewrite]
  let g : ℝ → ℝ := fun x => x - 1 + 1 / Real.cos x - Real.tan x
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Icc 0 α) := by
    refine (((continuousOn_id.sub continuousOn_const).add ?_).sub ?_)
    · exact continuousOn_const.div Real.continuous_cos.continuousOn
        (fun x hx => ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    · intro x hx
      exact (Real.continuousAt_tan.mpr
        (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩))).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 α, HasDerivAt g (Real.sin x / (1 + Real.sin x)) x := by
    intro x hx
    have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcne : Real.cos x ≠ 0 := ne_of_gt hcx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
      have h := (Real.hasDerivAt_cos x).fun_inv hcne
      convert h using 1
      · ext t; simp [one_div]
      · ring
    have h3 : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hcne
    have hfg : g = fun t => (t - 1) + (1 / Real.cos t) - Real.tan t := rfl
    rw [hfg]
    convert (h1.add h2).sub h3 using 1
    have hpyth : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq x]
    have h1s : 1 + Real.sin x ≠ 0 := by linarith
    field_simp; nlinarith
  obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope g _ hα0 hcont hdiff
  have hs : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc'.1 (by linarith [hc'.2, Real.pi_pos])
  have hpos : 0 < Real.sin c / (1 + Real.sin c) := by positivity
  rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hα0)] at hslope
  nlinarith

lemma halfG1_lt_half_pi_sub_one {R : ℝ} (hR : 1 < R) :
    halfG1 R < Real.pi / 2 - 1 := by
  set α := alphaStar R 1 with hα_def
  have hα0 : 0 < α := alphaStar_pos hR
  have hαpi : α < Real.pi / 2 := alphaStar_lt_half_pi hR
  have hcos : Real.cos α = 1 / R1Val R := cos_alphaStar_eq_inv_R1 hR
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hsec : R1Val R = 1 / Real.cos α := by rw [hcos, one_div_one_div]
  have hrewrite : halfG1 R = α - 1 + (1 - Real.sin α) / Real.cos α := by
    rw [halfG1_eq_alpha_form hR, ← hα_def, Real.tan_eq_sin_div_cos]
    have hR1 : r1Val R = 1 / Real.cos α - 1 := by linarith [R1Val_eq_one_add_r1Val hR]
    rw [hR1]; field_simp [ne_of_gt hc]; ring
  rw [hrewrite]
  set u := Real.pi / 2 - α with hu_def
  have hu0 : 0 < u := by linarith
  have hupi : u < Real.pi / 2 := by linarith
  have h1 : Real.cos α = Real.sin u := by rw [hu_def, Real.sin_pi_div_two_sub]
  have h2 : Real.sin α = Real.cos u := by rw [hu_def, Real.cos_pi_div_two_sub]
  rw [h1, h2]
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  suffices h : 1 - Real.cos u < u * Real.sin u by
    have hdiv : (1 - Real.cos u) / Real.sin u < u := (div_lt_iff₀ hsu).mpr h
    linarith
  let f : ℝ → ℝ := fun t => t * Real.sin t - (1 - Real.cos t)
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : ContinuousOn f (Set.Icc 0 u) := by fun_prop
  have hdiff : ∀ t ∈ Set.Ioo 0 u, HasDerivAt f (t * Real.cos t) t := by
    intro t _
    have hA : HasDerivAt (fun x : ℝ => x * Real.sin x) (1 * Real.sin t + t * Real.cos t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_sin t)
    have hB : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (0 - -Real.sin t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
    have hfg : f = fun x => x * Real.sin x - (1 - Real.cos x) := rfl
    rw [hfg]
    convert hA.sub hB using 1; ring
  obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope f _ hu0 hcont hdiff
  have hcp : 0 < c * Real.cos c :=
    mul_pos hc'.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
  rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hu0)] at hslope
  have hfu : 0 < f u := by nlinarith
  dsimp [f] at hfu; linarith

/-! ### 3. Local-Lipschitz to Global-Lipschitz Lemma on `[a, b]` -/

lemma sub_le_of_local_right_upper_bound {f : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hloc : ∀ t ∈ Set.Ioo a b, ∀ ε > 0, ∃ δ > 0,
      ∀ t' ∈ Set.Icc t (min b (t + δ)), f t' - f t ≤ (L + ε) * (t' - t)) :
    f b - f a ≤ L * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hinner : ∀ a' b' : ℝ, a < a' → a' ≤ b' → b' < b → f b' - f a' ≤ L * (b' - a') := by
    intro a' b' ha' hab' hb'
    by_contra hneg
    push Not at hneg
    have hpos_len : 0 < b' - a' := by
      rcases eq_or_lt_of_le hab' with rfl | h'
      · simp at hneg
      · linarith
    set ε := (f b' - f a' - L * (b' - a')) / (2 * (b' - a')) with hε_def
    have hε : 0 < ε := by positivity
    let g : ℝ → ℝ := fun t => f t - f a' - (L + ε) * (t - a')
    have hg_cont : ContinuousOn g (Set.Icc a' b') := by
      refine ((hcont.mono (fun x hx => ⟨le_trans ha'.le hx.1, le_trans hx.2 hb'.le⟩)).sub
        continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    let S : Set ℝ := {t ∈ Set.Icc a' b' | ∀ s ∈ Set.Icc a' t, g s ≤ 0}
    have ha'_mem : a' ∈ S := by
      refine ⟨⟨le_rfl, hab'⟩, fun s hs => ?_⟩
      have : s = a' := le_antisymm hs.2 hs.1
      subst this; simp [g]
    have hbdd : BddAbove S := ⟨b', fun t ht => ht.1.2⟩
    set c := sSup S
    have hc_ge : a' ≤ c := le_csSup hbdd ha'_mem
    have hc_le : c ≤ b' := csSup_le ⟨a', ha'_mem⟩ (fun t ht => ht.1.2)
    have hg_le_c : ∀ s ∈ Set.Icc a' c, g s ≤ 0 := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · by_contra hgc
        push Not at hgc
        have hcont_at : ContinuousWithinAt g (Set.Icc a' b') c := hg_cont c ⟨hc_ge, hc_le⟩
        rw [Metric.continuousWithinAt_iff] at hcont_at
        obtain ⟨δ, hδ, hclose⟩ := hcont_at (g c / 2) (by linarith)
        obtain ⟨t, htS, htc⟩ := exists_lt_of_lt_csSup ⟨a', ha'_mem⟩ (show c - δ < c by linarith)
        have hdist : dist t c < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd htS))]; linarith
        have hgt : |g t - g c| < g c / 2 := by simpa [Real.dist_eq] using hclose htS.1 hdist
        have hgt0 : g t ≤ 0 := htS.2 t ⟨htS.1.1, le_rfl⟩
        linarith [(abs_lt.mp hgt).1]
      · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨a', ha'_mem⟩ hslt
        exact htS.2 s ⟨hs.1, hst.le⟩
    have hc_eq : c = b' := by
      by_contra hne
      have hclt : c < b' := lt_of_le_of_ne hc_le hne
      have hc_ioo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ha' hc_ge, lt_trans hclt hb'⟩
      obtain ⟨δ, hδ, hstep⟩ := hloc c hc_ioo ε hε
      set d := min b' (c + δ) with hd_def
      have hcd : c < d := lt_min hclt (by linarith)
      have hd_mem : d ∈ S := by
        refine ⟨⟨le_trans hc_ge hcd.le, min_le_left _ _⟩, fun s hs => ?_⟩
        rcases le_or_gt s c with hsc | hcs
        · exact hg_le_c s ⟨hs.1, hsc⟩
        · have hs_in : s ∈ Set.Icc c (min b (c + δ)) :=
            ⟨hcs.le, le_trans hs.2 (by rw [hd_def]; exact min_le_min hb'.le le_rfl)⟩
          have h1 := hstep s hs_in
          have hgc0 : g c ≤ 0 := hg_le_c c ⟨hc_ge, le_rfl⟩
          dsimp [g] at hgc0 ⊢; linarith
      exact not_lt_of_ge (le_csSup hbdd hd_mem) hcd
    have hgb' : g b' ≤ 0 := by rw [← hc_eq]; exact hg_le_c c ⟨hc_ge, le_rfl⟩
    dsimp [g] at hgb'
    have hba_ne : b' - a' ≠ 0 := ne_of_gt hpos_len
    have : (L + ε) * (b' - a') = L * (b' - a') + (f b' - f a' - L * (b' - a')) / 2 := by
      rw [hε_def]; field_simp
    linarith
  by_contra hneg
  push Not at hneg
  set η := (f b - f a - L * (b - a)) / 4 with hη_def
  have hη : 0 < η := by linarith
  obtain ⟨δ₁, hδ₁, hclose_a⟩ := Metric.continuousWithinAt_iff.mp (hcont a (Set.left_mem_Icc.mpr hab)) η hη
  obtain ⟨δ₂, hδ₂, hclose_b⟩ := Metric.continuousWithinAt_iff.mp (hcont b (Set.right_mem_Icc.mpr hab)) η hη
  set d := min (min δ₁ δ₂) ((b - a) / 3) with hd_def
  have hd : 0 < d := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  set t := min (d / 2) (η / (|L| + 1)) with ht_def
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  set a' := a + t with ha'_def
  set b' := b - t with hb'_def
  have ht_le_d2 : t ≤ d / 2 := min_le_left _ _
  have hd_le_ba : d ≤ (b - a) / 3 := min_le_right _ _
  have ha'b' : a' ≤ b' := by linarith
  have h1 : a' ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have h2 : b' ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hda : dist a' a < δ₁ := by
    rw [Real.dist_eq, show a' - a = t by linarith, abs_of_pos ht]
    have hd1 : d ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hdb : dist b' b < δ₂ := by
    rw [Real.dist_eq, show b' - b = -t by linarith, abs_neg, abs_of_pos ht]
    have hd2 : d ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hfa : |f a' - f a| < η := by simpa [Real.dist_eq] using hclose_a h1 hda
  have hfb : |f b' - f b| < η := by simpa [Real.dist_eq] using hclose_b h2 hdb
  have hmid := hinner a' b' (by linarith) ha'b' (by linarith)
  have htL : |L| * t ≤ η := by
    have ht2 : t ≤ η / (|L| + 1) := min_le_right _ _
    have hmul : (|L| + 1) * t ≤ η := (le_div_iff₀' (by positivity)).mp ht2
    nlinarith
  have hLt : -2 * (L * t) ≤ 2 * η := by
    have h1 : -(L * t) ≤ |L * t| := neg_le_abs (L * t)
    rw [abs_mul, abs_of_pos ht] at h1
    linarith
  have hba_eq : b' - a' = (b - a) - 2 * t := by linarith
  rw [hba_eq] at hmid
  linarith [(abs_lt.mp hfa).2, (abs_lt.mp hfb).1]

/-! ### 4. Straight-Segment Lift in `Ω̃_1` and Global `1`-Lipschitz Calibrations -/

lemma seg_norm_gt_one {s₁ s₂ Δ t : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hΔ0 : 0 < Δ) (hΔlt : Δ < gammaRad s₁ + gammaRad s₂)
    (ht0 : 0 < t) (ht1 : t < 1) :
    1 < √(((1 - t) * s₁ + t * (s₂ * Real.cos Δ)) ^ 2 + (t * (s₂ * Real.sin Δ)) ^ 2) := by
  set α₁ := gammaRad s₁ with hα₁_def
  set α₂ := gammaRad s₂ with hα₂_def
  have hα₁0 : 0 ≤ α₁ := gammaRad_nonneg s₁
  have hα₂0 : 0 ≤ α₂ := gammaRad_nonneg s₂
  have hα₁pi : α₁ < Real.pi / 2 := gammaRad_lt_half_pi hs₁
  have hα₂pi : α₂ < Real.pi / 2 := gammaRad_lt_half_pi hs₂
  have hsum : 0 < α₁ + α₂ := lt_trans hΔ0 hΔlt
  set θ₀ := α₁ * Δ / (α₁ + α₂) with hθ₀_def
  have hθ₁ : θ₀ ≤ α₁ := by rw [hθ₀_def, div_le_iff₀ hsum]; nlinarith
  have hθ₂_eq : Δ - θ₀ = α₂ * Δ / (α₁ + α₂) := by rw [hθ₀_def]; field_simp [ne_of_gt hsum]; ring
  have hθ₂ : Δ - θ₀ ≤ α₂ := by rw [hθ₂_eq, div_le_iff₀ hsum]; nlinarith
  have hθ₁0 : 0 ≤ θ₀ := by rw [hθ₀_def]; positivity
  have hθ₂0 : 0 ≤ Δ - θ₀ := by rw [hθ₂_eq]; positivity
  have hsc1 : s₁ * Real.cos α₁ = 1 := by rw [hα₁_def, cos_gammaRad hs₁]; field_simp [show s₁ ≠ 0 by linarith]
  have hsc2 : s₂ * Real.cos α₂ = 1 := by rw [hα₂_def, cos_gammaRad hs₂]; field_simp [show s₂ ≠ 0 by linarith]
  have hproj1 : 1 ≤ s₁ * Real.cos θ₀ := by
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθ₁0, by linarith [Real.pi_pos]⟩ ⟨hα₁0, by linarith [Real.pi_pos]⟩ hθ₁
    nlinarith
  have hproj2 : 1 ≤ s₂ * Real.cos (Δ - θ₀) := by
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθ₂0, by linarith [Real.pi_pos]⟩ ⟨hα₂0, by linarith [Real.pi_pos]⟩ hθ₂
    nlinarith
  have hstrict : 1 < s₁ * Real.cos θ₀ ∨ 1 < s₂ * Real.cos (Δ - θ₀) := by
    by_cases h1 : 0 < α₁
    · left
      have hlt : θ₀ < α₁ := by rw [hθ₀_def, div_lt_iff₀ hsum]; nlinarith
      have hcos := Real.strictAntiOn_cos ⟨hθ₁0, by linarith [Real.pi_pos]⟩ ⟨hα₁0, by linarith [Real.pi_pos]⟩ hlt
      nlinarith
    · right
      have h2 : 0 < α₂ := by linarith
      have hlt : Δ - θ₀ < α₂ := by rw [hθ₂_eq, div_lt_iff₀ hsum]; nlinarith
      have hcos := Real.strictAntiOn_cos ⟨hθ₂0, by linarith [Real.pi_pos]⟩ ⟨hα₂0, by linarith [Real.pi_pos]⟩ hlt
      nlinarith
  set x := (1 - t) * s₁ + t * (s₂ * Real.cos Δ) with hx_def
  set y := t * (s₂ * Real.sin Δ) with hy_def
  have hdot : x * Real.cos θ₀ + y * Real.sin θ₀ =
      (1 - t) * (s₁ * Real.cos θ₀) + t * (s₂ * Real.cos (Δ - θ₀)) := by
    rw [Real.cos_sub, hx_def, hy_def]; ring
  have hdot_gt : 1 < x * Real.cos θ₀ + y * Real.sin θ₀ := by
    rw [hdot]; rcases hstrict with h | h <;> nlinarith
  have hcs : (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have := sq_nonneg (x * Real.sin θ₀ - y * Real.cos θ₀)
    nlinarith [Real.sin_sq_add_cos_sq θ₀]
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith

lemma seg_polar_derivs {s₁ s₂ Δ t : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hΔ0 : 0 < Δ) (hΔlt : Δ < gammaRad s₁ + gammaRad s₂)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let x : ℝ → ℝ := fun u => (1 - u) * s₁ + u * (s₂ * Real.cos Δ)
    let y : ℝ → ℝ := fun u => u * (s₂ * Real.sin Δ)
    let r : ℝ → ℝ := fun u => √(x u ^ 2 + y u ^ 2)
    let dx := s₂ * Real.cos Δ - s₁
    let dy := s₂ * Real.sin Δ
    HasDerivAt (fun u => Real.arccos (x u / r u)) ((x t * dy - y t * dx) / r t ^ 2) t ∧
    HasDerivAt (fun u => F1 (r u)) ((√(r t ^ 2 - 1) / r t ^ 2) * (x t * dx + y t * dy)) t := by
  intro x y r dx dy
  have hr1 : 1 < r t := seg_norm_gt_one hs₁ hs₂ hΔ0 hΔlt ht0 ht1
  have hr0 : 0 < r t := lt_trans zero_lt_one hr1
  have hΔpi : Δ < Real.pi := by linarith [gammaRad_lt_half_pi hs₁, gammaRad_lt_half_pi hs₂]
  have hypos : 0 < y t := mul_pos ht0 (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi))
  have hx : HasDerivAt x dx t := by
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * s₁) (-s₁) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const s₁
      convert h using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => u * (s₂ * Real.cos Δ)) (s₂ * Real.cos Δ) t := by
      simpa using (hasDerivAt_id' t).mul_const (s₂ * Real.cos Δ)
    have hf : x = fun u => (1 - u) * s₁ + u * (s₂ * Real.cos Δ) := rfl
    rw [hf]; convert h1.add h2 using 1; ring
  have hy : HasDerivAt y dy t := by
    have hf : y = fun u => u * (s₂ * Real.sin Δ) := rfl
    rw [hf]; simpa using (hasDerivAt_id t).mul_const (s₂ * Real.sin Δ)
  have hsq_pos : 0 < x t ^ 2 + y t ^ 2 := by positivity
  have hr2 : HasDerivAt (fun u => x u ^ 2 + y u ^ 2) (2 * (x t * dx + y t * dy)) t := by
    convert (hx.pow 2).add (hy.pow 2) using 1; ring
  have hr : HasDerivAt r ((x t * dx + y t * dy) / r t) t := by
    have h := hr2.sqrt (ne_of_gt hsq_pos)
    have hf : r = fun u => √(x u ^ 2 + y u ^ 2) := rfl
    rw [hf]; convert h using 1; ring
  have hr_sq : r t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt hsq_pos.le
  constructor
  · have hdiv : HasDerivAt (fun u => x u / r u)
        ((dx * r t - x t * ((x t * dx + y t * dy) / r t)) / r t ^ 2) t :=
      hx.div hr (ne_of_gt hr0)
    have hxr_lt : x t / r t < 1 := by
      rw [div_lt_one hr0]
      have : x t ^ 2 < r t ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith
    have hxr_gt : -1 < x t / r t := by
      rw [lt_div_iff₀ hr0]
      have : x t ^ 2 < r t ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith
    have harc := (Real.hasDerivAt_arccos (ne_of_gt hxr_gt) (ne_of_lt hxr_lt)).comp t hdiv
    have hf : (fun u => Real.arccos (x u / r u)) = Real.arccos ∘ (fun u => x u / r u) := rfl
    rw [hf]
    convert harc using 1
    have hrad : √(1 - (x t / r t) ^ 2) = y t / r t := by
      have h1 : 1 - (x t / r t) ^ 2 = y t ^ 2 / r t ^ 2 := by
        have : r t ≠ 0 := ne_of_gt hr0; field_simp; linarith
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hypos.le, Real.sqrt_sq hr0.le]
    rw [hrad]
    have h1 : r t ≠ 0 := ne_of_gt hr0
    have h2 : y t ≠ 0 := ne_of_gt hypos
    field_simp
    rw [hr_sq]; ring
  · have hF := (hasDerivAt_F1 hr1).comp t hr
    have hf : (fun u => F1 (r u)) = F1 ∘ r := rfl
    rw [hf]
    convert hF using 1
    have : r t ≠ 0 := ne_of_gt hr0
    field_simp

lemma chord_cal_lipschitz {s₁ s₂ Δ : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hΔ0 : 0 ≤ Δ) (hΔle : Δ ≤ gammaRad s₁ + gammaRad s₂) (sign : ℝ) (hsign : sign ^ 2 = 1) :
    |Δ + sign * (F1 s₂ - F1 s₁)| ≤ √(s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * Real.cos Δ) := by
  rcases eq_or_lt_of_le hΔ0 with rfl | hΔpos
  · rw [Real.cos_zero, zero_add, abs_mul]
    have hs1 : |sign| = 1 := by
      rcases sq_eq_one_iff.mp hsign with rfl | rfl <;> norm_num
    rw [hs1, one_mul, show s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * 1 = (s₂ - s₁) ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    exact F1_sub_le hs₂ hs₁
  have hstrict : ∀ d : ℝ, 0 < d → d < gammaRad s₁ + gammaRad s₂ →
      |d + sign * (F1 s₂ - F1 s₁)| ≤ √(s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * Real.cos d) := by
    intro d hd0 hdlt
    have hdpi : d < Real.pi := by linarith [gammaRad_lt_half_pi hs₁, gammaRad_lt_half_pi hs₂]
    let x : ℝ → ℝ := fun u => (1 - u) * s₁ + u * (s₂ * Real.cos d)
    let y : ℝ → ℝ := fun u => u * (s₂ * Real.sin d)
    let r : ℝ → ℝ := fun u => √(x u ^ 2 + y u ^ 2)
    let g : ℝ → ℝ := fun u => Real.arccos (x u / r u) + sign * F1 (r u)
    have hr_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 ≤ r u := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [r, x, y, Real.sqrt_sq (by linarith : 0 ≤ s₁), hs₁]
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · have : x 1 ^ 2 + y 1 ^ 2 = s₂ ^ 2 := by
            simp only [x, y]; nlinarith [Real.sin_sq_add_cos_sq d]
          simp only [r, this, Real.sqrt_sq (by linarith : 0 ≤ s₂), hs₂]
        · exact (seg_norm_gt_one hs₁ hs₂ hd0 hdlt hu0 hu1).le
    have hcont_r : ContinuousOn r (Set.Icc 0 1) := by fun_prop
    have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
      refine (Real.continuous_arccos.comp_continuousOn
        ((by fun_prop : ContinuousOn x (Set.Icc 0 1)).div hcont_r
          (fun u hu => ne_of_gt (lt_of_lt_of_le zero_lt_one (hr_ge u hu))))).add ?_
      exact continuousOn_const.mul (continuousOn_F1.comp hcont_r (fun u hu => hr_ge u hu))
    let dx := s₂ * Real.cos d - s₁
    let dy := s₂ * Real.sin d
    have hLsq : dx ^ 2 + dy ^ 2 = s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * Real.cos d := by
      dsimp [dx, dy]; nlinarith [Real.sin_sq_add_cos_sq d]
    have hdiff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (((x u * dy - y u * dx) + sign * √(r u ^ 2 - 1) * (x u * dx + y u * dy)) / r u ^ 2) u := by
      intro u hu
      obtain ⟨h1, h2⟩ := seg_polar_derivs hs₁ hs₂ hd0 hdlt hu.1 hu.2
      have hfg : g = fun v => Real.arccos (x v / r v) + sign * F1 (r v) := rfl
      rw [hfg]; convert h1.add (h2.const_mul sign) using 1; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one hcont_g hdiff
    have hg0 : g 0 = sign * F1 s₁ := by
      have h0 : r 0 = s₁ := by simp [r, x, y, Real.sqrt_sq (by linarith : 0 ≤ s₁)]
      simp [g, h0, x, show s₁ / s₁ = 1 from div_self (by linarith)]
    have hg1 : g 1 = d + sign * F1 s₂ := by
      have hsq : x 1 ^ 2 + y 1 ^ 2 = s₂ ^ 2 := by simp only [x, y]; nlinarith [Real.sin_sq_add_cos_sq d]
      have h1 : r 1 = s₂ := by simp only [r, hsq, Real.sqrt_sq (by linarith : 0 ≤ s₂)]
      have hx1 : x 1 = s₂ * Real.cos d := by simp only [x]; ring
      have hdiv : x 1 / r 1 = Real.cos d := by rw [h1, hx1]; field_simp [show s₂ ≠ 0 by linarith]
      dsimp only [g]; rw [hdiv, h1, Real.arccos_cos hd0.le hdpi.le]
    have hgc_eq : g 1 - g 0 = d + sign * (F1 s₂ - F1 s₁) := by rw [hg1, hg0]; ring
    rw [hgc_eq, sub_zero, div_one] at hslope
    have hr1 : 1 < r c := seg_norm_gt_one hs₁ hs₂ hd0 hdlt hc.1 hc.2
    have hrc_sq : r c ^ 2 = x c ^ 2 + y c ^ 2 := Real.sq_sqrt (by positivity)
    set rc := r c with hrc_def
    set u := √(rc ^ 2 - 1) with hu_def
    have hu_sq : u ^ 2 = rc ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hr1])
    set A := x c * dy - y c * dx with hA_def
    set B := x c * dx + y c * dy with hB_def
    have hAB : A ^ 2 + B ^ 2 = rc ^ 2 * (dx ^ 2 + dy ^ 2) := by rw [hrc_def, hrc_sq, hA_def, hB_def]; ring
    have hcs : (A + sign * u * B) ^ 2 ≤ rc ^ 4 * (dx ^ 2 + dy ^ 2) := by
      have hsq1 : (sign * u) ^ 2 = rc ^ 2 - 1 := by rw [mul_pow, hsign, one_mul, hu_sq]
      have hnn := sq_nonneg (sign * u * A - B)
      nlinarith only [hAB, hsq1, hnn]
    have hnum : |d + sign * (F1 s₂ - F1 s₁)| ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
      rw [sq_abs, ← hslope, div_pow, div_le_iff₀ (show 0 < (rc ^ 2) ^ 2 by positivity)]
      nlinarith only [hcs]
    rw [← hLsq]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr hnum
  rcases eq_or_lt_of_le hΔle with rfl | hΔlt
  · by_contra hneg
    push Not at hneg
    set Δ₀ := gammaRad s₁ + gammaRad s₂ with hΔ₀_def
    let rhs : ℝ → ℝ := fun d => √(s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * Real.cos d)
    have hcont_rhs : Continuous rhs := by fun_prop
    set η := (|Δ₀ + sign * (F1 s₂ - F1 s₁)| - rhs Δ₀) / 3 with hη_def
    have hη : 0 < η := by linarith
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont_rhs.continuousAt (x := Δ₀)) η hη
    set ε := min (Δ₀ / 2) (min (δ / 2) η) with hε_def
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) hη)
    set d := Δ₀ - ε with hd_def
    have hε1 : ε ≤ Δ₀ / 2 := min_le_left _ _
    have hε2 : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε3 : ε ≤ η := le_trans (min_le_right _ _) (min_le_right _ _)
    have hbound := hstrict d (by linarith) (by linarith)
    have hdist : dist d Δ₀ < δ := by
      rw [Real.dist_eq, show d - Δ₀ = -ε by linarith, abs_neg, abs_of_pos hε]; linarith
    have hrhs : |rhs d - rhs Δ₀| < η := by simpa [Real.dist_eq] using hclose hdist
    have habs : |Δ₀ + sign * (F1 s₂ - F1 s₁)| - |d + sign * (F1 s₂ - F1 s₁)| ≤ ε := by
      have := abs_sub_abs_le_abs_sub (Δ₀ + sign * (F1 s₂ - F1 s₁)) (d + sign * (F1 s₂ - F1 s₁))
      have hsub : (Δ₀ + sign * (F1 s₂ - F1 s₁)) - (d + sign * (F1 s₂ - F1 s₁)) = ε := by linarith
      rw [hsub, abs_of_pos hε] at this; exact this
    linarith [(abs_lt.mp hrhs).2]
  · exact hstrict Δ hΔpos hΔlt

lemma abs_sin_le_self {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  refine abs_le.mpr ⟨?_, Real.sin_le hx⟩
  rcases le_total x 1 with hle | hge
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])]
  · linarith [Real.neg_one_le_sin x]

lemma dExt_eq_chord {X Y : ℝ × ℝ} (h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1) :
    dExt X Y = √(X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |X.2 - Y.2|) := by
  dsimp only [dExt]; exact ite_eq_left_iff.mpr (fun h' => False.elim (h' h))

lemma dExt_eq_wrap {X Y : ℝ × ℝ} (h : gammaRad X.1 + gammaRad Y.1 < |X.2 - Y.2|) :
    dExt X Y = |X.2 - Y.2| + F1 X.1 + F1 Y.1 := by
  dsimp only [dExt]; exact ite_eq_right_iff.mpr (fun h' => False.elim (not_le_of_gt h h'))

lemma dExt_nonneg {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    0 ≤ dExt X Y := by
  by_cases h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1
  · rw [dExt_eq_chord h]; exact Real.sqrt_nonneg _
  · rw [dExt_eq_wrap (lt_of_not_ge h)]
    linarith [abs_nonneg (X.2 - Y.2), F1_nonneg hX, F1_nonneg hY]

lemma dExt_self {X : ℝ × ℝ} : dExt X X = 0 := by
  have h0 : |X.2 - X.2| ≤ gammaRad X.1 + gammaRad X.1 := by
    simp only [sub_self, abs_zero]; linarith [gammaRad_nonneg X.1]
  rw [dExt_eq_chord h0]
  simp only [sub_self, abs_zero, Real.cos_zero, mul_one]
  rw [show X.1 ^ 2 + X.1 ^ 2 - 2 * X.1 * X.1 = 0 by ring, Real.sqrt_zero]

lemma dExt_symm (X Y : ℝ × ℝ) : dExt X Y = dExt Y X := by
  by_cases h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1
  · have h' : |Y.2 - X.2| ≤ gammaRad Y.1 + gammaRad X.1 := by rw [abs_sub_comm, add_comm]; exact h
    rw [dExt_eq_chord h, dExt_eq_chord h', abs_sub_comm]
    congr 1; ring
  · have hgt : gammaRad X.1 + gammaRad Y.1 < |X.2 - Y.2| := lt_of_not_ge h
    have hgt' : gammaRad Y.1 + gammaRad X.1 < |Y.2 - X.2| := by rw [abs_sub_comm, add_comm]; exact hgt
    rw [dExt_eq_wrap hgt, dExt_eq_wrap hgt', abs_sub_comm]; ring

lemma dExt_shift (X Y : ℝ × ℝ) (c : ℝ) :
    dExt (X.1, X.2 + c) (Y.1, Y.2 + c) = dExt X Y := by
  dsimp only [dExt]; simp only [add_sub_add_right_eq_sub]

lemma dExt_neg (X Y : ℝ × ℝ) :
    dExt (X.1, -X.2) (Y.1, -Y.2) = dExt X Y := by
  dsimp only [dExt]
  have : |-X.2 - -Y.2| = |X.2 - Y.2| := by rw [show -X.2 - -Y.2 = -(X.2 - Y.2) by ring, abs_neg]
  simp only [this]

lemma dExt_eq_norm_sub {X Y : ℝ × ℝ}
    (h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1) :
    dExt X Y = ‖projExt X - projExt Y‖ := by
  rw [dExt_eq_chord h, norm_sub_projExt]

lemma cal_lipschitz_general {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y)
    (sign : ℝ) (hsign : sign ^ 2 = 1) :
    |(Y.2 - X.2) + sign * (F1 Y.1 - F1 X.1)| ≤ dExt X Y := by
  by_cases h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1
  · rw [dExt_eq_chord h]
    rcases le_total X.2 Y.2 with hle | hle
    · have hd : |X.2 - Y.2| = Y.2 - X.2 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hd] at h ⊢
      exact chord_cal_lipschitz hX hY (sub_nonneg.mpr hle) h sign hsign
    · have hd : |X.2 - Y.2| = X.2 - Y.2 := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [hd] at h ⊢
      have heq : |(Y.2 - X.2) + sign * (F1 Y.1 - F1 X.1)| =
          |(X.2 - Y.2) + sign * (F1 X.1 - F1 Y.1)| := by rw [← abs_neg]; congr 1; ring
      rw [heq, show X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos (X.2 - Y.2) =
        Y.1 ^ 2 + X.1 ^ 2 - 2 * Y.1 * X.1 * Real.cos (X.2 - Y.2) by ring]
      exact chord_cal_lipschitz hY hX (sub_nonneg.mpr hle) (by linarith) sign hsign
  · rw [dExt_eq_wrap (lt_of_not_ge h)]
    have hFX : 0 ≤ F1 X.1 := F1_nonneg hX
    have hFY : 0 ≤ F1 Y.1 := F1_nonneg hY
    have h1 : |Y.2 - X.2| = |X.2 - Y.2| := abs_sub_comm Y.2 X.2
    rcases sq_eq_one_iff.mp hsign with rfl | rfl
    · rw [one_mul]
      calc |(Y.2 - X.2) + (F1 Y.1 - F1 X.1)|
          ≤ |Y.2 - X.2| + |F1 Y.1 - F1 X.1| := abs_add_le _ _
        _ ≤ |X.2 - Y.2| + F1 X.1 + F1 Y.1 := by
            rw [h1]; linarith [abs_sub (F1 Y.1) (F1 X.1), abs_of_nonneg hFX, abs_of_nonneg hFY]
    · calc |(Y.2 - X.2) + -1 * (F1 Y.1 - F1 X.1)|
          ≤ |Y.2 - X.2| + |F1 X.1 - F1 Y.1| := by
            simpa [show -1 * (F1 Y.1 - F1 X.1) = F1 X.1 - F1 Y.1 by ring] using
              abs_add_le (Y.2 - X.2) (F1 X.1 - F1 Y.1)
        _ ≤ |X.2 - Y.2| + F1 X.1 + F1 Y.1 := by
            rw [h1]; linarith [abs_sub (F1 X.1) (F1 Y.1), abs_of_nonneg hFX, abs_of_nonneg hFY]

lemma phiPlus1_lipschitz {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |phiPlus1 Y - phiPlus1 X| ≤ dExt X Y := by
  have h := cal_lipschitz_general hX hY 1 (by norm_num)
  simpa [phiPlus1, show F1 Y.1 + Y.2 - (F1 X.1 + X.2) = (Y.2 - X.2) + 1 * (F1 Y.1 - F1 X.1) by ring] using h

lemma psiMinus1_lipschitz {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |psiMinus1 Y - psiMinus1 X| ≤ dExt X Y := by
  have h := cal_lipschitz_general hX hY (-1) (by norm_num)
  simpa [psiMinus1, show Y.2 - F1 Y.1 - (X.2 - F1 X.1) = (Y.2 - X.2) + -1 * (F1 Y.1 - F1 X.1) by ring] using h

lemma phiMinus1_lipschitz {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |phiMinus1 Y - phiMinus1 X| ≤ dExt X Y := by
  have h := psiMinus1_lipschitz hX hY
  have : phiMinus1 Y - phiMinus1 X = -(psiMinus1 Y - psiMinus1 X) := by unfold phiMinus1 psiMinus1; ring
  rw [this, abs_neg]; exact h

lemma psiPlus1_lipschitz {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |psiPlus1 Y - psiPlus1 X| ≤ dExt X Y := by
  have h := phiPlus1_lipschitz hX hY
  have : psiPlus1 Y - psiPlus1 X = -(phiPlus1 Y - phiPlus1 X) := by unfold psiPlus1 phiPlus1; ring
  rw [this, abs_neg]; exact h

lemma abs_angle_sub_le_dExt {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |Y.2 - X.2| ≤ dExt X Y := by
  have h1 := phiPlus1_lipschitz hX hY
  have h2 := psiMinus1_lipschitz hX hY
  have hsum : 2 * (Y.2 - X.2) = (phiPlus1 Y - phiPlus1 X) + (psiMinus1 Y - psiMinus1 X) := by
    unfold phiPlus1 psiMinus1; ring
  have hle : |2 * (Y.2 - X.2)| ≤ 2 * dExt X Y := by
    rw [hsum]; exact le_trans (abs_add_le _ _) (by linarith)
  rw [abs_mul, abs_of_pos two_pos] at hle; linarith

lemma euclid_le_dExt {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    dist (projExt X) (projExt Y) ≤ dExt X Y := by
  have hX1 : 1 ≤ X.1 := hX
  have hY1 : 1 ≤ Y.1 := hY
  rw [dist_projExt]
  by_cases h : |X.2 - Y.2| ≤ gammaRad X.1 + gammaRad Y.1
  · rw [dExt_eq_chord h]
  · rw [dExt_eq_wrap (lt_of_not_ge h)]
    have hgt : gammaRad X.1 + gammaRad Y.1 < |X.2 - Y.2| := lt_of_not_ge h
    wlog hle : X.2 ≤ Y.2 generalizing X Y
    · rw [abs_sub_comm, show X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |Y.2 - X.2| =
        Y.1 ^ 2 + X.1 ^ 2 - 2 * Y.1 * X.1 * Real.cos |Y.2 - X.2| by ring,
        show |Y.2 - X.2| + F1 X.1 + F1 Y.1 = |Y.2 - X.2| + F1 Y.1 + F1 X.1 by ring]
      exact this hY hX hY1 hX1 (by rw [abs_sub_comm, add_comm]; exact h) (by rw [abs_sub_comm, add_comm]; exact hgt) (le_of_not_ge hle)
    have hd : |X.2 - Y.2| = Y.2 - X.2 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hd] at hgt ⊢
    set θ₁ := X.2 + gammaRad X.1 with hθ₁_def
    set θ₂ := Y.2 - gammaRad Y.1 with hθ₂_def
    have hθ : θ₁ < θ₂ := by linarith
    have hT1 : dist (projExt X) (unitPt θ₁) = √(X.1 ^ 2 - 1) := by
      have h1 := dist_projExt X (1, θ₁)
      have hp : projExt (1, θ₁) = unitPt θ₁ := by simp [projExt]
      rw [hp] at h1
      rw [h1, show |X.2 - θ₁| = gammaRad X.1 by
        rw [hθ₁_def, show X.2 - (X.2 + gammaRad X.1) = -gammaRad X.1 by ring, abs_neg,
            abs_of_nonneg (gammaRad_nonneg X.1)], cos_gammaRad hX1]
      have hx0 : X.1 ≠ 0 := by linarith
      congr 1; field_simp; ring
    have hT2 : dist (unitPt θ₂) (projExt Y) = √(Y.1 ^ 2 - 1) := by
      have h1 := dist_projExt (1, θ₂) Y
      have hp : projExt (1, θ₂) = unitPt θ₂ := by simp [projExt]
      rw [hp] at h1
      rw [h1, show |θ₂ - Y.2| = gammaRad Y.1 by
        rw [hθ₂_def, show Y.2 - gammaRad Y.1 - Y.2 = -gammaRad Y.1 by ring, abs_neg,
            abs_of_nonneg (gammaRad_nonneg Y.1)], cos_gammaRad hY1]
      have hy0 : Y.1 ≠ 0 := by linarith
      congr 1; field_simp; ring
    have hArc : dist (unitPt θ₁) (unitPt θ₂) ≤ θ₂ - θ₁ := by
      have h1 := dist_projExt (1, θ₁) (1, θ₂)
      have hp1 : projExt (1, θ₁) = unitPt θ₁ := by simp [projExt]
      have hp2 : projExt (1, θ₂) = unitPt θ₂ := by simp [projExt]
      rw [hp1, hp2] at h1
      rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.le)]
      have h2 : 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (θ₂ - θ₁) = 4 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
        have := Real.cos_two_mul ((θ₂ - θ₁) / 2)
        rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
      rw [h2]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have hsin := abs_le.mp (abs_sin_le_self (show 0 ≤ (θ₂ - θ₁) / 2 by linarith))
      nlinarith only [hsin.1, hsin.2]
    have htri : dist (projExt X) (projExt Y) ≤
        dist (projExt X) (unitPt θ₁) + dist (unitPt θ₁) (unitPt θ₂) + dist (unitPt θ₂) (projExt Y) := by
      linarith [dist_triangle (projExt X) (unitPt θ₂) (projExt Y), dist_triangle (projExt X) (unitPt θ₁) (unitPt θ₂)]
    rw [dist_projExt, hd, hT1, hT2] at htri
    have heq : √(X.1 ^ 2 - 1) + (θ₂ - θ₁) + √(Y.1 ^ 2 - 1) = (Y.2 - X.2) + F1 X.1 + F1 Y.1 := by
      rw [hθ₁_def, hθ₂_def]; unfold F1 gammaRad; ring
    linarith

lemma abs_rad_sub_le_dExt {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    |X.1 - Y.1| ≤ dExt X Y := by
  have hX1 : 1 ≤ X.1 := hX
  have hY1 : 1 ≤ Y.1 := hY
  calc |X.1 - Y.1| = |‖projExt X‖ - ‖projExt Y‖| := by
        rw [norm_projExt (by linarith), norm_projExt (by linarith)]
    _ ≤ ‖projExt X - projExt Y‖ := abs_norm_sub_norm_le _ _
    _ = dist (projExt X) (projExt Y) := (dist_eq_norm _ _).symm
    _ ≤ dExt X Y := euclid_le_dExt hX hY

/-! ### 5. Exact Triangle Inequality `dExt_triangle` on `Ω̃_1` -/

lemma dExt_seam_eq {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y)
    (hseam : |X.2 - Y.2| = gammaRad X.1 + gammaRad Y.1) :
    √(X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |X.2 - Y.2|) =
      |X.2 - Y.2| + F1 X.1 + F1 Y.1 := by
  have hX1 : 1 ≤ X.1 := hX
  have hY1 : 1 ≤ Y.1 := hY
  rw [hseam, Real.cos_add, cos_gammaRad hX1, cos_gammaRad hY1, sin_gammaRad hX1, sin_gammaRad hY1]
  have hx0 : X.1 ≠ 0 := by linarith
  have hy0 : Y.1 ≠ 0 := by linarith
  have h1 : X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * (1 / X.1 * (1 / Y.1) - √(X.1 ^ 2 - 1) / X.1 * (√(Y.1 ^ 2 - 1) / Y.1)) =
      (√(X.1 ^ 2 - 1) + √(Y.1 ^ 2 - 1)) ^ 2 := by
    have hrx : √(X.1 ^ 2 - 1) ^ 2 = X.1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hry : √(Y.1 ^ 2 - 1) ^ 2 = Y.1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    field_simp; nlinarith
  rw [h1, Real.sqrt_sq (by positivity)]
  unfold F1 gammaRad; ring

lemma continuousOn_dExt_snd (X : ℝ × ℝ) (hX : InOtildeOne X) :
    ContinuousOn (fun Y : ℝ × ℝ => dExt X Y) {Y | InOtildeOne Y} := by
  intro Y hY
  have hcont_c : ContinuousWithinAt (fun Z : ℝ × ℝ => √(X.1 ^ 2 + Z.1 ^ 2 - 2 * X.1 * Z.1 * Real.cos |X.2 - Z.2|)) {Z | InOtildeOne Z} Y := by
    fun_prop
  have hcont_w : ContinuousWithinAt (fun Z : ℝ × ℝ => |X.2 - Z.2| + F1 X.1 + F1 Z.1) {Z | InOtildeOne Z} Y := by
    have hF : ContinuousWithinAt (fun Z : ℝ × ℝ => F1 Z.1) {Z | InOtildeOne Z} Y :=
      (continuousOn_F1.continuousWithinAt hY).comp continuousWithinAt_fst (fun Z hZ => hZ)
    have hA : ContinuousWithinAt (fun Z : ℝ × ℝ => |X.2 - Z.2| + F1 X.1) {Z | InOtildeOne Z} Y := by fun_prop
    exact hA.add hF
  have hcont_g : ContinuousWithinAt (fun Z : ℝ × ℝ => |X.2 - Z.2| - (gammaRad X.1 + gammaRad Z.1)) {Z | InOtildeOne Z} Y := by
    have hG : ContinuousWithinAt (fun Z : ℝ × ℝ => gammaRad Z.1) {Z | InOtildeOne Z} Y :=
      (continuousOn_gammaRad.continuousWithinAt hY).comp continuousWithinAt_fst (fun Z hZ => hZ)
    have hA : ContinuousWithinAt (fun Z : ℝ × ℝ => |X.2 - Z.2|) {Z | InOtildeOne Z} Y := by fun_prop
    exact hA.sub (continuousWithinAt_const.add hG)
  rcases lt_trichotomy (|X.2 - Y.2|) (gammaRad X.1 + gammaRad Y.1) with hlt | heq | hgt
  · have hopen : ∀ᶠ Z in nhdsWithin Y {Z | InOtildeOne Z}, |X.2 - Z.2| < gammaRad X.1 + gammaRad Z.1 :=
      (hcont_g.eventually (gt_mem_nhds (sub_neg.mpr hlt))).mono (fun Z hZ => sub_neg.mp hZ)
    refine hcont_c.congr_of_eventuallyEq (hopen.mono fun Z hZ => dExt_eq_chord hZ.le) (dExt_eq_chord hlt.le)
  · rw [Metric.continuousWithinAt_iff] at hcont_c hcont_w ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hc⟩ := hcont_c ε hε
    obtain ⟨δ₂, hδ₂, hw⟩ := hcont_w ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Z hZ hdist => ?_⟩
    have hval1 : dExt X Y = √(X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos |X.2 - Y.2|) := dExt_eq_chord heq.le
    have hval2 : dExt X Y = |X.2 - Y.2| + F1 X.1 + F1 Y.1 := hval1.trans (dExt_seam_eq hX hY heq)
    by_cases hZ' : |X.2 - Z.2| ≤ gammaRad X.1 + gammaRad Z.1
    · rw [dExt_eq_chord hZ', hval1]; exact hc hZ (lt_of_lt_of_le hdist (min_le_left _ _))
    · rw [dExt_eq_wrap (lt_of_not_ge hZ'), hval2]; exact hw hZ (lt_of_lt_of_le hdist (min_le_right _ _))
  · have hopen : ∀ᶠ Z in nhdsWithin Y {Z | InOtildeOne Z}, gammaRad X.1 + gammaRad Z.1 < |X.2 - Z.2| :=
      (hcont_g.eventually (lt_mem_nhds (sub_pos.mpr hgt))).mono (fun Z hZ => sub_pos.mp hZ)
    refine hcont_w.congr_of_eventuallyEq (hopen.mono fun Z hZ => dExt_eq_wrap hZ) (dExt_eq_wrap hgt)

lemma dExt_triangle_radial {X : ℝ × ℝ} {s₁ s₂ : ℝ}
    (hX : InOtildeOne X) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    dExt X (s₂, 0) ≤ dExt X (s₁, 0) + |s₂ - s₁| := by
  have hstep : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      dExt X (b, 0) ≤ dExt X (a, 0) + (b - a) ∧ dExt X (a, 0) ≤ dExt X (b, 0) + (b - a) := by
    intro a b ha hab
    have hb : 1 ≤ b := le_trans ha hab
    have hnorm : ∀ u v : ℝ, |‖projExt (u, 0) - projExt X‖ - ‖projExt (v, 0) - projExt X‖| ≤ |u - v| := by
      intro u v
      calc |‖projExt (u, 0) - projExt X‖ - ‖projExt (v, 0) - projExt X‖|
          ≤ ‖projExt (u, 0) - projExt (v, 0)‖ := by
            simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (projExt (u, 0) - projExt X) (projExt (v, 0) - projExt X)
        _ = |u - v| := by
            rw [norm_sub_projExt]; simp [show u ^ 2 + v ^ 2 - 2 * u * v = (u - v) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    by_cases hca : |X.2 - 0| ≤ gammaRad X.1 + gammaRad a <;>
    by_cases hcb : |X.2 - 0| ≤ gammaRad X.1 + gammaRad b
    · have h1 : dExt X (a, 0) = ‖projExt (a, 0) - projExt X‖ := by rw [dExt_eq_norm_sub hca, norm_sub_rev]
      have h2 : dExt X (b, 0) = ‖projExt (b, 0) - projExt X‖ := by rw [dExt_eq_norm_sub hcb, norm_sub_rev]
      rw [h1, h2]
      have hn := abs_le.mp (hnorm b a)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hn
      exact ⟨by linarith, by linarith⟩
    · exact False.elim (hcb (by linarith [monotoneOn_gammaRad ha hb hab]))
    · have hmem : |X.2 - 0| - gammaRad X.1 ∈ Set.Icc (gammaRad a) (gammaRad b) :=
        ⟨by linarith [not_le.mp hca], by linarith⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hab (continuousOn_gammaRad.mono (fun u hu => le_trans ha hu.1)) hmem
      have hs1 : 1 ≤ s := le_trans ha hs.1
      have hseam : |X.2 - 0| = gammaRad X.1 + gammaRad s := by linarith
      have hsm_norm : ‖projExt (s, 0) - projExt X‖ = |X.2 - 0| + F1 X.1 + F1 s := by
        rw [norm_sub_rev, norm_sub_projExt]; exact dExt_seam_eq hX hs1 (Y := (s, 0)) hseam
      have h1 : dExt X (a, 0) = |X.2 - 0| + F1 X.1 + F1 a := dExt_eq_wrap (lt_of_not_ge hca)
      have h2 : dExt X (b, 0) = ‖projExt (b, 0) - projExt X‖ := by rw [dExt_eq_norm_sub hcb, norm_sub_rev]
      have hn := abs_le.mp (hnorm b s)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hn
      have hF := abs_le.mp (F1_sub_le hs1 ha)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hF
      rw [h1, h2]; exact ⟨by linarith, by linarith⟩
    · have h1 : dExt X (a, 0) = |X.2 - 0| + F1 X.1 + F1 a := dExt_eq_wrap (lt_of_not_ge hca)
      have h2 : dExt X (b, 0) = |X.2 - 0| + F1 X.1 + F1 b := dExt_eq_wrap (lt_of_not_ge hcb)
      have hF := abs_le.mp (F1_sub_le hb ha)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hF
      rw [h1, h2]; exact ⟨by linarith, by linarith⟩
  rcases le_total s₁ s₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact (hstep s₁ s₂ hs₁ hle).1
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact (hstep s₂ s₁ hs₂ hle).2

/-- Local right-hand upper-Lipschitz step for `u ↦ dExt X (r u, φ u)` at an interior point `t`. -/
lemma dExt_local_right_bound {X : ℝ × ℝ} (hX : InOtildeOne X)
    {r φ : ℝ → ℝ} {t L ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε)
    (hr_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 ≤ r u) (hrt1 : 1 < r t)
    (hcr : ContinuousOn r (Set.Icc 0 1)) (hcφ : ContinuousOn φ (Set.Icc 0 1))
    (hfc_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖projExt (r u, φ u) - projExt X‖ - ‖projExt (r t, φ t) - projExt X‖ ≤ L * |u - t|)
    {δp δm : ℝ} (hδp : 0 < δp) (hδm : 0 < δm)
    (hgp : ∀ t' ∈ Set.Icc t (min 1 (t + δp)), (1 * φ t' + F1 (r t')) - (1 * φ t + F1 (r t)) ≤ (L + ε) * (t' - t))
    (hgm : ∀ t' ∈ Set.Icc t (min 1 (t + δm)), ((-1) * φ t' + F1 (r t')) - ((-1) * φ t + F1 (r t)) ≤ (L + ε) * (t' - t)) :
    ∃ δ > 0, ∀ t' ∈ Set.Icc t (min 1 (t + δ)), dExt X (r t', φ t') - dExt X (r t, φ t) ≤ (L + ε) * (t' - t) := by
  have hcont_g : ContinuousWithinAt (fun u => |X.2 - φ u| - (gammaRad X.1 + gammaRad (r u))) (Set.Icc 0 1) t := by
    have h1 : ContinuousWithinAt (fun u => |X.2 - φ u|) (Set.Icc 0 1) t :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).continuousWithinAt.comp
        (hcφ t ⟨ht0.le, ht1.le⟩) (fun _ _ => Set.mem_univ _)
    have h2 : ContinuousWithinAt (fun u => gammaRad (r u)) (Set.Icc 0 1) t :=
      (continuousOn_gammaRad.continuousWithinAt (hr_ge t ⟨ht0.le, ht1.le⟩)).comp
        (hcr t ⟨ht0.le, ht1.le⟩) (fun u hu => hr_ge u hu)
    exact h1.sub (continuousWithinAt_const.add h2)
  have hcont_φ : ContinuousWithinAt φ (Set.Icc 0 1) t := hcφ t ⟨ht0.le, ht1.le⟩
  rcases lt_trichotomy (|X.2 - φ t|) (gammaRad X.1 + gammaRad (r t)) with hlt_g | heq_g | hgt_g
  · obtain ⟨δ₁, hδ₁, hcl⟩ := Metric.continuousWithinAt_iff.mp hcont_g
      (gammaRad X.1 + gammaRad (r t) - |X.2 - φ t|) (by linarith)
    refine ⟨δ₁ / 2, by linarith, fun t' ht' => ?_⟩
    have ht'_in : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0.le ht'.1, le_trans ht'.2 (min_le_left _ _)⟩
    have hdist : dist t' t < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
      have hle2 : t' ≤ t + δ₁ / 2 := le_trans ht'.2 (min_le_right _ _)
      linarith
    have hcl' := hcl ht'_in hdist
    rw [Real.dist_eq] at hcl'
    have hlt' : |X.2 - φ t'| ≤ gammaRad X.1 + gammaRad (r t') := by linarith [(abs_lt.mp hcl').2]
    rw [dExt_eq_norm_sub hlt', dExt_eq_norm_sub hlt_g.le, norm_sub_rev (projExt X), norm_sub_rev (projExt X)]
    have hlip := hfc_lip t' ht'_in
    rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at hlip
    nlinarith only [hlip, hε, ht'.1]
  · have hpos_gam : 0 < gammaRad X.1 + gammaRad (r t) := by linarith [gammaRad_nonneg X.1, gammaRad_pos hrt1]
    have hne_φ : X.2 ≠ φ t := fun heq => by rw [heq, sub_self, abs_zero] at heq_g; linarith
    have hval_c : dExt X (r t, φ t) = ‖projExt (r t, φ t) - projExt X‖ := by
      rw [dExt_eq_norm_sub heq_g.le, norm_sub_rev]
    have hval_w : dExt X (r t, φ t) = |X.2 - φ t| + F1 X.1 + F1 (r t) := by
      rw [hval_c, norm_sub_rev, norm_sub_projExt]
      exact dExt_seam_eq hX (hr_ge t ⟨ht0.le, ht1.le⟩) heq_g
    obtain ⟨δφ, hδφ, hclφ⟩ := Metric.continuousWithinAt_iff.mp hcont_φ (|X.2 - φ t| / 2) (by positivity)
    set δ := min (min δp δm) (δφ / 2) with hδ_def
    have hδ_pos : 0 < δ := lt_min (lt_min hδp hδm) (by linarith)
    refine ⟨δ, hδ_pos, fun t' ht' => ?_⟩
    have ht'_in : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0.le ht'.1, le_trans ht'.2 (min_le_left _ _)⟩
    by_cases hc' : |X.2 - φ t'| ≤ gammaRad X.1 + gammaRad (r t')
    · rw [hval_c, dExt_eq_norm_sub hc', norm_sub_rev (projExt X)]
      have hlip := hfc_lip t' ht'_in
      rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at hlip
      nlinarith only [hlip, hε, ht'.1]
    · have h2 : dExt X (r t', φ t') = |X.2 - φ t'| + F1 X.1 + F1 (r t') := dExt_eq_wrap (lt_of_not_ge hc')
      have hdist : dist t' t < δφ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
        have h1 : t' ≤ t + δ := le_trans ht'.2 (min_le_right _ _)
        have h2' : δ ≤ δφ / 2 := min_le_right _ _
        linarith
      have hφcl := abs_lt.mp (by simpa [Real.dist_eq] using hclφ ht'_in hdist)
      rw [hval_w, h2]
      have hδ_p : δ ≤ δp := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_m : δ ≤ δm := le_trans (min_le_left _ _) (min_le_right _ _)
      rcases lt_or_gt_of_ne hne_φ with hltφ | hgtφ
      · have habs1 : |X.2 - φ t| = φ t - X.2 := by rw [abs_sub_comm, abs_of_pos (by linarith)]
        have habs2 : |X.2 - φ t'| = φ t' - X.2 := by rw [abs_sub_comm, abs_of_pos (by linarith [habs1, hφcl.1])]
        rw [habs1, habs2]
        have hsub := hgp t' ⟨ht'.1, le_trans ht'.2 (min_le_min le_rfl (by linarith))⟩
        linarith only [hsub]
      · have habs1 : |X.2 - φ t| = X.2 - φ t := abs_of_pos (by linarith)
        have habs2 : |X.2 - φ t'| = X.2 - φ t' := abs_of_pos (by linarith [habs1, hφcl.2])
        rw [habs1, habs2]
        have hsub := hgm t' ⟨ht'.1, le_trans ht'.2 (min_le_min le_rfl (by linarith))⟩
        linarith only [hsub]
  · have hpos_gam : 0 < |X.2 - φ t| := lt_of_le_of_lt (add_nonneg (gammaRad_nonneg X.1) (gammaRad_nonneg (r t))) hgt_g
    have hne_φ : X.2 ≠ φ t := fun heq => by rw [heq, sub_self, abs_zero] at hpos_gam; linarith
    obtain ⟨δ₁, hδ₁, hclg⟩ := Metric.continuousWithinAt_iff.mp hcont_g (|X.2 - φ t| - (gammaRad X.1 + gammaRad (r t))) (by linarith)
    obtain ⟨δφ, hδφ, hclφ⟩ := Metric.continuousWithinAt_iff.mp hcont_φ (|X.2 - φ t| / 2) (by positivity)
    set δ := min (min δp δm) (min (δ₁ / 2) (δφ / 2)) with hδ_def
    have hδ_pos : 0 < δ := lt_min (lt_min hδp hδm) (lt_min (by linarith) (by linarith))
    refine ⟨δ, hδ_pos, fun t' ht' => ?_⟩
    have ht'_in : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0.le ht'.1, le_trans ht'.2 (min_le_left _ _)⟩
    have hdt : t' - t ≤ δ := by have := le_trans ht'.2 (min_le_right _ _); linarith
    have hδ_p : δ ≤ δp := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_m : δ ≤ δm := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_1 : δ ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_φ : δ ≤ δφ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hdist1 : dist t' t < δ₁ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]; linarith
    have hdistφ : dist t' t < δφ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]; linarith
    have hgt' : gammaRad X.1 + gammaRad (r t') < |X.2 - φ t'| := by
      have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hclg ht'_in hdist1)).1; linarith
    rw [dExt_eq_wrap (X := X) (Y := (r t', φ t')) hgt', dExt_eq_wrap (X := X) (Y := (r t, φ t)) hgt_g]
    have hφcl := abs_lt.mp (by simpa [Real.dist_eq] using hclφ ht'_in hdistφ)
    rcases lt_or_gt_of_ne hne_φ with hltφ | hgtφ
    · have habs1 : |X.2 - φ t| = φ t - X.2 := by rw [abs_sub_comm, abs_of_pos (by linarith)]
      have habs2 : |X.2 - φ t'| = φ t' - X.2 := by rw [abs_sub_comm, abs_of_pos (by linarith [habs1, hφcl.1])]
      rw [habs1, habs2]
      have hsub := hgp t' ⟨ht'.1, le_trans ht'.2 (min_le_min le_rfl (by linarith))⟩
      linarith only [hsub]
    · have habs1 : |X.2 - φ t| = X.2 - φ t := abs_of_pos (by linarith)
      have habs2 : |X.2 - φ t'| = X.2 - φ t' := abs_of_pos (by linarith [habs1, hφcl.2])
      rw [habs1, habs2]
      have hsub := hgm t' ⟨ht'.1, le_trans ht'.2 (min_le_min le_rfl (by linarith))⟩
      linarith only [hsub]

lemma dExt_triangle_chord {X Y Z : ℝ × ℝ}
    (hX : InOtildeOne X) (hY : InOtildeOne Y) (hZ : InOtildeOne Z)
    (hle : |Y.2 - Z.2| ≤ gammaRad Y.1 + gammaRad Z.1) :
    dExt X Z ≤ dExt X Y + ‖projExt Z - projExt Y‖ := by
  wlog hY0 : Y.2 = 0 generalizing X Y Z
  · have h1 := this (X := (X.1, X.2 - Y.2)) (Y := (Y.1, 0)) (Z := (Z.1, Z.2 - Y.2))
      hX hY hZ (by simpa [sub_eq_add_neg, abs_sub_comm] using hle) rfl
    have he1 : dExt (X.1, X.2 - Y.2) (Z.1, Z.2 - Y.2) = dExt X Z := by
      simpa [sub_eq_add_neg] using dExt_shift X Z (-Y.2)
    have he2 : dExt (X.1, X.2 - Y.2) (Y.1, 0) = dExt X Y := by
      simpa [sub_eq_add_neg] using dExt_shift X Y (-Y.2)
    have he3 : ‖projExt (Z.1, Z.2 - Y.2) - projExt (Y.1, 0)‖ = ‖projExt Z - projExt Y‖ := by
      rw [norm_sub_projExt, norm_sub_projExt]; simp [sub_eq_add_neg]
    linarith
  wlog hZ0 : 0 ≤ Z.2 generalizing X Y Z
  · have h1 := this (X := (X.1, -X.2)) (Y := (Y.1, -Y.2)) (Z := (Z.1, -Z.2))
      hX hY hZ (by simpa [hY0] using hle) (by simp [hY0]) (by linarith)
    rw [dExt_neg, dExt_neg] at h1
    have he3 : ‖projExt (Z.1, -Z.2) - projExt (Y.1, -Y.2)‖ = ‖projExt Z - projExt Y‖ := by
      rw [norm_sub_projExt, norm_sub_projExt]; simp [hY0]
    linarith
  rcases eq_or_lt_of_le hZ0 with hZeq | hZpos
  · have hYeq : Y = (Y.1, 0) := Prod.ext rfl hY0
    have hZeq' : Z = (Z.1, 0) := Prod.ext rfl hZeq.symm
    have hL : ‖projExt Z - projExt Y‖ = |Z.1 - Y.1| := by
      rw [norm_sub_projExt, hY0, ← hZeq, sub_self, abs_zero, Real.cos_zero,
          show Z.1 ^ 2 + Y.1 ^ 2 - 2 * Z.1 * Y.1 * 1 = (Z.1 - Y.1) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [hL, hYeq, hZeq']
    exact dExt_triangle_radial hX hY hZ
  have hstrict : ∀ d : ℝ, 0 < d → d < gammaRad Y.1 + gammaRad Z.1 →
      dExt X (Z.1, d) ≤ dExt X Y + ‖projExt (Z.1, d) - projExt Y‖ := by
    intro d hd0 hdlt
    have hdpi : d < Real.pi := by linarith [gammaRad_lt_half_pi hY, gammaRad_lt_half_pi hZ]
    let x : ℝ → ℝ := fun u => (1 - u) * Y.1 + u * (Z.1 * Real.cos d)
    let y : ℝ → ℝ := fun u => u * (Z.1 * Real.sin d)
    let r : ℝ → ℝ := fun u => √(x u ^ 2 + y u ^ 2)
    let φ : ℝ → ℝ := fun u => Real.arccos (x u / r u)
    let P : ℝ → ℝ × ℝ := fun u => (r u, φ u)
    let f : ℝ → ℝ := fun u => dExt X (P u)
    let L := ‖projExt (Z.1, d) - projExt Y‖
    have hY1 : 1 ≤ Y.1 := hY
    have hZ1 : 1 ≤ Z.1 := hZ
    have hr_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 ≤ r u := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · dsimp only [r, x, y]; simp only [sub_zero, one_mul, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [Real.sqrt_sq (by linarith)]; exact hY1
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · have : x 1 ^ 2 + y 1 ^ 2 = Z.1 ^ 2 := by simp only [x, y]; nlinarith [Real.sin_sq_add_cos_sq d]
          dsimp only [r]; rw [this, Real.sqrt_sq (by linarith)]; exact hZ1
        · exact (seg_norm_gt_one hY1 hZ1 hd0 hdlt hu0 hu1).le
    have hP_proj : ∀ u ∈ Set.Icc (0 : ℝ) 1, projExt (P u) = ⟨x u, y u⟩ := by
      intro u hu
      have hr0 : 0 < r u := lt_of_lt_of_le zero_lt_one (hr_ge u hu)
      have hy0 : 0 ≤ y u := mul_nonneg hu.1 (mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hd0.le hdpi.le))
      have hsq : r u ^ 2 = x u ^ 2 + y u ^ 2 := Real.sq_sqrt (by positivity)
      have hxr_le : x u / r u ≤ 1 := by
        rw [div_le_one hr0]; have : x u ^ 2 ≤ r u ^ 2 := by rw [hsq]; nlinarith
        nlinarith
      have hxr_ge : -1 ≤ x u / r u := by
        rw [le_div_iff₀ hr0]; have : x u ^ 2 ≤ r u ^ 2 := by rw [hsq]; nlinarith
        nlinarith
      apply Complex.ext
      · rw [projExt_re]; dsimp [P, φ]; rw [Real.cos_arccos hxr_ge hxr_le]; field_simp [ne_of_gt hr0]
      · rw [projExt_im]; dsimp [P, φ]; rw [Real.sin_arccos]
        have h1 : 1 - (x u / r u) ^ 2 = y u ^ 2 / r u ^ 2 := by
          have : r u ≠ 0 := ne_of_gt hr0; field_simp; linarith
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hy0, Real.sqrt_sq hr0.le]
        field_simp [ne_of_gt hr0]
    have hP0 : P 0 = Y := by
      have h0 : r 0 = Y.1 := by simp [r, x, y, Real.sqrt_sq (by linarith : 0 ≤ Y.1)]
      exact Prod.ext h0 (by simp [P, φ, h0, x, show Y.1 / Y.1 = 1 from div_self (by linarith), hY0])
    have hP1 : P 1 = (Z.1, d) := by
      have hsq : x 1 ^ 2 + y 1 ^ 2 = Z.1 ^ 2 := by simp only [x, y]; nlinarith [Real.sin_sq_add_cos_sq d]
      have h1 : r 1 = Z.1 := by simp only [r, hsq, Real.sqrt_sq (by linarith : 0 ≤ Z.1)]
      have hx1 : x 1 = Z.1 * Real.cos d := by simp only [x]; ring
      have hdiv : x 1 / r 1 = Real.cos d := by rw [h1, hx1]; field_simp [show Z.1 ≠ 0 by linarith]
      exact Prod.ext h1 (by dsimp only [P, φ]; rw [hdiv, Real.arccos_cos hd0.le hdpi.le])
    have hcont_P : ContinuousOn P (Set.Icc 0 1) := by
      have hcr : ContinuousOn r (Set.Icc 0 1) := by fun_prop
      have hcφ : ContinuousOn φ (Set.Icc 0 1) :=
        Real.continuous_arccos.comp_continuousOn
          ((by fun_prop : ContinuousOn x (Set.Icc 0 1)).div hcr
            (fun u hu => ne_of_gt (lt_of_lt_of_le zero_lt_one (hr_ge u hu))))
      exact hcr.prodMk hcφ
    have hcont_f : ContinuousOn f (Set.Icc 0 1) :=
      (continuousOn_dExt_snd X hX).comp hcont_P (fun u hu => hr_ge u hu)
    suffices h : f 1 - f 0 ≤ L * (1 - 0) by dsimp [f] at h; rw [hP0, hP1] at h; linarith
    refine sub_le_of_local_right_upper_bound zero_le_one hcont_f ?_
    intro t ht ε hε
    let dx := Z.1 * Real.cos d - Y.1
    let dy := Z.1 * Real.sin d
    have hL_eq : L = √(dx ^ 2 + dy ^ 2) := by
      dsimp [L]; rw [norm_sub_projExt, hY0, sub_zero, abs_of_pos hd0]
      congr 1; dsimp [dx, dy]; nlinarith [Real.sin_sq_add_cos_sq d]
    have hfc_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖projExt (P u) - projExt X‖ - ‖projExt (P t) - projExt X‖ ≤ L * |u - t| := by
      intro u hu
      have htri := abs_norm_sub_norm_le (projExt (P u) - projExt X) (projExt (P t) - projExt X)
      have hsub : ‖(projExt (P u) - projExt X) - (projExt (P t) - projExt X)‖ = L * |u - t| := by
        rw [sub_sub_sub_cancel_right, hP_proj u hu, hP_proj t ⟨ht.1.le, ht.2.le⟩,
            Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hL_eq]
        have hxsub : x u - x t = (u - t) * dx := by dsimp [x, dx]; ring
        have hysub : y u - y t = (u - t) * dy := by dsimp [y, dy]; ring
        rw [hxsub, hysub, show (u - t) * dx * ((u - t) * dx) + (u - t) * dy * ((u - t) * dy) =
            (dx ^ 2 + dy ^ 2) * (u - t) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
      linarith [(abs_le.mp htri).2]
    obtain ⟨hdφ, hdF⟩ := seg_polar_derivs hY hZ hd0 hdlt ht.1 ht.2
    have hrt1 : 1 < r t := seg_norm_gt_one hY hZ hd0 hdlt ht.1 ht.2
    have hrt_sq : r t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
    have hderiv_le : ∀ sign : ℝ, sign ^ 2 = 1 →
        |(sign * (x t * dy - y t * dx) + √(r t ^ 2 - 1) * (x t * dx + y t * dy)) / r t ^ 2| ≤ L := by
      intro sign hsign
      set rt := r t with hrt_def
      set u := √(rt ^ 2 - 1) with hu_def
      have hu_sq : u ^ 2 = rt ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hrt1, hrt_def])
      set A := x t * dy - y t * dx with hA_def
      set B := x t * dx + y t * dy with hB_def
      have hAB : A ^ 2 + B ^ 2 = rt ^ 2 * (dx ^ 2 + dy ^ 2) := by rw [hrt_def, hrt_sq, hA_def, hB_def]; ring
      have hcs : (sign * A + u * B) ^ 2 ≤ rt ^ 4 * (dx ^ 2 + dy ^ 2) := by
        have hnn := sq_nonneg (u * (sign * A) - B)
        have hsqA : (sign * A) ^ 2 = A ^ 2 := by rw [mul_pow, hsign, one_mul]
        nlinarith only [hAB, hu_sq, hnn, hsqA]
      rw [hL_eq]
      refine (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr ?_
      rw [sq_abs, div_pow, div_le_iff₀ (show 0 < (rt ^ 2) ^ 2 by positivity)]
      nlinarith only [hcs]
    have hloc_g : ∀ sign : ℝ, sign ^ 2 = 1 →
        ∃ δ > 0, ∀ t' ∈ Set.Icc t (min 1 (t + δ)),
          (sign * φ t' + F1 (r t')) - (sign * φ t + F1 (r t)) ≤ (L + ε) * (t' - t) := by
      intro sign hsign
      have hdg : HasDerivAt (fun u => sign * φ u + F1 (r u))
          ((sign * (x t * dy - y t * dx) + √(r t ^ 2 - 1) * (x t * dx + y t * dy)) / r t ^ 2) t := by
        convert (hdφ.const_mul sign).add hdF using 1; ring
      have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdg) ε hε
      obtain ⟨δ, hδ, hcl⟩ := hlim
      refine ⟨δ / 2, by linarith, fun t' ht' => ?_⟩
      rcases eq_or_lt_of_le ht'.1 with rfl | hlt'
      · simp
      · have hdist : dist t' t < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt')]
          have hle2 : t' ≤ t + δ / 2 := le_trans ht'.2 (min_le_right _ _)
          linarith
        have h1 := hcl (ne_of_gt hlt') hdist
        rw [Real.dist_eq, slope_def_field] at h1
        have hbd := hderiv_le sign hsign
        have hup : ((sign * φ t' + F1 (r t')) - (sign * φ t + F1 (r t))) / (t' - t) ≤ L + ε := by
          linarith [(abs_lt.mp h1).2, (abs_le.mp hbd).2]
        exact (div_le_iff₀ (sub_pos.mpr hlt')).mp hup
    obtain ⟨δp, hδp, hgp⟩ := hloc_g 1 (by norm_num)
    obtain ⟨δm, hδm, hgm⟩ := hloc_g (-1) (by norm_num)
    exact dExt_local_right_bound hX ht.1 ht.2 hε hr_ge hrt1 hcont_P.fst hcont_P.snd hfc_lip hδp hδm hgp hgm
  have hZle : Z.2 ≤ gammaRad Y.1 + gammaRad Z.1 := by
    rw [hY0, zero_sub, abs_neg, abs_of_pos hZpos] at hle; exact hle
  rcases eq_or_lt_of_le hZle with hZeq | hZlt
  · by_contra hneg
    push Not at hneg
    let lhs : ℝ → ℝ := fun d => dExt X (Z.1, d)
    let rhs : ℝ → ℝ := fun d => dExt X Y + ‖projExt (Z.1, d) - projExt Y‖
    have hcl : Continuous lhs :=
      continuousOn_univ.mp
        ((continuousOn_dExt_snd X hX).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hZ))
    have hcr : Continuous rhs := by
      have : rhs = fun d => dExt X Y + √(Z.1 ^ 2 + Y.1 ^ 2 - 2 * Z.1 * Y.1 * Real.cos |d - Y.2|) := by
        ext d; dsimp [rhs]; rw [norm_sub_projExt]
      rw [this]; fun_prop
    set η := (lhs Z.2 - rhs Z.2) / 3 with hη_def
    have hη : 0 < η := by linarith
    obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.mp (hcl.continuousAt (x := Z.2)) η hη
    obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.mp (hcr.continuousAt (x := Z.2)) η hη
    set ε := min (Z.2 / 2) (min (δ₁ / 2) (δ₂ / 2)) with hε_def
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    set d := Z.2 - ε with hd_def
    have hε1 : ε ≤ Z.2 / 2 := min_le_left _ _
    have hε2 : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε3 : ε ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hb := hstrict d (by linarith) (by linarith)
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hc1 (by rw [Real.dist_eq, show d - Z.2 = -ε by linarith, abs_neg, abs_of_pos hε]; linarith))).1
    have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hc2 (by rw [Real.dist_eq, show d - Z.2 = -ε by linarith, abs_neg, abs_of_pos hε]; linarith))).2
    dsimp [lhs, rhs] at h1 h2; linarith
  · exact hstrict Z.2 hZpos hZlt

lemma dExt_triangle_arc {X : ℝ × ℝ} (hX : InOtildeOne X) (φ₁ φ₂ : ℝ) :
    dExt X (1, φ₂) ≤ dExt X (1, φ₁) + |φ₂ - φ₁| := by
  wlog hle : φ₁ ≤ φ₂ generalizing X φ₁ φ₂
  · have h1 := this (X := (X.1, -X.2)) hX (-φ₁) (-φ₂) (by linarith)
    have he1 : dExt (X.1, -X.2) (1, -φ₂) = dExt X (1, φ₂) := dExt_neg X (1, φ₂)
    have he2 : dExt (X.1, -X.2) (1, -φ₁) = dExt X (1, φ₁) := dExt_neg X (1, φ₁)
    rw [he1, he2, show |-φ₂ - -φ₁| = |φ₂ - φ₁| by rw [show -φ₂ - -φ₁ = -(φ₂ - φ₁) by ring, abs_neg]] at h1
    exact h1
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  let f : ℝ → ℝ := fun φ => dExt X (1, φ)
  have hcont_f : ContinuousOn f (Set.Icc φ₁ φ₂) :=
    (continuousOn_dExt_snd X hX).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => show (1 : ℝ) ≤ 1 from le_rfl)
  suffices h : f φ₂ - f φ₁ ≤ 1 * (φ₂ - φ₁) by dsimp [f] at h; linarith
  refine sub_le_of_local_right_upper_bound hle hcont_f ?_
  intro φ hφ ε hε
  have hfc_lip : ∀ t' : ℝ, φ ≤ t' →
      ‖projExt (1, t') - projExt X‖ - ‖projExt (1, φ) - projExt X‖ ≤ t' - φ := by
    intro t' ht'
    have htri := (abs_le.mp (abs_norm_sub_norm_le (projExt (1, t') - projExt X) (projExt (1, φ) - projExt X))).2
    rw [sub_sub_sub_cancel_right] at htri
    have hchord : ‖projExt (1, t') - projExt (1, φ)‖ ≤ t' - φ := by
      rw [norm_sub_projExt, abs_of_nonneg (sub_nonneg.mpr ht')]
      have h1 : 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (t' - φ) = 4 * Real.sin ((t' - φ) / 2) ^ 2 := by
        have := Real.cos_two_mul ((t' - φ) / 2)
        rw [show 2 * ((t' - φ) / 2) = t' - φ by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq ((t' - φ) / 2)]
      rw [h1]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have hs := abs_le.mp (abs_sin_le_self (show 0 ≤ (t' - φ) / 2 by linarith))
      nlinarith only [hs.1, hs.2]
    linarith
  have hfw_lip : ∀ t' : ℝ, φ ≤ t' → (|X.2 - t'| + F1 X.1) - (|X.2 - φ| + F1 X.1) ≤ t' - φ := by
    intro t' ht'
    have := abs_sub_abs_le_abs_sub (X.2 - t') (X.2 - φ)
    rw [show (X.2 - t') - (X.2 - φ) = -(t' - φ) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht')] at this
    linarith
  rcases lt_trichotomy (|X.2 - φ|) (gammaRad X.1) with hlt | heq | hgt
  · refine ⟨(gammaRad X.1 - |X.2 - φ|) / 2, by linarith, fun t' ht' => ?_⟩
    have hdt : t' - φ ≤ (gammaRad X.1 - |X.2 - φ|) / 2 :=
      le_trans (sub_le_sub_right ht'.2 φ) (by linarith [min_le_right φ₂ (φ + (gammaRad X.1 - |X.2 - φ|) / 2)])
    have hlt' : |X.2 - t'| ≤ gammaRad X.1 + gammaRad 1 := by
      rw [gammaRad_one, add_zero]
      have := abs_sub_abs_le_abs_sub (X.2 - t') (X.2 - φ)
      rw [show (X.2 - t') - (X.2 - φ) = -(t' - φ) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht'.1)] at this
      linarith
    have hlt0 : |X.2 - φ| ≤ gammaRad X.1 + gammaRad 1 := by rw [gammaRad_one, add_zero]; exact hlt.le
    have h1 : f φ = ‖projExt (1, φ) - projExt X‖ := by rw [show f φ = dExt X (1, φ) from rfl, dExt_eq_norm_sub hlt0, norm_sub_rev]
    have h2 : f t' = ‖projExt (1, t') - projExt X‖ := by rw [show f t' = dExt X (1, t') from rfl, dExt_eq_norm_sub hlt', norm_sub_rev]
    rw [h1, h2]; nlinarith [hfc_lip t' ht'.1, ht'.1]
  · refine ⟨1, zero_lt_one, fun t' ht' => ?_⟩
    have heq' : |X.2 - φ| = gammaRad X.1 + gammaRad 1 := by rw [gammaRad_one, add_zero]; exact heq
    have h1c : f φ = ‖projExt (1, φ) - projExt X‖ := by rw [show f φ = dExt X (1, φ) from rfl, dExt_eq_norm_sub heq'.le, norm_sub_rev]
    have h1w : f φ = |X.2 - φ| + F1 X.1 := by
      rw [h1c, norm_sub_rev, norm_sub_projExt]
      simpa [F1_one] using dExt_seam_eq hX le_rfl (Y := (1, φ)) heq'
    by_cases hc' : |X.2 - t'| ≤ gammaRad X.1 + gammaRad 1
    · have h2 : f t' = ‖projExt (1, t') - projExt X‖ := by rw [show f t' = dExt X (1, t') from rfl, dExt_eq_norm_sub hc', norm_sub_rev]
      rw [h1c, h2]; nlinarith [hfc_lip t' ht'.1, ht'.1]
    · have h2 : f t' = |X.2 - t'| + F1 X.1 := by
        simpa [F1_one] using dExt_eq_wrap (X := X) (Y := (1, t')) (lt_of_not_ge hc')
      rw [h1w, h2]; nlinarith [hfw_lip t' ht'.1, ht'.1]
  · refine ⟨(|X.2 - φ| - gammaRad X.1) / 2, by linarith, fun t' ht' => ?_⟩
    have hdt : t' - φ ≤ (|X.2 - φ| - gammaRad X.1) / 2 :=
      le_trans (sub_le_sub_right ht'.2 φ) (by linarith [min_le_right φ₂ (φ + (|X.2 - φ| - gammaRad X.1) / 2)])
    have hgt' : gammaRad X.1 + gammaRad 1 < |X.2 - t'| := by
      rw [gammaRad_one, add_zero]
      have := abs_sub_abs_le_abs_sub (X.2 - φ) (X.2 - t')
      rw [show (X.2 - φ) - (X.2 - t') = t' - φ by ring, abs_of_nonneg (sub_nonneg.mpr ht'.1)] at this
      linarith
    have hgt0 : gammaRad X.1 + gammaRad 1 < |X.2 - φ| := by rw [gammaRad_one, add_zero]; exact hgt
    have h1 : f φ = |X.2 - φ| + F1 X.1 := by simpa [F1_one] using dExt_eq_wrap (X := X) (Y := (1, φ)) hgt0
    have h2 : f t' = |X.2 - t'| + F1 X.1 := by simpa [F1_one] using dExt_eq_wrap (X := X) (Y := (1, t')) hgt'
    rw [h1, h2]; nlinarith [hfw_lip t' ht'.1, ht'.1]

/-- Exact triangle inequality for `dExt` on `Ω̃_1 = [1, ∞) × ℝ`. -/
theorem dExt_triangle {X Y Z : ℝ × ℝ}
    (hX : InOtildeOne X) (hY : InOtildeOne Y) (hZ : InOtildeOne Z) :
    dExt X Z ≤ dExt X Y + dExt Y Z := by
  have hY1 : 1 ≤ Y.1 := hY
  have hZ1 : 1 ≤ Z.1 := hZ
  by_cases hYZ : |Y.2 - Z.2| ≤ gammaRad Y.1 + gammaRad Z.1
  · rw [dExt_eq_norm_sub hYZ, norm_sub_rev]
    exact dExt_triangle_chord hX hY hZ hYZ
  · have hYZgt : gammaRad Y.1 + gammaRad Z.1 < |Y.2 - Z.2| := lt_of_not_ge hYZ
    wlog hle : Y.2 ≤ Z.2 generalizing X Y Z
    · have hneg_abs : |-Y.2 - -Z.2| = |Y.2 - Z.2| := by
        rw [show -Y.2 - -Z.2 = -(Y.2 - Z.2) by ring, abs_neg]
      have h1 := this (X := (X.1, -X.2)) (Y := (Y.1, -Y.2)) (Z := (Z.1, -Z.2))
        hX hY hZ hY1 hZ1
        (by rw [hneg_abs]; exact hYZ)
        (by rw [hneg_abs]; exact hYZgt)
        (by linarith)
      simpa [dExt_neg] using h1
    have hd : |Y.2 - Z.2| = Z.2 - Y.2 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hd] at hYZgt
    set θ₁ := Y.2 + gammaRad Y.1 with hθ₁_def
    set θ₂ := Z.2 - gammaRad Z.1 with hθ₂_def
    have hθ : θ₁ < θ₂ := by linarith
    have h1 : dExt X (1, θ₁) ≤ dExt X Y + √(Y.1 ^ 2 - 1) := by
      have hseam : |Y.2 - (1, θ₁).2| ≤ gammaRad Y.1 + gammaRad (1, θ₁).1 := by
        simp only [gammaRad_one, add_zero, hθ₁_def, show Y.2 - (Y.2 + gammaRad Y.1) = -gammaRad Y.1 by ring,
            abs_neg, abs_of_nonneg (gammaRad_nonneg Y.1), le_rfl]
      have hnorm : ‖projExt (1, θ₁) - projExt Y‖ = √(Y.1 ^ 2 - 1) := by
        rw [norm_sub_projExt, hθ₁_def, show |Y.2 + gammaRad Y.1 - Y.2| = gammaRad Y.1 by
          rw [show Y.2 + gammaRad Y.1 - Y.2 = gammaRad Y.1 by ring, abs_of_nonneg (gammaRad_nonneg Y.1)],
            cos_gammaRad hY1]
        have hy0 : Y.1 ≠ 0 := by linarith
        congr 1; field_simp; ring
      simpa [hnorm] using dExt_triangle_chord hX hY (show InOtildeOne (1, θ₁) from le_rfl) hseam
    have h2 : dExt X (1, θ₂) ≤ dExt X (1, θ₁) + (θ₂ - θ₁) := by
      simpa [abs_of_pos (sub_pos.mpr hθ)] using dExt_triangle_arc hX θ₁ θ₂
    have h3 : dExt X Z ≤ dExt X (1, θ₂) + √(Z.1 ^ 2 - 1) := by
      have hseam : |(1, θ₂).2 - Z.2| ≤ gammaRad (1, θ₂).1 + gammaRad Z.1 := by
        simp only [gammaRad_one, zero_add, hθ₂_def, show Z.2 - gammaRad Z.1 - Z.2 = -gammaRad Z.1 by ring,
            abs_neg, abs_of_nonneg (gammaRad_nonneg Z.1), le_rfl]
      have hnorm : ‖projExt Z - projExt (1, θ₂)‖ = √(Z.1 ^ 2 - 1) := by
        rw [norm_sub_projExt, hθ₂_def, show |Z.2 - (Z.2 - gammaRad Z.1)| = gammaRad Z.1 by
          rw [show Z.2 - (Z.2 - gammaRad Z.1) = gammaRad Z.1 by ring, abs_of_nonneg (gammaRad_nonneg Z.1)],
            cos_gammaRad hZ1]
        have hz0 : Z.1 ≠ 0 := by linarith
        congr 1; field_simp; ring
      simpa [hnorm] using dExt_triangle_chord hX (show InOtildeOne (1, θ₂) from le_rfl) hZ hseam
    have hYZ_eq : dExt Y Z = √(Y.1 ^ 2 - 1) + (θ₂ - θ₁) + √(Z.1 ^ 2 - 1) := by
      rw [dExt_eq_wrap (by rw [hd]; exact hYZgt), hd, hθ₁_def, hθ₂_def]
      unfold F1 gammaRad; ring
    linarith

end MPSHorseshoe.Proofs
end
