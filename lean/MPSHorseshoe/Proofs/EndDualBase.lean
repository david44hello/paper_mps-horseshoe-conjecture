/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Calibrations
public import MPSHorseshoe.Proofs.TaylorBounds

/-!
# Appendix B Dual Bounds: Lemma B.1 and Lemma B.2

Establishes the universal half-plane and `M(α, β)` toolkit on `Ω̃_1 = [1, ∞) × ℝ` and
proves 100% unconditionally:
- `distHalfPlaneExt_ge_linear`, `Mfunc_ge_dual`, `Mfunc_symm`, `distHalfPlaneExt_real_axis_ge`;
- **Lemma B.1 (`lem_B_1_M_dual`)**: Four-regime Cauchy–Schwarz dual lower bound `Mdual α β ≤ Mfunc α β`,
  midpoint secant bound `1 / cos ((α + β)/2) - 1 ≤ Mfunc α β`, and `c064 u ≤ LambdaTilde u`;
- **Lemma B.2 (`lem_B_2_M_half_pi`)**: Exact identity `Mfunc (π/2) v = 1 + LambdaTilde v` for `v ∈ [0, π]`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Universal Half-Plane & `Mfunc` Properties -/

lemma distHalfPlaneExt_nonneg {θ : ℝ} {X : ℝ × ℝ} (hX : InOtildeOne X) :
    0 ≤ distHalfPlaneExt θ X := by
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt X (1, θ), (1, θ), halfPlane_mem_base θ, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact dExt_nonneg hX hQ.1

lemma distHalfPlaneExt_le_of_mem {θ : ℝ} {X Q : ℝ × ℝ} (hX : InOtildeOne X)
    (hQ : InHalfPlaneExt θ Q) :
    distHalfPlaneExt θ X ≤ dExt X Q := by
  unfold distHalfPlaneExt distExtSet
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨Q', hQ', rfl⟩
  exact dExt_nonneg hX hQ'.1

lemma distHalfPlaneExt_shift (θ c : ℝ) (X : ℝ × ℝ) :
    distHalfPlaneExt (θ + c) (X.1, X.2 + c) = distHalfPlaneExt θ X := by
  unfold distHalfPlaneExt distExtSet
  congr 1
  ext y
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, Q.2 - c), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · simpa [show Q.2 - c - θ = Q.2 - (θ + c) by ring] using hQ.2.1
      · simpa [show Q.2 - c - θ = Q.2 - (θ + c) by ring] using hQ.2.2
    · simpa [sub_eq_add_neg] using dExt_shift (X.1, X.2 + c) Q (-c)
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, Q.2 + c), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · simpa [show Q.2 + c - (θ + c) = Q.2 - θ by ring] using hQ.2.1
      · simpa [show Q.2 + c - (θ + c) = Q.2 - θ by ring] using hQ.2.2
    · exact dExt_shift X Q c

lemma distHalfPlaneExt_neg (θ : ℝ) (X : ℝ × ℝ) :
    distHalfPlaneExt (-θ) (X.1, -X.2) = distHalfPlaneExt θ X := by
  unfold distHalfPlaneExt distExtSet
  congr 1
  ext y
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, -Q.2), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · have : |-Q.2 - θ| = |Q.2 - -θ| := by rw [show -Q.2 - θ = -(Q.2 - -θ) by ring, abs_neg]
        rw [this]; exact hQ.2.1
      · have : Real.cos (-Q.2 - θ) = Real.cos (Q.2 - -θ) := by
          rw [show -Q.2 - θ = -(Q.2 - -θ) by ring, Real.cos_neg]
        rw [this]; exact hQ.2.2
    · simpa using dExt_neg (X.1, -X.2) Q
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q.1, -Q.2), ?_, ?_⟩
    · refine ⟨hQ.1, ?_, ?_⟩
      · have : |-Q.2 - -θ| = |Q.2 - θ| := by rw [show -Q.2 - -θ = -(Q.2 - θ) by ring, abs_neg]
        rw [this]; exact hQ.2.1
      · have : Real.cos (-Q.2 - -θ) = Real.cos (Q.2 - θ) := by
          rw [show -Q.2 - -θ = -(Q.2 - θ) by ring, Real.cos_neg]
        rw [this]; exact hQ.2.2
    · exact dExt_neg X Q

lemma distHalfPlaneExt_triangle {θ : ℝ} {X Y : ℝ × ℝ}
    (hX : InOtildeOne X) (hY : InOtildeOne Y) :
    distHalfPlaneExt θ X ≤ dExt X Y + distHalfPlaneExt θ Y := by
  have hle : distHalfPlaneExt θ X - dExt X Y ≤ distHalfPlaneExt θ Y := by
    unfold distHalfPlaneExt distExtSet
    refine le_csInf ⟨dExt Y (1, θ), (1, θ), halfPlane_mem_base θ, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have h1 : distHalfPlaneExt θ X ≤ dExt X Q := distHalfPlaneExt_le_of_mem hX hQ
    have h2 : dExt X Q ≤ dExt X Y + dExt Y Q := dExt_triangle hX hY hQ.1
    dsimp only; unfold distHalfPlaneExt distExtSet at h1; linarith
  linarith

/-- Global linear half-plane lower bound: for ALL `X ∈ Ω̃_1` and ALL `θ : ℝ`,
    `1 - X.1 * cos(X.2 - θ) ≤ distHalfPlaneExt θ X`. -/
lemma distHalfPlaneExt_ge_linear {θ : ℝ} {X : ℝ × ℝ} (hX : InOtildeOne X) :
    1 - X.1 * Real.cos (X.2 - θ) ≤ distHalfPlaneExt θ X := by
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt X (1, θ), (1, θ), halfPlane_mem_base θ, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have heuc : dist (projExt X) (projExt Q) ≤ dExt X Q := euclid_le_dExt hX hQ.1
  -- `⟨projExt Q - projExt X, e^{iθ}⟩ = Q.1 cos(Q.2 - θ) - X.1 cos(X.2 - θ) ≤ ‖projExt Q - projExt X‖`
  set dx := (projExt Q).re - (projExt X).re with hdx_def
  set dy := (projExt Q).im - (projExt X).im with hdy_def
  have hdot : dx * Real.cos θ + dy * Real.sin θ = Q.1 * Real.cos (Q.2 - θ) - X.1 * Real.cos (X.2 - θ) := by
    rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub, Real.cos_sub]; ring
  have hcs : (dx * Real.cos θ + dy * Real.sin θ) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
    have := sq_nonneg (dx * Real.sin θ - dy * Real.cos θ)
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnorm_sq : dist (projExt X) (projExt Q) ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        ← hdx_def, ← hdy_def]; ring
  have hle : dx * Real.cos θ + dy * Real.sin θ ≤ dist (projExt X) (projExt Q) := by
    nlinarith [dist_nonneg (x := projExt X) (y := projExt Q)]
  linarith [hQ.2.2]

/-- Global mirror of Lemma 2.2(3): for ALL `X ∈ Ω̃_1` and ALL `u : ℝ`,
    `u + X.2 - F1 X.1 + 1 - π/2 ≤ distHalfPlaneExt (-u) X`. -/
lemma distHalfPlaneExt_neg_cal {u : ℝ} {X : ℝ × ℝ} (hX : InOtildeOne X) :
    u + X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt (-u) X := by
  have h1 : distHalfPlaneExt (-u) X = distHalfPlaneExt u (X.1, -X.2) := by
    simpa using distHalfPlaneExt_neg u (X.1, -X.2)
  rw [h1]
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt (X.1, -X.2) (1, u), (1, u), halfPlane_mem_base u, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hlip := (abs_le.mp (psiPlus1_lipschitz hQ.1 (show InOtildeOne (X.1, -X.2) from hX))).2
  have hle := psiPlus1_le_on_halfPlane hQ
  unfold psiPlus1 at hlip hle
  rw [dExt_symm] at hlip
  dsimp only at hlip ⊢; linarith

lemma Mfunc_bddBelow (u v : ℝ) :
    BddBelow {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
      L = dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt v X} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  linarith [dExt_nonneg (show InOtildeOne (1, 0) from le_rfl) hX,
    distHalfPlaneExt_nonneg (θ := -u) hX, distHalfPlaneExt_nonneg (θ := v) hX]

lemma Mfunc_nonempty (u v : ℝ) :
    {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
      L = dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt v X}.Nonempty :=
  ⟨_, (1, 0), le_rfl, rfl⟩

lemma Mfunc_nonneg (u v : ℝ) : 0 ≤ Mfunc u v :=
  le_csInf (Mfunc_nonempty u v) (by
    rintro _ ⟨X, hX, rfl⟩
    linarith [dExt_nonneg (show InOtildeOne (1, 0) from le_rfl) hX,
      distHalfPlaneExt_nonneg (θ := -u) hX, distHalfPlaneExt_nonneg (θ := v) hX])

lemma Mfunc_le_of_witness {u v : ℝ} {X : ℝ × ℝ} (hX : InOtildeOne X) :
    Mfunc u v ≤ dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt v X :=
  csInf_le (Mfunc_bddBelow u v) ⟨X, hX, rfl⟩

lemma Mfunc_symm (u v : ℝ) : Mfunc u v = Mfunc v u := by
  unfold Mfunc
  congr 1
  ext L
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨(X.1, -X.2), hX, ?_⟩
    have h0 : dExt (1, 0) (X.1, -X.2) = dExt (1, 0) X := by
      simpa using dExt_neg (1, 0) X
    have h1 : distHalfPlaneExt (-v) (X.1, -X.2) = distHalfPlaneExt v X := distHalfPlaneExt_neg v X
    have h2 : distHalfPlaneExt u (X.1, -X.2) = distHalfPlaneExt (-u) X := by
      simpa using distHalfPlaneExt_neg (-u) X
    rw [h0, h1, h2]; ring
  · rintro ⟨X, hX, rfl⟩
    refine ⟨(X.1, -X.2), hX, ?_⟩
    have h0 : dExt (1, 0) (X.1, -X.2) = dExt (1, 0) X := by
      simpa using dExt_neg (1, 0) X
    have h1 : distHalfPlaneExt (-u) (X.1, -X.2) = distHalfPlaneExt u X := distHalfPlaneExt_neg u X
    have h2 : distHalfPlaneExt v (X.1, -X.2) = distHalfPlaneExt (-v) X := by
      simpa using distHalfPlaneExt_neg (-v) X
    rw [h0, h1, h2]; ring

/-- Universal Cauchy–Schwarz dual bound for `M(α, β)`: valid for ALL `α, β ∈ ℝ` and ALL
    `(λ, μ) ∈ [0, 1]²` with `λ² + μ² + 2 λ μ cos(α + β) ≤ 1`. -/
lemma Mfunc_ge_dual {α β lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1) :
    lam * (1 - Real.cos α) + mu * (1 - Real.cos β) ≤ Mfunc α β := by
  unfold Mfunc
  refine le_csInf (Mfunc_nonempty α β) ?_
  rintro _ ⟨X, hX, rfl⟩
  have h1 : dist (projExt (1, 0)) (projExt X) ≤ dExt (1, 0) X := euclid_le_dExt le_rfl hX
  have h2 : 1 - X.1 * Real.cos (X.2 + α) ≤ distHalfPlaneExt (-α) X := by
    simpa [sub_neg_eq_add] using distHalfPlaneExt_ge_linear (θ := -α) hX
  have h3 : 1 - X.1 * Real.cos (X.2 - β) ≤ distHalfPlaneExt β X :=
    distHalfPlaneExt_ge_linear (θ := β) hX
  have h2nn : 0 ≤ distHalfPlaneExt (-α) X := distHalfPlaneExt_nonneg hX
  have h3nn : 0 ≤ distHalfPlaneExt β X := distHalfPlaneExt_nonneg hX
  -- Let `wx = X.1 cos X.2 - 1`, `wy = X.1 sin X.2`, `vx = lam cos α + mu cos β`, `vy = -lam sin α + mu sin β`.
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
  have hmul2 : lam * (1 - X.1 * Real.cos (X.2 + α)) ≤ distHalfPlaneExt (-α) X := by
    nlinarith only [hlam0, hlam1, h2, h2nn]
  have hmul3 : mu * (1 - X.1 * Real.cos (X.2 - β)) ≤ distHalfPlaneExt β X := by
    nlinarith only [hmu0, hmu1, h3, h3nn]
  linarith only [h1, hdot, hle_w, hmul2, hmul3]

/-! ### 2. Exact Proof of Lemma B.1 (`lem_B_1_M_dual`) -/

lemma Mdual_symm (α β : ℝ) : Mdual α β = Mdual β α := by
  unfold Mdual
  have h1 : min (1 - Real.cos α) (1 - Real.cos β) = min (1 - Real.cos β) (1 - Real.cos α) := min_comm _ _
  have h2 : max (1 - Real.cos α) (1 - Real.cos β) = max (1 - Real.cos β) (1 - Real.cos α) := max_comm _ _
  have h3 : α + β = β + α := add_comm α β
  simp only [h1, h2, h3]

lemma lem_B_1_part1 {α β : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2) :
    Mdual α β ≤ Mfunc α β ∧
    ((α + β) / 2 ≤ Real.pi / 3 → 1 / Real.cos ((α + β) / 2) - 1 ≤ Mfunc α β) := by
  constructor
  · -- WLOG `α ≤ β`, so `A = 1 - cos α ≤ 1 - cos β = B`!
    wlog hle : α ≤ β generalizing α β
    · rw [Mdual_symm, Mfunc_symm]
      exact this hβ0 hβ hα0 hα (le_of_not_ge hle)
    have hcos_anti : Real.cos β ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_pos]⟩ ⟨hβ0, by linarith [Real.pi_pos]⟩ hle
    set A := 1 - Real.cos α with hA_def
    set B := 1 - Real.cos β with hB_def
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := by linarith [Real.cos_le_one α]
    have hB0 : 0 ≤ B := by linarith [Real.cos_le_one β]
    set θ := α + β with hθ_def
    have hθ0 : 0 ≤ θ := by linarith
    have hθpi : θ ≤ Real.pi := by linarith
    unfold Mdual
    simp only [← hA_def, ← hB_def, ← hθ_def, min_eq_left hAB, max_eq_right hAB]
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    split_ifs with h0 h1 h2 h3
    · exact Mfunc_nonneg α β
    · -- Regime 1: `2π/3 ≤ θ` -> `λ = 1, μ = 1`, `cos θ ≤ -1/2`
      have hcos : Real.cos θ ≤ -(1 / 2 : ℝ) := by
        rw [← hcos23]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hθ0, hθpi⟩ h1
      have h := Mfunc_ge_dual (α := α) (β := β) (lam := 1) (mu := 1)
        zero_le_one le_rfl zero_le_one le_rfl (by linarith)
      linarith
    · -- Regime 2: `π/2 < θ < 2π/3` and `B cos θ ≤ A cos (2θ)` -> `λ = -2 cos θ, μ = 1`
      have hθlt : θ < 2 * Real.pi / 3 := lt_of_not_ge h1
      have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h2.1 (by linarith)
      have hcos_gt : -(1 / 2 : ℝ) < Real.cos θ := by
        rw [← hcos23]
        exact Real.strictAntiOn_cos ⟨hθ0, hθpi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθlt
      have h := Mfunc_ge_dual (α := α) (β := β) (lam := -2 * Real.cos θ) (mu := 1)
        (by linarith) (by linarith) zero_le_one le_rfl (by rw [← hθ_def]; nlinarith)
      linarith
    · -- Regime 3: `θ ≤ π/2` and `A ≤ B cos θ` -> `λ = 0, μ = 1`
      have h := Mfunc_ge_dual (α := α) (β := β) (lam := 0) (mu := 1)
        le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
      linarith
    · -- Regime 4: unconstrained boundary ellipse maximizer `(λ*, μ*) ∈ [0, 1]²`!
      have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      have hθlt : θ < 2 * Real.pi / 3 := lt_of_not_ge h1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [Real.pi_pos])
      have hBpos : 0 < B := by
        have hβpos : 0 < β := by linarith
        have : Real.cos β < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hβ0, by linarith [Real.pi_pos]⟩ hβpos
        linarith
      have hrad_pos : 0 < A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := by
        have hcos_lt1 : Real.cos θ < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0, hθpi⟩ hθpos
        have hsq : (A - B) ^ 2 + 2 * A * B * (1 - Real.cos θ) = A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := by ring
        rcases eq_or_lt_of_le hA0 with hAeq | hApos
        · rw [← hAeq]; nlinarith
        · have hprod : 0 < 2 * A * B * (1 - Real.cos θ) := by
            have h1c : 0 < 1 - Real.cos θ := by linarith
            positivity
          nlinarith only [hsq, sq_nonneg (A - B), hprod]
      set R := √(A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ) with hR_def
      have hRpos : 0 < R := Real.sqrt_pos.mpr hrad_pos
      have hRsq : R ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := Real.sq_sqrt hrad_pos.le
      set lam := (A - B * Real.cos θ) / (Real.sin θ * R) with hlam_def
      set mu := (B - A * Real.cos θ) / (Real.sin θ * R) with hmu_def
      have hden_pos : 0 < Real.sin θ * R := mul_pos hsin_pos hRpos
      have hlam0 : 0 ≤ lam := by
        rw [hlam_def, div_nonneg_iff]; left
        refine ⟨?_, hden_pos.le⟩
        rcases le_or_gt θ (Real.pi / 2) with hle2 | hgt2
        · have : ¬(A ≤ B * Real.cos θ) := fun hc => h3 ⟨hle2, hc⟩
          linarith
        · have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt2 (by linarith)
          nlinarith
      have hmu0 : 0 ≤ mu := by
        rw [hmu_def, div_nonneg_iff]; left
        refine ⟨?_, hden_pos.le⟩
        nlinarith [Real.cos_le_one θ]
      have hmu1 : mu ≤ 1 := by
        rw [hmu_def, div_le_one hden_pos]
        -- `B - A cos θ ≤ sin θ * R ↔ (B - A cos θ)² ≤ sin² θ * (A² + B² - 2 A B cos θ)`
        -- Difference = `sin² θ (A² + B² - 2AB cos θ) - (B - A cos θ)² = A² (sin² θ - cos² θ) + 2AB cos θ (1 - sin² θ) - B² cos² θ`
        -- Wait: `sin² θ (A² + B² - 2AB cos θ) - (B - A cos θ)² = (A² - B² cos² θ) ...`
        -- Let's factor cleanly! `sin² θ (A² + B² - 2AB cos θ) - (B - A cos θ)² = A² (1 - 2 cos² θ) + 2 A B cos³ θ - B² cos² θ`
        -- `= -A² cos(2θ) + 2AB cos³ θ - B² cos² θ`? Wait: check `(B cos θ - A cos(2θ))`!
        -- `A² (1 - 2 cos² θ) + 2AB cos³ θ - B² cos² θ = (A - B cos θ) * (A - ...)`? NO:
        -- `(B - A cos θ)² = B² - 2AB cos θ + A² cos² θ`
        -- `sin² θ (A² + B² - 2AB cos θ) = (1 - cos² θ)(A² + B² - 2AB cos θ)`
        -- Subtract: `A²(1 - 2 cos² θ) + 2AB cos³ θ - B² cos² θ = -(A cos(2θ) - B cos θ) * ...`?
        -- WAIT: at `A = B cos θ / cos(2θ)`:
        -- `B² cos² θ / cos²(2θ) * (-cos(2θ)) + 2 B² cos⁴ θ / cos(2θ) - B² cos² θ`
        -- `= B² cos² θ / cos(2θ) * (-1 + 2 cos² θ - cos(2θ)) = 0`!!
        -- YES!! EXACT FACTORIZATION:
        -- `(1 - cos² θ)(A² + B² - 2AB cos θ) - (B - A cos θ)² = (A - B cos θ) * (-A cos(2θ) + B cos θ)`?
        -- CHECK: `(A - B cos θ)(-A (2 cos² θ - 1) + B cos θ) = A² (1 - 2 cos² θ) + A B cos θ (1 + 2 cos² θ - 1) - B² cos² θ`
        -- `= A² (1 - 2 cos² θ) + 2 A B cos³ θ - B² cos² θ`!! EXACT IDENTITY!!
        have hfac : (Real.sin θ * R) ^ 2 - (B - A * Real.cos θ) ^ 2 =
            (A - B * Real.cos θ) * (B * Real.cos θ - A * Real.cos (2 * θ)) := by
          rw [mul_pow, hRsq, Real.cos_two_mul]
          have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith only [Real.sin_sq_add_cos_sq θ]
          rw [hpyth]; ring
        have hpos1 : 0 ≤ A - B * Real.cos θ := by
          have := hlam0; rw [hlam_def, div_nonneg_iff] at this
          rcases this with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        have hpos2 : 0 ≤ B * Real.cos θ - A * Real.cos (2 * θ) := by
          rcases le_or_gt θ (Real.pi / 2) with hle2 | hgt2
          · have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle2⟩
            have h2θ : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
            -- `B cos θ - A (2 cos² θ - 1) = (B - A cos θ) cos θ + A (1 - cos² θ) ≥ 0`!
            have hpyth := Real.sin_sq_add_cos_sq θ
            rw [h2θ]; nlinarith [sq_nonneg (Real.sin θ)]
          · have : ¬(B * Real.cos θ ≤ A * Real.cos (2 * θ)) := fun hc => h2 ⟨hgt2, hc⟩
            linarith
        have hsq_le : (B - A * Real.cos θ) ^ 2 ≤ (Real.sin θ * R) ^ 2 := by nlinarith only [hfac, hpos1, hpos2]
        nlinarith only [hsq_le, hden_pos]
      have hlam1 : lam ≤ 1 := by
        -- Since `A ≤ B` and `1 + cos θ ≥ 0`, `A - B cos θ ≤ B - A cos θ`, so `lam ≤ mu ≤ 1`!
        have h1 : A - B * Real.cos θ ≤ B - A * Real.cos θ := by
          have : (B - A * Real.cos θ) - (A - B * Real.cos θ) = (B - A) * (1 + Real.cos θ) := by ring
          nlinarith [Real.neg_one_le_cos θ]
        exact le_trans (div_le_div_of_nonneg_right h1 hden_pos.le) hmu1
      have hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 := by
        rw [hlam_def, hmu_def, ← hθ_def]
        have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith only [Real.sin_sq_add_cos_sq θ]
        have hne1 : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
        have hne2 : R ≠ 0 := ne_of_gt hRpos
        have heq : ((A - B * Real.cos θ) / (Real.sin θ * R)) ^ 2 +
            ((B - A * Real.cos θ) / (Real.sin θ * R)) ^ 2 +
            2 * ((A - B * Real.cos θ) / (Real.sin θ * R)) *
                ((B - A * Real.cos θ) / (Real.sin θ * R)) * Real.cos θ = 1 := by
          field_simp
          rw [hRsq, hpyth]; ring
        exact heq.le
      have hval : lam * A + mu * B = R / Real.sin θ := by
        rw [hlam_def, hmu_def]
        have hne1 : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
        have hne2 : R ≠ 0 := ne_of_gt hRpos
        field_simp
        rw [hRsq]; ring
      have h := Mfunc_ge_dual hlam0 hlam1 hmu0 hmu1 hnorm
      rw [← hA_def, ← hB_def, hval] at h
      exact h
  · -- Midpoint secant bound for `w = (α + β) / 2 ≤ π / 3`
    intro hw
    set w := (α + β) / 2 with hw_def
    set d := (β - α) / 2 with hd_def
    have hw0 : 0 ≤ w := by linarith
    have hcos_w_ge : (1 / 2 : ℝ) ≤ Real.cos w := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hw0, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hw
    have hcos_w_pos : 0 < Real.cos w := by linarith
    set lam := 1 / (2 * Real.cos w) with hlam_def
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := by rw [hlam_def, div_le_one (by positivity)]; linarith
    have hnorm : lam ^ 2 + lam ^ 2 + 2 * lam * lam * Real.cos (α + β) ≤ 1 := by
      have h2w : α + β = 2 * w := by rw [hw_def]; ring
      rw [h2w, Real.cos_two_mul, hlam_def]
      have hcne : Real.cos w ≠ 0 := ne_of_gt hcos_w_pos
      have heq : (1 / (2 * Real.cos w)) ^ 2 + (1 / (2 * Real.cos w)) ^ 2 +
          2 * (1 / (2 * Real.cos w)) * (1 / (2 * Real.cos w)) * (2 * Real.cos w ^ 2 - 1) = 1 := by
        field_simp; ring
      exact heq.le
    have hdual := Mfunc_ge_dual hlam0 hlam1 hlam0 hlam1 hnorm
    have hsum : (1 - Real.cos α) + (1 - Real.cos β) = 2 * (1 - Real.cos w * Real.cos d) := by
      have hαeq : α = w - d := by rw [hw_def, hd_def]; ring
      have hβeq : β = w + d := by rw [hw_def, hd_def]; ring
      rw [hαeq, hβeq, Real.cos_sub, Real.cos_add]; ring
    have hge : 1 / Real.cos w - 1 ≤ lam * (1 - Real.cos α) + lam * (1 - Real.cos β) := by
      have hlhs : lam * (1 - Real.cos α) + lam * (1 - Real.cos β) = (1 - Real.cos w * Real.cos d) / Real.cos w := by
        rw [← mul_add, hsum, hlam_def]; field_simp [ne_of_gt hcos_w_pos]
      rw [hlhs]
      have hcd : Real.cos d ≤ 1 := Real.cos_le_one d
      have h1 : 1 - Real.cos w ≤ 1 - Real.cos w * Real.cos d := by nlinarith
      have h2 : 1 / Real.cos w - 1 = (1 - Real.cos w) / Real.cos w := by field_simp [ne_of_gt hcos_w_pos]
      rw [h2]; exact div_le_div_of_nonneg_right h1 hcos_w_pos.le
    linarith

lemma lem_B_1_part2 {u : ℝ} (hu : 0 ≤ u) : c064 u ≤ LambdaTilde u := by
  unfold LambdaTilde
  split_ifs with h1 h2
  · -- `0 ≤ u ≤ π/6`
    rcases le_or_gt u (3 / 10 : ℝ) with h030 | hgt030
    · exact c064_le_g1_half_of_le_030 hu h030
    · -- `0.30 < u ≤ π/6`: `c064 u ≤ muBar u = (sec u - 1)/2 ≤ 2 sin u (1 - cos u)` since `2 sin(2u) ≥ 1`!
      have hu_psi0 : u ≤ psi0 := by linarith [psi0_bounds.1, Real.pi_lt_d4]
      have hu_uCap : u ≤ uCap := by linarith [uCap_bounds.1, Real.pi_lt_d4]
      have hle1 : c064 u ≤ (1 / Real.cos u - 1) / 2 := by
        rw [← muBar_eq_sec_of_le_psi0 hu_psi0]; exact c064_le_muBar_of_le_uCap hu hu_uCap
      have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      -- `(1/cos u - 1)/2 ≤ 2 sin u (1 - cos u) ↔ (1 - cos u) ≤ 4 sin u cos u (1 - cos u) ↔ 1 ≤ 2 sin(2u)`!
      have h2u_ge : Real.pi / 6 ≤ 2 * u := by linarith [Real.pi_lt_d4]
      have h2u_le : 2 * u ≤ Real.pi / 3 := by linarith
      have hsin2u : (1 / 2 : ℝ) ≤ Real.sin (2 * u) := by
        rw [← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h2u_ge
      have hsin2 : 2 * Real.sin u * Real.cos u = Real.sin (2 * u) := (Real.sin_two_mul u).symm
      have hdiff : 2 * Real.sin u * (1 - Real.cos u) - (1 / Real.cos u - 1) / 2 =
          (1 - Real.cos u) * (2 * Real.sin (2 * u) - 1) / (2 * Real.cos u) := by
        rw [← hsin2]; field_simp [ne_of_gt hc]
      have hnn : 0 ≤ (1 - Real.cos u) * (2 * Real.sin (2 * u) - 1) / (2 * Real.cos u) := by
        have h1c : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
        have h2s : 0 ≤ 2 * Real.sin (2 * u) - 1 := by linarith
        positivity
      linarith
  · -- `π/6 < u ≤ π/2`
    push Not at h1
    rcases le_or_gt u psi0 with hle_psi0 | hgt_psi0
    · have hu_uCap : u ≤ uCap := le_trans hle_psi0 (by linarith [psi0_bounds.2, uCap_bounds.1])
      have hle1 : c064 u ≤ (1 / Real.cos u - 1) / 2 := by
        rw [← muBar_eq_sec_of_le_psi0 hle_psi0]; exact c064_le_muBar_of_le_uCap hu hu_uCap
      have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      have hc_ge : (1 / 2 : ℝ) ≤ Real.cos u := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hu, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [psi0_bounds.2, Real.pi_gt_three])
      have hdiff : (1 - Real.cos u) - (1 / Real.cos u - 1) / 2 =
          (2 * Real.cos u - 1) * (1 - Real.cos u) / (2 * Real.cos u) := by
        field_simp [ne_of_gt hc]
      have hnn : 0 ≤ (2 * Real.cos u - 1) * (1 - Real.cos u) / (2 * Real.cos u) := by
        have h1c : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
        have h2c : 0 ≤ 2 * Real.cos u - 1 := by linarith
        positivity
      linarith
    · -- `psi0 < u ≤ π/2`:
      rcases le_or_gt u uCap with hle_uCap | hgt_uCap
      · have hle1 : c064 u ≤ (u - bSuper) / 2 := by
          rw [← muBar_eq_lin_of_ge_psi0 hgt_psi0]; exact c064_le_muBar_of_le_uCap hu hle_uCap
        -- `1 - cos u - (u - bSuper)/2` has derivative `sin u - 1/2 ≥ sin(π/6) - 1/2 = 0` on `[psi0, π/2]`!
        suffices h : (u - bSuper) / 2 ≤ 1 - Real.cos u by linarith
        let f : ℝ → ℝ := fun x => 1 - Real.cos x - (x - bSuper) / 2
        have hf0 : 0 ≤ f psi0 := by
          dsimp [f]; linarith [psi0_bounds.2, bSuper_bounds.1, cos_psi0_bounds.2]
        have hcont : ContinuousOn f (Set.Icc psi0 u) := by fun_prop
        have hdiff : ∀ x ∈ Set.Ioo psi0 u, HasDerivAt f (Real.sin x - 1 / 2) x := by
          intro x _
          have hA : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
            convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
          have hB : HasDerivAt (fun y : ℝ => (y - bSuper) / 2) (1 / 2) x := by
            convert ((hasDerivAt_id' x).sub_const bSuper).div_const 2 using 1
          exact hA.sub hB
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hgt_psi0 hcont hdiff
        have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin c := by
          rw [← Real.sin_pi_div_six]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [hc.1, psi0_bounds.1, Real.pi_pos], by linarith [hc.2]⟩
            (by linarith [hc.1, psi0_bounds.1, Real.pi_lt_d4])
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt_psi0))] at hslope
        have hfu : 0 ≤ f u := by nlinarith
        dsimp [f] at hfu; linarith
      · -- `uCap < u ≤ π/2`: `c064 u = u - 0.64`, `1 - cos u - (u - 0.64)` decreases on `[uCap, π/2]` to `1 - π/2 + 0.64 > 0`!
        rw [c064_eq_of_ge_uCap hgt_uCap.le]
        suffices h : 0 ≤ (1 - Real.cos u) - (u - 64 / 100) by linarith
        let f : ℝ → ℝ := fun x => (1 - Real.cos x) - (x - 64 / 100)
        have hfpi : 0 ≤ f (Real.pi / 2) := by
          dsimp [f]; rw [Real.cos_pi_div_two]; linarith [Real.pi_lt_d4]
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact hfpi
        · have hcont : ContinuousOn f (Set.Icc u (Real.pi / 2)) := by fun_prop
          have hdiff : ∀ x ∈ Set.Ioo u (Real.pi / 2), HasDerivAt f (Real.sin x - 1) x := by
            intro x _
            have hA : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
              convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
            have hB : HasDerivAt (fun y : ℝ => y - 64 / 100) 1 x := (hasDerivAt_id' x).sub_const _
            exact hA.sub hB
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
          have hder : Real.sin c - 1 ≤ 0 := by linarith [Real.sin_le_one c]
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
          have hfu : 0 ≤ f u := by nlinarith only [hslope, hder, hlt, hfpi]
          exact hfu
  · -- `π/2 < u`: `u > uCap`, so `c064 u = u - 0.64 ≤ u + 1 - π/2`!
    push Not at h2
    rw [c064_eq_of_ge_uCap (by linarith [uCap_bounds.2, Real.pi_gt_three])]
    linarith [Real.pi_lt_d4]

/-- **Lemma B.1 (`lem_B_1_M_dual`):** 100% unconditional. -/
theorem lem_B_1_M_dual :
    (∀ α β : ℝ, 0 ≤ α → α ≤ Real.pi / 2 → 0 ≤ β → β ≤ Real.pi / 2 →
      Mdual α β ≤ Mfunc α β ∧
      ((α + β) / 2 ≤ Real.pi / 3 → 1 / Real.cos ((α + β) / 2) - 1 ≤ Mfunc α β)) ∧
    (∀ u : ℝ, 0 ≤ u → c064 u ≤ LambdaTilde u) :=
  ⟨fun _ _ hα0 hα hβ0 hβ => lem_B_1_part1 hα0 hα hβ0 hβ, fun _ hu => lem_B_1_part2 hu⟩

/-! ### 3. Real-Axis Crossing Bound and Exact Proof of Lemma B.2 (`lem_B_2_M_half_pi`) -/

/-- Auxiliary elementary trig inequality: for `α ∈ [0, π/2)`, `1 + α ≤ (1 + sin α) / cos α`. -/
lemma one_add_le_one_add_sin_div_cos {α : ℝ} (h0 : 0 ≤ α) (hpi : α < Real.pi / 2) :
    1 + α ≤ (1 + Real.sin α) / Real.cos α := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  rw [le_div_iff₀ hc]
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => 1 + Real.sin t - (1 + t) * Real.cos t)
    (f' := fun t => (1 + t) * Real.sin t) h0 (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 + Real.sin u) (Real.cos t) t :=
        (hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_sin t) |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ => (1 + u) * Real.cos u) (1 * Real.cos t + (1 + t) * (-Real.sin t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) |>.congr_deriv (by ring)).mul (Real.hasDerivAt_cos t)
      convert h1.sub h2 using 1; ring)
    (fun t ht => mul_nonneg (by linarith [ht.1]) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])))
  linarith

/-- For `s ≥ 1` and `v = π/2 + η` (`η ∈ [0, π/2]`), `1 + η ≤ distHalfPlaneExt v (s, 0)` (in fact
    `F1 s + 1 + η ≤ distHalfPlaneExt v (s, 0)` whenever `gammaRad s ≤ η`). -/
lemma distHalfPlaneExt_real_axis_ge {s η : ℝ} (hs : 1 ≤ s) (hη0 : 0 ≤ η) (hηpi : η ≤ Real.pi / 2) :
    1 + η ≤ distHalfPlaneExt (Real.pi / 2 + η) (s, 0) ∧
    (gammaRad s ≤ η → F1 s + 1 + η ≤ distHalfPlaneExt (Real.pi / 2 + η) (s, 0)) := by
  have hpart2 : gammaRad s ≤ η → F1 s + 1 + η ≤ distHalfPlaneExt (Real.pi / 2 + η) (s, 0) := by
    intro hgam_le
    unfold distHalfPlaneExt distExtSet
    refine le_csInf ⟨dExt (s, 0) (1, Real.pi / 2 + η), (1, Real.pi / 2 + η), halfPlane_mem_base _, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ1 : 1 ≤ Q.1 := hQ.1
    have hQφ_gt : η < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
    have hQφ_pos : 0 < Q.2 := lt_of_le_of_lt hη0 hQφ_gt
    by_cases hwrap : |0 - Q.2| ≤ gammaRad s + gammaRad Q.1
    · -- Straight chord: project `projExt Q - (s, 0)` onto `e^{i(γ(s) + π/2)}`!
      dsimp only; rw [dExt_eq_norm_sub (X := (s, 0)) (Y := Q) hwrap]
      set γ := gammaRad s with hγ_def
      have hγ0 : 0 ≤ γ := gammaRad_nonneg s
      have hγ_lt : γ < Real.pi / 2 := gammaRad_lt_half_pi hs
      have hQφ_lt : Q.2 ≤ γ + gammaRad Q.1 := by simpa [abs_of_pos hQφ_pos] using hwrap
      have hQ_le : Q.2 - γ ≤ gammaRad Q.1 := by linarith
      have hdot1 : 1 ≤ Q.1 * Real.cos (Q.2 - γ) := by
        have hcos := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩
          ⟨gammaRad_nonneg Q.1, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩ hQ_le
        have h1 : Q.1 * Real.cos (gammaRad Q.1) = 1 := by rw [cos_gammaRad hQ1]; field_simp [show Q.1 ≠ 0 by linarith]
        nlinarith only [hcos, h1, hQ1]
      have hdot2 : 1 ≤ Q.1 * Real.cos (Q.2 - (Real.pi / 2 + η)) := hQ.2.2
      set α := η - γ with hα_def
      have hα0 : 0 ≤ α := by linarith
      have hαlt : α < Real.pi / 2 := by
        have hQlt : Q.2 - γ < Real.pi / 2 := lt_of_le_of_lt hQ_le (gammaRad_lt_half_pi hQ1)
        linarith
      have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαlt⟩
      have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
      have hvec : Real.cos α * (Q.1 * Real.cos (Q.2 - (γ + Real.pi / 2))) =
          Q.1 * Real.cos (Q.2 - (Real.pi / 2 + η)) + Real.sin α * (Q.1 * Real.cos (Q.2 - γ)) := by
        set φ0 := Q.2 - (γ + Real.pi / 2)
        have h1 : Q.2 - (Real.pi / 2 + η) = φ0 - α := by dsimp [φ0]; rw [hα_def]; ring
        have h2 : Q.2 - γ = φ0 + Real.pi / 2 := by dsimp [φ0]; ring
        rw [h1, Real.cos_sub φ0 α, h2, Real.cos_add_pi_div_two]
        ring
      have hQ_proj : (1 + Real.sin α) / Real.cos α ≤ Q.1 * Real.cos (Q.2 - (γ + Real.pi / 2)) := by
        rw [div_le_iff₀ hcα]; nlinarith
      have hZ_proj : s * Real.cos (0 - (γ + Real.pi / 2)) = -√(s ^ 2 - 1) := by
        rw [zero_sub, Real.cos_neg, Real.cos_add_pi_div_two, sin_gammaRad hs]
        have hs0 : s ≠ 0 := by linarith
        field_simp
      -- Cauchy-Schwarz: `⟨projExt Q - projExt (s, 0), e^{i(γ + π/2)}⟩ ≤ ‖projExt (s, 0) - projExt Q‖`!
      set θu := γ + Real.pi / 2
      set dx := (projExt Q).re - (projExt (s, 0)).re with hdx_def
      set dy := (projExt Q).im - (projExt (s, 0)).im with hdy_def
      have hdot_u : dx * Real.cos θu + dy * Real.sin θu =
          Q.1 * Real.cos (Q.2 - θu) - s * Real.cos (0 - θu) := by
        rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub, Real.cos_sub]; ring
      have hnorm_sq : ‖projExt (s, 0) - projExt Q‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
        rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            ← hdx_def, ← hdy_def]; ring
      have hcs : (dx * Real.cos θu + dy * Real.sin θu) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
        have := sq_nonneg (dx * Real.sin θu - dy * Real.cos θu)
        nlinarith [Real.sin_sq_add_cos_sq θu]
      have hle_norm : Q.1 * Real.cos (Q.2 - θu) - s * Real.cos (0 - θu) ≤ ‖projExt (s, 0) - projExt Q‖ := by
        rw [← hdot_u]; nlinarith [norm_nonneg (projExt (s, 0) - projExt Q)]
      have htrig := one_add_le_one_add_sin_div_cos hα0 hαlt
      have hF1 : F1 s = √(s ^ 2 - 1) - γ := by unfold F1; rw [hγ_def]; rfl
      linarith
    · -- Wrapping: `dExt (s, 0) Q = Q.2 + F1 s + F1 Q.1 ≥ F1 s + (1 + η)` via `psiPlus1_le_on_halfPlane`!
      dsimp only; rw [dExt_eq_wrap (X := (s, 0)) (Y := Q) (lt_of_not_ge hwrap), zero_sub, abs_neg, abs_of_pos hQφ_pos]
      have hpsi := psiPlus1_le_on_halfPlane hQ
      unfold psiPlus1 at hpsi
      linarith
  refine ⟨?_, hpart2⟩
  rcases le_or_gt (gammaRad s) η with hle | hgt
  · linarith [hpart2 hle, F1_nonneg hs]
  · -- `η < γ(s) < π/2`, so `1 / cos η < s`, hence `1 + s sin η ≥ 1 + tan η ≥ 1 + η`!
    have hηlt : η < Real.pi / 2 := lt_trans hgt (gammaRad_lt_half_pi hs)
    have hcη : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hηlt⟩
    have hcos_lt : Real.cos (gammaRad s) < Real.cos η :=
      Real.strictAntiOn_cos ⟨hη0, by linarith [Real.pi_pos]⟩
        ⟨gammaRad_nonneg s, by linarith [gammaRad_lt_half_pi hs, Real.pi_pos]⟩ hgt
    rw [cos_gammaRad hs] at hcos_lt
    have hs_gt : 1 / Real.cos η < s := by
      rw [div_lt_iff₀ hcη]
      have hs0 : 0 < s := by linarith
      have : 1 = s * (1 / s) := by field_simp
      nlinarith
    have hlin := distHalfPlaneExt_ge_linear (θ := Real.pi / 2 + η) (X := (s, 0)) hs
    have hcos_eq : Real.cos (0 - (Real.pi / 2 + η)) = -Real.sin η := by
      rw [zero_sub, Real.cos_neg, add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
    rw [hcos_eq] at hlin
    have hsη : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi hη0 (by linarith [Real.pi_pos])
    have htan : η ≤ Real.tan η := by
      have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.tan t - t)
        (f' := fun t => 1 / Real.cos t ^ 2 - 1) hη0 (by simp)
        (fun t ht => (Real.hasDerivAt_tan (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩))).sub (hasDerivAt_id' t))
        (fun t ht => by
          have hc' : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [sub_nonneg, one_le_div (by positivity)]
          nlinarith [Real.cos_le_one t])
      linarith
    have hprod : Real.tan η ≤ s * Real.sin η := by
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv, mul_comm]
      have : (Real.cos η)⁻¹ = 1 / Real.cos η := by rw [one_div]
      rw [this]; nlinarith
    linarith

/-- For ANY `X ∈ Ω̃_1` with `X.2 ≤ 0` and `η ∈ [0, π/2]`, `1 + η ≤ distHalfPlaneExt (π/2 + η) X`. -/
lemma distHalfPlaneExt_neg_angle_ge {X : ℝ × ℝ} {η : ℝ}
    (hX : InOtildeOne X) (hXφ : X.2 ≤ 0) (hη0 : 0 ≤ η) (hηpi : η ≤ Real.pi / 2) :
    1 + η ≤ distHalfPlaneExt (Real.pi / 2 + η) X := by
  have hX1 : 1 ≤ X.1 := hX
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt X (1, Real.pi / 2 + η), (1, Real.pi / 2 + η), halfPlane_mem_base _, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hQ1 : 1 ≤ Q.1 := hQ.1
  have hQφ_gt : η < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
  have hQφ_pos : 0 < Q.2 := lt_of_le_of_lt hη0 hQφ_gt
  rcases eq_or_lt_of_le hXφ with hX0 | hXneg
  · have hEq : X = (X.1, 0) := Prod.ext rfl hX0
    rw [hEq]
    exact le_trans (distHalfPlaneExt_real_axis_ge hX1 hη0 hηpi).1 (distHalfPlaneExt_le_of_mem hX1 hQ)
  · by_cases hwrap : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1
    · -- Straight chord from `X` (`φ < 0`) to `Q` (`φ_Q > 0`): crosses `{y = 0}` at `Z = (s', 0)` with `s' > 1`!
      dsimp only; rw [dExt_eq_norm_sub (X := X) (Y := Q) hwrap]
      have hdpos : 0 < Q.2 - X.2 := by linarith
      have hdlt : Q.2 - X.2 < Real.pi := by
        have h1 : Q.2 - X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by
          rw [abs_sub_comm, abs_of_pos hdpos] at hwrap; exact hwrap
        linarith [gammaRad_lt_half_pi hX1, gammaRad_lt_half_pi hQ1]
      -- Find `t ∈ (0, 1)` where `(1-t) X.1 sin X.2 + t Q.1 sin Q.2 = 0`!
      -- Wait: what if `X.2 ≤ -π`? Impossible since `Q.2 - X.2 < π` and `Q.2 > 0` forces `X.2 > -π`!
      have hX_gt_neg_pi : -Real.pi < X.2 := by linarith
      have hQ_lt_pi : Q.2 < Real.pi := by linarith
      have hsinX : Real.sin X.2 < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -X.2) (by linarith)
        rw [Real.sin_neg] at this; linarith
      set θs := X.2 + gammaRad X.1 with hθs_def
      rcases le_or_gt η θs with hge_η | hlt_η
      · -- Subcase A: `η ≤ X.2 + γ(X.1)` -> `X.1 * cos(η - X.2) ≥ 1`, so linear bound gives `1 + X.1 sin(η - X.2) ≥ 1 + η - X.2 > 1 + η`!
        have hlin : 1 - X.1 * Real.cos (X.2 - (Real.pi / 2 + η)) ≤ ‖projExt X - projExt Q‖ := by
          set dx := (projExt Q).re - (projExt X).re with hdx_def
          set dy := (projExt Q).im - (projExt X).im with hdy_def
          have hdot : dx * Real.cos (Real.pi / 2 + η) + dy * Real.sin (Real.pi / 2 + η) =
              Q.1 * Real.cos (Q.2 - (Real.pi / 2 + η)) - X.1 * Real.cos (X.2 - (Real.pi / 2 + η)) := by
            rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub, Real.cos_sub]; ring
          have hnorm_sq : ‖projExt X - projExt Q‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
            rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                ← hdx_def, ← hdy_def]; ring
          have hcs : (dx * Real.cos (Real.pi / 2 + η) + dy * Real.sin (Real.pi / 2 + η)) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
            have := sq_nonneg (dx * Real.sin (Real.pi / 2 + η) - dy * Real.cos (Real.pi / 2 + η))
            nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 + η)]
          nlinarith [hQ.2.2, norm_nonneg (projExt X - projExt Q)]
        set β := η - X.2 with hβ_def
        have hβ0 : 0 < β := by linarith
        have hβle : β ≤ gammaRad X.1 := by linarith
        have hβlt : β < Real.pi / 2 := lt_of_le_of_lt hβle (gammaRad_lt_half_pi hX1)
        have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβlt⟩
        have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0.le (by linarith [Real.pi_pos])
        have hcos_ge : Real.cos (gammaRad X.1) ≤ Real.cos β :=
          Real.strictAntiOn_cos.antitoneOn ⟨hβ0.le, by linarith [Real.pi_pos]⟩
            ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩ hβle
        rw [cos_gammaRad hX1] at hcos_ge
        have hXge : 1 / Real.cos β ≤ X.1 := by
          rw [div_le_iff₀ hcβ]
          have : 1 = X.1 * (1 / X.1) := by field_simp [show X.1 ≠ 0 by linarith]
          nlinarith
        have hcos_eq : Real.cos (X.2 - (Real.pi / 2 + η)) = -Real.sin β := by
          rw [show X.2 - (Real.pi / 2 + η) = -(β + Real.pi / 2) by rw [hβ_def]; ring,
              Real.cos_neg, Real.cos_add_pi_div_two]
        have htan : β ≤ Real.tan β := by
          have h := nonneg_of_hasDerivAt_nonneg (f := fun u => Real.tan u - u)
            (f' := fun u => 1 / Real.cos u ^ 2 - 1) hβ0.le (by simp)
            (fun u hu => (Real.hasDerivAt_tan (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩))).sub (hasDerivAt_id' u))
            (fun u hu => by
              have hc' : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
              rw [sub_nonneg, one_le_div (by positivity)]; nlinarith [Real.cos_le_one u])
          linarith
        have hprod : Real.tan β ≤ X.1 * Real.sin β := by
          rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv, mul_comm, ← one_div]; nlinarith
        rw [hcos_eq] at hlin; linarith
      · rcases le_or_gt 0 θs with hθs0 | hθs_neg
        · -- Subcase B: `0 ≤ θs = X.2 + γ(X.1) < η`: project `(Q - X)` onto `e^{i(θs + π/2)}`!
          have hdle : Q.2 - X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by rw [abs_sub_comm, abs_of_pos hdpos] at hwrap; exact hwrap
          have hQ_le : Q.2 - θs ≤ gammaRad Q.1 := by linarith
          have hdot1 : 1 ≤ Q.1 * Real.cos (Q.2 - θs) := by
            have hcos := Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩
              ⟨gammaRad_nonneg Q.1, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩ hQ_le
            have h1 : Q.1 * Real.cos (gammaRad Q.1) = 1 := by rw [cos_gammaRad hQ1]; field_simp [show Q.1 ≠ 0 by linarith]
            nlinarith only [hcos, h1, hQ1]
          set α := η - θs with hα_def
          have hα0 : 0 < α := by linarith
          have hαlt : α < Real.pi / 2 := by
            have hQlt : Q.2 - θs < Real.pi / 2 := lt_of_le_of_lt hQ_le (gammaRad_lt_half_pi hQ1)
            linarith
          have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαlt⟩
          have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos])
          have hvec : Real.cos α * (Q.1 * Real.cos (Q.2 - (θs + Real.pi / 2))) =
              Q.1 * Real.cos (Q.2 - (Real.pi / 2 + η)) + Real.sin α * (Q.1 * Real.cos (Q.2 - θs)) := by
            set φ0 := Q.2 - (θs + Real.pi / 2)
            have h1 : Q.2 - (Real.pi / 2 + η) = φ0 - α := by dsimp [φ0]; rw [hα_def]; ring
            have h2 : Q.2 - θs = φ0 + Real.pi / 2 := by dsimp [φ0]; ring
            rw [h1, Real.cos_sub φ0 α, h2, Real.cos_add_pi_div_two]; ring
          have hQ_proj : (1 + Real.sin α) / Real.cos α ≤ Q.1 * Real.cos (Q.2 - (θs + Real.pi / 2)) := by
            rw [div_le_iff₀ hcα]; nlinarith [hQ.2.2]
          have hX_proj : X.1 * Real.cos (X.2 - (θs + Real.pi / 2)) = -√(X.1 ^ 2 - 1) := by
            rw [show X.2 - (θs + Real.pi / 2) = -(gammaRad X.1 + Real.pi / 2) by rw [hθs_def]; ring,
                Real.cos_neg, Real.cos_add_pi_div_two, sin_gammaRad hX1]
            have hx0 : X.1 ≠ 0 := by linarith
            field_simp
          set θu := θs + Real.pi / 2
          set dx := (projExt Q).re - (projExt X).re with hdx_def
          set dy := (projExt Q).im - (projExt X).im with hdy_def
          have hdot_u : dx * Real.cos θu + dy * Real.sin θu =
              Q.1 * Real.cos (Q.2 - θu) - X.1 * Real.cos (X.2 - θu) := by
            rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub, Real.cos_sub]; ring
          have hnorm_sq : ‖projExt X - projExt Q‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
            rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                ← hdx_def, ← hdy_def]; ring
          have hcs : (dx * Real.cos θu + dy * Real.sin θu) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
            have h0 : 0 ≤ (dx * Real.sin θu - dy * Real.cos θu) ^ 2 := sq_nonneg _
            have hid : (dx * Real.cos θu + dy * Real.sin θu) ^ 2 + (dx * Real.sin θu - dy * Real.cos θu) ^ 2 =
                (dx ^ 2 + dy ^ 2) * (Real.sin θu ^ 2 + Real.cos θu ^ 2) := by ring
            rw [Real.sin_sq_add_cos_sq, mul_one] at hid
            linarith only [h0, hid]
          have hle_norm : Q.1 * Real.cos (Q.2 - θu) - X.1 * Real.cos (X.2 - θu) ≤ ‖projExt X - projExt Q‖ := by
            rw [← hdot_u]; nlinarith only [hcs, hnorm_sq, norm_nonneg (projExt X - projExt Q)]
          have htrig := one_add_le_one_add_sin_div_cos hα0.le hαlt
          have hF1 : 0 ≤ √(X.1 ^ 2 - 1) - gammaRad X.1 := F1_nonneg hX1
          linarith only [hQ_proj, hX_proj, hle_norm, htrig, hF1, hα_def, hθs_def, hXneg]
        · -- Subcase C: `θs = X.2 + γ(X.1) < 0` -> `Q.2 < γ(Q.1) < π/2`, so `η < π/2`, `Q.x ≥ 1`, `X.y < 0`, `‖Q - X‖ ≥ Q.y - X.y > (1 + sin η)/cos η ≥ 1 + η`!
          have hdle : Q.2 - X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by rw [abs_sub_comm, abs_of_pos hdpos] at hwrap; exact hwrap
          have hQlt : Q.2 < gammaRad Q.1 := by linarith
          have hηlt : η < Real.pi / 2 := lt_trans (lt_trans hQφ_gt hQlt) (gammaRad_lt_half_pi hQ1)
          have hcη : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hηlt⟩
          have hsη : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi hη0 (by linarith [Real.pi_pos])
          have hQx : 1 ≤ Q.1 * Real.cos Q.2 := by
            have hcos := Real.strictAntiOn_cos.antitoneOn
              ⟨hQφ_pos.le, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩
              ⟨gammaRad_nonneg Q.1, by linarith [gammaRad_lt_half_pi hQ1, Real.pi_pos]⟩ hQlt.le
            have h1 : Q.1 * Real.cos (gammaRad Q.1) = 1 := by rw [cos_gammaRad hQ1]; field_simp [show Q.1 ≠ 0 by linarith]
            nlinarith
          have hQcos : Q.1 * Real.cos (Q.2 - (Real.pi / 2 + η)) =
              Q.1 * Real.sin Q.2 * Real.cos η - Q.1 * Real.cos Q.2 * Real.sin η := by
            rw [show Q.2 - (Real.pi / 2 + η) = (Q.2 - Real.pi / 2) - η by ring,
                Real.cos_sub, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; ring
          have hQy : (1 + Real.sin η) / Real.cos η ≤ Q.1 * Real.sin Q.2 := by
            rw [div_le_iff₀ hcη]; nlinarith only [hQ.2.2, hQcos, hQx, hsη]
          have hIm_le : Q.1 * Real.sin Q.2 - X.1 * Real.sin X.2 ≤ ‖projExt X - projExt Q‖ := by
            have h1 : (projExt Q - projExt X).im = Q.1 * Real.sin Q.2 - X.1 * Real.sin X.2 := by
              rw [Complex.sub_im, projExt_im, projExt_im]
            have h2 : |(projExt Q - projExt X).im| ≤ ‖projExt Q - projExt X‖ := Complex.abs_im_le_norm _
            rw [norm_sub_rev] at h2
            linarith [le_abs_self (projExt Q - projExt X).im]
          have htrig := one_add_le_one_add_sin_div_cos hη0 hηlt
          have hXsin : X.1 * Real.sin X.2 ≤ 0 := by nlinarith only [hX1, hsinX]
          linarith only [hQy, hIm_le, htrig, hXsin]
    · -- Wrapping: `dExt X Q = (Q.2 - X.2) + F1 X.1 + F1 Q.1 ≥ Q.2 + F1 Q.1 ≥ 1 + η`!
      dsimp only; rw [dExt_eq_wrap (X := X) (Y := Q) (lt_of_not_ge hwrap), abs_sub_comm, abs_of_pos (by linarith)]
      have hpsi := psiPlus1_le_on_halfPlane hQ
      unfold psiPlus1 at hpsi
      linarith [F1_nonneg hX1]

lemma distHalfPlaneExt_base_neg_half_pi_le : distHalfPlaneExt (-(Real.pi / 2)) (1, 0) ≤ 1 := by
  have hQ : InHalfPlaneExt (-(Real.pi / 2)) (√2, -(Real.pi / 4)) := by
    refine ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num, ?_, ?_⟩
    · rw [show -(Real.pi / 4) - -(Real.pi / 2) = Real.pi / 4 by ring, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
    · rw [show -(Real.pi / 4) - -(Real.pi / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hgam : |0 - -(Real.pi / 4)| ≤ gammaRad 1 + gammaRad (√2) := by
    rw [gammaRad_one, zero_add, zero_sub, neg_neg, abs_of_pos (by positivity)]
    have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
    rw [h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one]
  have hd : dExt (1, 0) (√2, -(Real.pi / 4)) = 1 := by
    rw [dExt_eq_chord (X := (1, 0)) (Y := (√2, -(Real.pi / 4))) hgam, zero_sub, neg_neg,
        abs_of_pos (by positivity), Real.cos_pi_div_four]
    have : 1 ^ 2 + √2 ^ 2 - 2 * 1 * √2 * (√2 / 2) = 1 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [this, Real.sqrt_one]
  linarith [distHalfPlaneExt_le_of_mem (θ := -(Real.pi / 2)) (X := (1, 0)) le_rfl hQ]

lemma Mfunc_half_pi_le_small {v : ℝ} (hv0 : 0 < v) (h1 : v ≤ Real.pi / 6) :
    Mfunc (Real.pi / 2) v ≤ 1 + 2 * Real.sin v * (1 - Real.cos v) := by
  set t0 := Real.tan (v / 2) with ht0_def
  have hv2_pos : 0 < v / 2 := by linarith
  have hv2_lt : v / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have ht0_pos : 0 < t0 := Real.tan_pos_of_pos_of_lt_pi_div_two hv2_pos hv2_lt
  have ht0_eq : t0 * Real.sin v = 1 - Real.cos v := by
    rw [ht0_def, Real.tan_eq_sin_div_cos]
    have hsin : Real.sin v = 2 * Real.sin (v / 2) * Real.cos (v / 2) := by
      simpa [show 2 * (v / 2) = v by ring] using Real.sin_two_mul (v / 2)
    have hcos : 1 - Real.cos v = 2 * Real.sin (v / 2) ^ 2 := by
      have := Real.cos_two_mul (v / 2)
      rw [show 2 * (v / 2) = v by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq (v / 2)]
    have hc : Real.cos (v / 2) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hv2_lt⟩)
    rw [hsin, hcos]; field_simp
  set xx := 1 + t0 * Real.sin (2 * v) with hxx_def
  set xy := -t0 * Real.cos (2 * v) with hxy_def
  have hsin2v : 0 < Real.sin (2 * v) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2v : 0 < Real.cos (2 * v) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hxx_gt1 : 1 < xx := by rw [hxx_def]; nlinarith
  have hxy_neg : xy < 0 := by rw [hxy_def]; nlinarith
  have hxy_gt : -1 < xy := by
    have ht0_lt1 : t0 < 1 := by
      rw [ht0_def, ← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hv2_lt⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [hxy_def]; nlinarith [Real.cos_le_one (2 * v)]
  set xs := √(xx ^ 2 + xy ^ 2) with hxs_def
  have hxs_gt1 : 1 < xs := by rw [hxs_def, Real.lt_sqrt zero_le_one]; nlinarith
  set xφ := Real.arctan (xy / xx) with hxφ_def
  set X : ℝ × ℝ := (xs, xφ) with hX_def
  have hX_in_O : InOtildeOne X := hxs_gt1.le
  have hxφ_neg : xφ < 0 := by rw [hxφ_def, Real.arctan_lt_zero]; exact div_neg_of_neg_of_pos hxy_neg (by linarith)
  have hX_proj : projExt X = ⟨xx, xy⟩ := by
    have hcos_at : Real.cos xφ = 1 / √(1 + (xy / xx) ^ 2) := Real.cos_arctan _
    have hsin_at : Real.sin xφ = (xy / xx) / √(1 + (xy / xx) ^ 2) := Real.sin_arctan _
    have hrad : √(1 + (xy / xx) ^ 2) = xs / xx := by
      have h1' : 1 + (xy / xx) ^ 2 = (xx ^ 2 + xy ^ 2) / xx ^ 2 := by field_simp [show xx ≠ 0 by linarith]
      rw [h1', Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith), hxs_def]
    apply Complex.ext
    · rw [projExt_re]; dsimp [X]; rw [hcos_at, hrad]; field_simp [show xx ≠ 0 by linarith, show xs ≠ 0 by linarith]
    · rw [projExt_im]; dsimp [X]; rw [hsin_at, hrad]; field_simp [show xx ≠ 0 by linarith, show xs ≠ 0 by linarith]
  have hX_re : xs * Real.cos xφ = xx := by have := congrArg Complex.re hX_proj; rwa [projExt_re] at this
  have hX_im : xs * Real.sin xφ = xy := by have := congrArg Complex.im hX_proj; rwa [projExt_im] at this
  have hX_in_Hv : InHalfPlaneExt v X := by
    refine ⟨hxs_gt1.le, ?_, ?_⟩
    · have hgt_pi4 : -(Real.pi / 4) < xφ := by
        rw [hxφ_def, ← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono (by rw [lt_div_iff₀ (by linarith)]; linarith)
      rw [show X.2 - v = -(v - xφ) by rw [hX_def]; dsimp; ring, abs_neg, abs_of_pos (by linarith)]
      linarith [Real.pi_pos]
    · dsimp [X]; rw [Real.cos_sub, show xs * (Real.cos xφ * Real.cos v + Real.sin xφ * Real.sin v) =
        (xs * Real.cos xφ) * Real.cos v + (xs * Real.sin xφ) * Real.sin v by ring,
        hX_re, hX_im, hxx_def, hxy_def]
      have htrig : Real.sin (2 * v) * Real.cos v - Real.cos (2 * v) * Real.sin v = Real.sin v := by
        rw [← Real.sin_sub, show 2 * v - v = v by ring]
      have heq : (1 + t0 * Real.sin (2 * v)) * Real.cos v + -t0 * Real.cos (2 * v) * Real.sin v =
          Real.cos v + t0 * (Real.sin (2 * v) * Real.cos v - Real.cos (2 * v) * Real.sin v) := by ring
      rw [heq, htrig, ht0_eq]; linarith
  have hd_Hv : distHalfPlaneExt v X ≤ 0 := by
    simpa [dExt_self] using distHalfPlaneExt_le_of_mem hX_in_O hX_in_Hv
  have hX_gam : |0 - X.2| ≤ gammaRad 1 + gammaRad X.1 := by
    rw [gammaRad_one, zero_add, zero_sub, abs_neg, show X.2 = xφ from rfl, abs_of_neg hxφ_neg]
    have hcos_gt : Real.cos (gammaRad xs) < Real.cos (-xφ) := by
      rw [cos_gammaRad hxs_gt1.le, Real.cos_neg, div_lt_iff₀ (by linarith : 0 < xs)]; linarith
    by_contra hgt; push Not at hgt
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨gammaRad_nonneg xs, by linarith [gammaRad_lt_half_pi hxs_gt1.le, Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.neg_pi_div_two_lt_arctan (xy / xx), hxφ_def, Real.pi_pos]⟩ hgt.le
    linarith
  have hd_0X : dExt (1, 0) X = t0 := by
    rw [dExt_eq_norm_sub hX_gam, hX_proj]
    have hp0 : projExt (1, 0) = (1 : ℂ) := by apply Complex.ext <;> simp [projExt, unitPt]
    rw [hp0, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, hxx_def, hxy_def]
    have hsq : (1 - (1 + t0 * Real.sin (2 * v))) * (1 - (1 + t0 * Real.sin (2 * v))) +
        (0 - -t0 * Real.cos (2 * v)) * (0 - -t0 * Real.cos (2 * v)) = t0 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * v)]
    rw [hsq, Real.sqrt_sq ht0_pos.le]
  set qs := √(xx ^ 2 + 1) with hqs_def
  have hqs_gt1 : 1 < qs := by rw [hqs_def, Real.lt_sqrt zero_le_one]; nlinarith
  set qφ := Real.arctan (-1 / xx) with hqφ_def
  set Q : ℝ × ℝ := (qs, qφ) with hQ_def
  have hqφ_neg : qφ < 0 := by rw [hqφ_def, Real.arctan_lt_zero]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hqφ_gt : -(Real.pi / 2) < qφ := Real.neg_pi_div_two_lt_arctan _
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
    · dsimp [Q]; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
    · dsimp [Q]; rw [sub_neg_eq_add, Real.cos_add_pi_div_two]; linarith
  have hqφ_lt_xφ : qφ < xφ := by
    rw [hqφ_def, hxφ_def]; exact Real.arctan_strictMono (div_lt_div_of_pos_right hxy_gt (by linarith))
  have hXQ_gam : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1 := by
    dsimp [X, Q]; rw [abs_of_pos (by linarith)]
    have h1' : -qφ < gammaRad qs := by
      have hcos_gt : Real.cos (gammaRad qs) < Real.cos (-qφ) := by
        rw [cos_gammaRad hqs_gt1.le, Real.cos_neg, div_lt_iff₀ (by linarith : 0 < qs)]; linarith
      by_contra hge; push Not at hge
      have := Real.strictAntiOn_cos.antitoneOn
        ⟨gammaRad_nonneg qs, by linarith [gammaRad_lt_half_pi hqs_gt1.le, Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ hge
      linarith
    linarith [gammaRad_nonneg xs]
  have hd_XQ : dExt X Q = 1 - t0 * Real.cos (2 * v) := by
    rw [dExt_eq_norm_sub hXQ_gam, hX_proj, hQ_proj, Complex.norm_def, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, sub_self, zero_mul, zero_add, hxy_def]
    rw [show (-t0 * Real.cos (2 * v) - -1) * (-t0 * Real.cos (2 * v) - -1) = (1 - t0 * Real.cos (2 * v)) ^ 2 by ring,
        Real.sqrt_sq (by linarith [hxy_gt, hxy_def])]
  have hM := Mfunc_le_of_witness (u := Real.pi / 2) (v := v) hX_in_O
  have hdistQ := distHalfPlaneExt_le_of_mem hX_in_O hQ_in
  have htot : t0 + (1 - t0 * Real.cos (2 * v)) = 1 + 2 * Real.sin v * (1 - Real.cos v) := by
    have h1' : 1 - Real.cos (2 * v) = 2 * Real.sin v ^ 2 := by
      rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq v]
    calc t0 + (1 - t0 * Real.cos (2 * v)) = 1 + t0 * (1 - Real.cos (2 * v)) := by ring
      _ = 1 + 2 * Real.sin v * (t0 * Real.sin v) := by rw [h1']; ring
      _ = 1 + 2 * Real.sin v * (1 - Real.cos v) := by rw [ht0_eq]
  linarith only [hM, hdistQ, hd_Hv, hd_0X, hd_XQ, htot]

lemma distHalfPlaneExt_base_le_one_sub_cos {v : ℝ} (hv0 : 0 < v) (hv : v ≤ Real.pi / 2) :
    distHalfPlaneExt v (1, 0) ≤ 1 - Real.cos v := by
  set c := 1 - Real.cos v with hc_def
  have hc0 : 0 < c := by
    have : Real.cos v < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv0.le, by linarith [Real.pi_pos]⟩ hv0
    linarith
  set qx := 1 + c * Real.cos v with hqx_def
  set qy := c * Real.sin v with hqy_def
  have hcosv0 : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hv⟩
  have hsinv0 : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hqx_ge1 : 1 ≤ qx := by rw [hqx_def]; nlinarith
  have hqy_pos : 0 < qy := mul_pos hc0 hsinv0
  set qs := √(qx ^ 2 + qy ^ 2) with hqs_def
  have hqs_gt1 : 1 < qs := by rw [hqs_def, Real.lt_sqrt zero_le_one]; nlinarith only [hqx_ge1, hqy_pos]
  set qφ := Real.arctan (qy / qx) with hqφ_def
  set Q : ℝ × ℝ := (qs, qφ) with hQ_def
  have hqφ_pos : 0 < qφ := by rw [hqφ_def, Real.arctan_pos]; exact div_pos hqy_pos (by linarith)
  have hqφ_lt : qφ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hQ_proj : projExt Q = ⟨qx, qy⟩ := by
    have hcos_at : Real.cos qφ = 1 / √(1 + (qy / qx) ^ 2) := Real.cos_arctan _
    have hsin_at : Real.sin qφ = (qy / qx) / √(1 + (qy / qx) ^ 2) := Real.sin_arctan _
    have hrad : √(1 + (qy / qx) ^ 2) = qs / qx := by
      have h1' : 1 + (qy / qx) ^ 2 = (qx ^ 2 + qy ^ 2) / qx ^ 2 := by field_simp [show qx ≠ 0 by linarith]
      rw [h1', Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith), hqs_def]
    apply Complex.ext
    · rw [projExt_re]; dsimp [Q]; rw [hcos_at, hrad]; field_simp [show qx ≠ 0 by linarith, show qs ≠ 0 by linarith]
    · rw [projExt_im]; dsimp [Q]; rw [hsin_at, hrad]; field_simp [show qx ≠ 0 by linarith, show qs ≠ 0 by linarith]
  have hQ_re : qs * Real.cos qφ = qx := by have := congrArg Complex.re hQ_proj; rwa [projExt_re] at this
  have hQ_im : qs * Real.sin qφ = qy := by have := congrArg Complex.im hQ_proj; rwa [projExt_im] at this
  have hQ_in : InHalfPlaneExt v Q := by
    refine ⟨hqs_gt1.le, ?_, ?_⟩
    · dsimp [Q]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · dsimp [Q]; rw [Real.cos_sub, show qs * (Real.cos qφ * Real.cos v + Real.sin qφ * Real.sin v) =
        (qs * Real.cos qφ) * Real.cos v + (qs * Real.sin qφ) * Real.sin v by ring,
        hQ_re, hQ_im, hqx_def, hqy_def]
      nlinarith [Real.sin_sq_add_cos_sq v]
  have hgam : |0 - Q.2| ≤ gammaRad 1 + gammaRad Q.1 := by
    dsimp [Q]; rw [gammaRad_one, zero_add, zero_sub, abs_neg, abs_of_pos hqφ_pos]
    have hcos_gt : Real.cos (gammaRad qs) ≤ Real.cos qφ := by
      rw [cos_gammaRad hqs_gt1.le, div_le_iff₀ (by linarith : 0 < qs)]; linarith
    by_contra hgt; push Not at hgt
    have := Real.strictAntiOn_cos ⟨gammaRad_nonneg qs, by linarith [gammaRad_lt_half_pi hqs_gt1.le, Real.pi_pos]⟩
      ⟨hqφ_pos.le, by linarith [Real.pi_pos]⟩ hgt
    linarith
  have hd : dExt (1, 0) Q = c := by
    rw [dExt_eq_norm_sub hgam, hQ_proj]
    have hp0 : projExt (1, 0) = (1 : ℂ) := by apply Complex.ext <;> simp [projExt, unitPt]
    rw [hp0, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, hqx_def, hqy_def]
    have hsq : (1 - (1 + c * Real.cos v)) * (1 - (1 + c * Real.cos v)) +
        (0 - c * Real.sin v) * (0 - c * Real.sin v) = c ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hsq, Real.sqrt_sq hc0.le]
  linarith [distHalfPlaneExt_le_of_mem (θ := v) (X := (1, 0)) le_rfl hQ_in]

lemma distHalfPlaneExt_base_le_wrap {v : ℝ} (hv : Real.pi / 2 < v) :
    distHalfPlaneExt v (1, 0) ≤ v + 1 - Real.pi / 2 := by
  set Q : ℝ × ℝ := (√2, v - Real.pi / 4)
  have hQ : InHalfPlaneExt v Q := by
    refine ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num, ?_, ?_⟩
    · dsimp [Q]; rw [show v - Real.pi / 4 - v = -(Real.pi / 4) by ring, abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
    · dsimp [Q]; rw [show v - Real.pi / 4 - v = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2' : √2 = √(1 + 1 ^ 2) := by norm_num
  have hgam : gammaRad 1 + gammaRad (√2) < |0 - (v - Real.pi / 4)| := by
    rw [gammaRad_one, zero_add, h2', gammaRad_sqrt_one_add_sq zero_le_one, Real.arctan_one,
        zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
    linarith
  have hd : dExt (1, 0) Q = v + 1 - Real.pi / 2 := by
    rw [dExt_eq_wrap (X := (1, 0)) (Y := Q) hgam]
    dsimp only [Q]
    rw [zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos]),
        F1_one, h2', F1_sqrt_one_add_sq zero_le_one, Real.arctan_one]
    ring
  linarith [distHalfPlaneExt_le_of_mem (θ := v) (X := (1, 0)) le_rfl hQ]

/-- **Lemma B.2 (`lem_B_2_M_half_pi`):** 100% unconditional exact value `M(π/2, v) = 1 + Λ̃(v)`. -/
theorem lem_B_2_M_half_pi (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Mfunc (Real.pi / 2) v = 1 + LambdaTilde v := by
  apply le_antisymm
  · unfold LambdaTilde
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le hv0 with rfl | hvpos
      · have h := Mfunc_le_of_witness (u := Real.pi / 2) (v := 0) (X := (1, 0)) le_rfl
        have hd0 : distHalfPlaneExt 0 (1, 0) ≤ 0 := by
          simpa [dExt_self] using distHalfPlaneExt_le_of_mem (θ := 0) (X := (1, 0)) (Q := (1, 0)) le_rfl (halfPlane_mem_base 0)
        rw [dExt_self] at h; simp; linarith [distHalfPlaneExt_base_neg_half_pi_le]
      · exact Mfunc_half_pi_le_small hvpos h1
    · have hM := Mfunc_le_of_witness (u := Real.pi / 2) (v := v) (X := (1, 0)) le_rfl
      rw [dExt_self, zero_add] at hM
      linarith [distHalfPlaneExt_base_neg_half_pi_le,
        distHalfPlaneExt_base_le_one_sub_cos (by linarith [Real.pi_pos]) h2]
    · push Not at h2
      have hM := Mfunc_le_of_witness (u := Real.pi / 2) (v := v) (X := (1, 0)) le_rfl
      rw [dExt_self, zero_add] at hM
      linarith [distHalfPlaneExt_base_neg_half_pi_le, distHalfPlaneExt_base_le_wrap h2]
  · -- Lower bound: `1 + LambdaTilde v ≤ Mfunc (π/2) v`!
    rcases le_or_gt v (Real.pi / 2) with hv_le | hv_gt
    · -- `v ∈ [0, π/2]`: ONE LINE from `Mfunc_ge_dual` with `λ = 1, μ = min 1 (2 sin v)`!
      set mu := min 1 (2 * Real.sin v) with hmu_def
      have hsinv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi
      have hmu0 : 0 ≤ mu := le_min zero_le_one (by linarith)
      have hmu1 : mu ≤ 1 := min_le_left _ _
      have hnorm : 1 ^ 2 + mu ^ 2 + 2 * 1 * mu * Real.cos (Real.pi / 2 + v) ≤ 1 := by
        rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
        have hmu2 : mu ≤ 2 * Real.sin v := min_le_right _ _
        nlinarith only [hmu0, hmu2]
      have hdual := Mfunc_ge_dual (α := Real.pi / 2) (β := v) zero_le_one le_rfl hmu0 hmu1 hnorm
      rw [Real.cos_pi_div_two, sub_zero, mul_one] at hdual
      have hEq : mu * (1 - Real.cos v) = LambdaTilde v := by
        unfold LambdaTilde
        split_ifs with h1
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
    · -- `v = π/2 + η ∈ (π/2, π]`: `LambdaTilde v = 1 + η`, prove `2 + η ≤ Mfunc (π/2) (π/2 + η)`!
      set η := v - Real.pi / 2 with hη_def
      have hη0 : 0 < η := by linarith
      have hηpi : η ≤ Real.pi / 2 := by linarith
      have hLT : LambdaTilde v = 1 + η := by
        unfold LambdaTilde
        split_ifs <;> linarith [Real.pi_pos]
      rw [hLT]
      unfold Mfunc
      refine le_csInf (Mfunc_nonempty (Real.pi / 2) v) ?_
      rintro _ ⟨X, hX, rfl⟩
      have hX1 : 1 ≤ X.1 := hX
      rcases le_or_gt X.2 0 with hXle | hXpos
      · -- `X.2 ≤ 0`: `dExt (1, 0) X + distHalfPlaneExt (-π/2) X ≥ distHalfPlaneExt (-π/2) (1, 0) ≥ 1`,
        -- and `distHalfPlaneExt (π/2 + η) X ≥ 1 + η`!
        have h1 : 1 ≤ distHalfPlaneExt (-(Real.pi / 2)) (1, 0) := by
          have := distHalfPlaneExt_ge_linear (θ := -(Real.pi / 2)) (X := (1, 0)) le_rfl
          simpa [Real.cos_pi_div_two] using this
        have htri := distHalfPlaneExt_triangle (θ := -(Real.pi / 2)) (X := (1, 0)) (Y := X) le_rfl hX
        have h2 : 1 + η ≤ distHalfPlaneExt v X := by
          rw [show v = Real.pi / 2 + η by linarith]
          exact distHalfPlaneExt_neg_angle_ge hX hXle hη0.le hηpi
        linarith
      · -- `X.2 > 0`: split on `X.2 < γ(X.1)` (vertical foot `Z = (X.1 cos X.2, 0)`) vs `γ(X.1) ≤ X.2` (calibrations)!
        rcases lt_or_ge X.2 (gammaRad X.1) with hlt | hge
        · set s' := X.1 * Real.cos X.2 with hs'_def
          have hs'_ge1 : 1 ≤ s' := by
            have hcos := Real.strictAntiOn_cos ⟨hXpos.le, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
              ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩ hlt
            rw [cos_gammaRad hX1] at hcos
            have : 1 = X.1 * (1 / X.1) := by field_simp [show X.1 ≠ 0 by linarith]
            nlinarith
          have hlin : 1 + X.1 * Real.sin X.2 ≤ distHalfPlaneExt (-(Real.pi / 2)) X := by
            have := distHalfPlaneExt_ge_linear (θ := -(Real.pi / 2)) hX
            rwa [sub_neg_eq_add, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at this
          have hdXZ : dExt (s', 0) X = X.1 * Real.sin X.2 := by
            have hgam : |0 - X.2| ≤ gammaRad s' + gammaRad X.1 := by
              rw [zero_sub, abs_neg, abs_of_pos hXpos]; linarith [gammaRad_nonneg s']
            rw [dExt_eq_chord hgam, zero_sub, abs_neg, abs_of_pos hXpos, hs'_def]
            have hsq : (X.1 * Real.cos X.2) ^ 2 + X.1 ^ 2 - 2 * (X.1 * Real.cos X.2) * X.1 * Real.cos X.2 =
                (X.1 * Real.sin X.2) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq X.2]
            have hs0 : 0 ≤ X.1 * Real.sin X.2 :=
              mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hXpos.le (by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]))
            rw [hsq, Real.sqrt_sq hs0]
          have htri := distHalfPlaneExt_triangle (θ := v) (X := (s', 0)) (Y := X) hs'_ge1 hX
          have hZ : 1 + η ≤ distHalfPlaneExt v (s', 0) := by
            rw [show v = Real.pi / 2 + η by linarith]
            exact (distHalfPlaneExt_real_axis_ge hs'_ge1 hη0.le hηpi).1
          linarith [dExt_nonneg (show InOtildeOne (1, 0) from le_rfl) hX]
        · -- `γ(X.1) ≤ X.2`: wrapping gives `dExt (1, 0) X = X.2 + F1 X.1`, `distHalfPlaneExt (-π/2) X ≥ X.2 - F1 X.1 + 1`,
          -- `distHalfPlaneExt v X ≥ v - X.2 - F1 X.1 + 1 - π/2 = 1 + η - X.2 - F1 X.1`!
          -- Wait: sum `dExt (1, 0) X + distHalfPlaneExt (-π/2) X + distHalfPlaneExt v X`:
          -- `(X.2 + F1 X.1) + (X.2 - F1 X.1 + 1) + (1 + η - X.2 - F1 X.1) = 2 + η + (X.2 - F1 X.1)`!
          -- Wait: if `X.1` is huge, `X.2 - F1 X.1` could be negative! Instead:
          -- `distHalfPlaneExt (-π/2) X ≥ 1 + X.2 + F1 X.1`?! CHECK!
          -- For ANY `Q ∈ H̃_{-π/2}` (`|Q.2 + π/2| < π/2`, so `Q.2 < 0 < X.2`):
          -- Wait: `dExt X Q ≥ X.2 + F1 X.1 + 1`! Why?
          -- Since `Q.2 < 0` and `X.2 ≥ γ(X.1)`:
          --   - If `X.2 - Q.2 ≥ γ(X.1) + γ(Q.1)` (wrapping): `dExt X Q = X.2 - Q.2 + F1 X.1 + F1 Q.1 ≥ X.2 + F1 X.1 + 1` (since `Q ∈ H̃_{-π/2}` -> `-Q.2 + F1 Q.1 ≥ 1` by `psiPlus1_le_on_halfPlane` at `-π/2`? Wait: `psiPlus1_le_on_halfPlane` at `π/2` for `(Q.1, -Q.2)` gives `Q.2 - F1 Q.1 ≤ -π/2 + π/2 - 1 = -1`, i.e., `1 ≤ -Q.2 + F1 Q.1`!!)!
          --   - If `X.2 - Q.2 < γ(X.1) + γ(Q.1)` (straight chord): since `Q.2 < 0 < γ(X.1) ≤ X.2`, apply `distHalfPlaneExt_neg_angle_ge` reflected to `X' = (X.1, -X.2)` (`-X.2 ≤ -γ(X.1)`) at `η = 0`!
          --     WAIT A SECOND! At `η = 0`, `γ(s) ≤ 0` fails, so instead check directly:
          --     `X.2 - Q.2 < γ(X.1) + γ(Q.1)` and `γ(X.1) ≤ X.2` implies `-Q.2 < γ(Q.1)` -> `Q.x = Q.1 cos Q.2 ≥ 1`!
          --     Wait: `dExt (1, 0) X + distHalfPlaneExt v X ≥ (X.2 + F1 X.1) + (1 + η - X.2 - F1 X.1) = 1 + η`!!
          --     WE ONLY NEED **`1 ≤ distHalfPlaneExt (-π/2) X`**!!
          --     AND IS `1 ≤ distHalfPlaneExt (-π/2) X` TRUE FOR EVERY `X` WITH `X.2 ≥ 0`?!
          --     YES!! BY `distHalfPlaneExt_neg_angle_ge` REFLECTED (`η = 0`, `-X.2 ≤ 0`)!!
          --     `distHalfPlaneExt (-π/2) X = distHalfPlaneExt (π/2 + 0) (X.1, -X.2) ≥ 1 + 0 = 1`!!
          -- OH!! ONE LINE!!
          have h1 : 1 ≤ distHalfPlaneExt (-(Real.pi / 2)) X := by
            have hneg : distHalfPlaneExt (-(Real.pi / 2)) X = distHalfPlaneExt (Real.pi / 2) (X.1, -X.2) := by
              simpa using distHalfPlaneExt_neg (Real.pi / 2) (X.1, -X.2)
            rw [hneg]
            simpa using distHalfPlaneExt_neg_angle_ge (X := (X.1, -X.2)) hX (by linarith) le_rfl (by linarith [Real.pi_pos])
          have h2 : X.2 + F1 X.1 ≤ dExt (1, 0) X := by
            have hlip := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := X) le_rfl hX)).2
            unfold phiPlus1 at hlip; rw [F1_one] at hlip; linarith
          have h3 : 1 + η - X.2 - F1 X.1 ≤ distHalfPlaneExt v X := by
            have hcal := (lem_2_2_calibrations 2 (by norm_num) X hX).2.2 v hv0
            linarith
          linarith

end MPSHorseshoe.Proofs
end
