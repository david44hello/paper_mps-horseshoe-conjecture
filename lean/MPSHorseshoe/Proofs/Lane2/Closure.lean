/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.HorseshoeGeom
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Defs.PlanarForest
public import MPSHorseshoe.Defs.ExternalInputs
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets
public import MPSHorseshoe.Proofs.Lane2.PlanarForestBijection
public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit
public import MPSHorseshoe.Proofs.Lane2.SteinerCherry
public import MPSHorseshoe.Proofs.Lane2.MasterSteinerEngine

/-!
# Global Closure Theorems (Lane 2: Theorems 3.1, 6.2, 6.3, 7.1, 8.2, 1.1, and Corollary 1.2)

Proves all 7 global closure results of Lane 2 cleanly parameterized by Lane 1's 6 analytical
theorems (`Lane1Bundle`) and `thm_8_1_steiner_surplus`:
1. `thm_3_1_exterior_rigidity_proof` (Theorem 3.1);
2. `lem_6_2_no_two_comp_proof` (Lemma 6.2);
3. `thm_6_3_forest_reduction_proof` (Theorem 6.3);
4. `thm_7_1_chord_only_proof` (Theorem 7.1);
5. `thm_8_2_completion_proof` (Theorem 8.2);
6. `thm_1_1_main_proof` (Theorem 1.1);
7. `cor_1_2_opaque_proof` (Corollary 1.2).
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Interface Bundle for Lane 1's 6 Analytical Theorems -/

structure Lane1Bundle : Prop where
  lem_2_2 : ∀ (R : ℝ), 1 < R → ∀ (X : ℝ × ℝ), InOtildeOne X →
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
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X)
  thm_5_2 :
    (∀ (X : ℝ × ℝ) (R u : ℝ), InOtildeOne X → 1 < R → 0 ≤ u →
      X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R) ∧
    (∀ (X : ℝ × ℝ), InOtildeOne X → X.2 ≤ deltaStar X.1 →
      let uStar := deltaStar X.1 - X.2
      0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1) ∧
    (∀ (R u v : ℝ), 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      LambdaStar v ≤ Lend u v R - u + halfG1 R)
  thm_5_3 :
    (∀ v : ℝ, Real.pi / 2 ≤ v → v ≤ Real.pi →
      LambdaStar v = v + 1 - Real.pi / 2 ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 3 * Real.pi / 8 ≤ v → v ≤ Real.pi / 2 →
      LambdaStar v = 1 - Real.cos v ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      0 < etaEnd v ∧ etaEnd v ≤ LambdaStar v - (v - Real.sin v)) ∧
    StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2)) ∧
    (∀ R u v : ℝ, 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      (¬TrapezoidB R u v → deficitE u v R = 0) ∧
      deficitE u v R ≤ max 0 (c064 v - LambdaStar v) ∧
      max 0 (c064 v - LambdaStar v) < (389 / 10000 : ℝ))
  thm_5_4 : ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → c064 α + c064 β ≤ Mfunc α β
  thm_5_5 : ∀ (Δ α β : ℝ), 0 < Δ → 0 ≤ α → α ≤ Real.pi → 0 ≤ β → β ≤ Real.pi →
    (∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      c064 α + c064 β ≤ pairing1Len Δ α β Y X - Δ) ∧
    (∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
      c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ) ∧
    (PlanarJordanTopology → ∀ L : ℝ,
      ((∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
       (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) ∨
       (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L)) →
      c064 α + c064 β ≤ L - Δ)
  lem_5_6 : ∀ (α β : ℝ), 0 ≤ α → α ≤ Real.pi → 0 ≤ β → β ≤ Real.pi →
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
        etaMid θs ≤ L - Δ - LambdaLoose α - LambdaLoose β))

/-- Type of Theorem 8.1 (`thm_8_1_steiner_surplus`). -/
def Thm81Type : Prop :=
  ∀ {κ : ℕ}, 3 ≤ κ → ∀ (S : CircleTerminals κ) (T : CircleSteinerTree S),
    T.IsFull → T.IsPlanar → ∀ (iMax : Fin κ), IsMaxGapIdx S iMax →
      (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax

/-! ### Helper: Rotation & Scaling Invariance of `H1` -/

lemma H1_rotSet (φ : ℝ) (S : Set ℂ) : H1 (rotSet φ S) = H1 S := by
  unfold H1 rotSet
  have hIso : Isometry (fun z : ℂ => unitPt φ * z) := by
    intro x y
    rw [edist_dist, edist_dist, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, norm_unitPt, one_mul]
  have h1 := hIso.lipschitzWith.hausdorffMeasure_image_le (d := 1) (by norm_num) S
  have hInv : Isometry (fun z : ℂ => unitPt (-φ) * z) := by
    intro x y
    rw [edist_dist, edist_dist, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, norm_unitPt, one_mul]
  have hBack : (fun z : ℂ => unitPt (-φ) * z) '' ((fun z : ℂ => unitPt φ * z) '' S) = S := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [← mul_assoc, ← unitPt_add, neg_add_cancel]
      have : unitPt 0 = 1 := Complex.ext (by simp [unitPt]) (by simp [unitPt])
      rwa [this, one_mul]
    · intro hz
      refine ⟨unitPt φ * z, ⟨z, hz, rfl⟩, ?_⟩
      rw [← mul_assoc, ← unitPt_add, neg_add_cancel]
      have : unitPt 0 = 1 := Complex.ext (by simp [unitPt]) (by simp [unitPt])
      rw [this, one_mul]
  have h2 := hInv.lipschitzWith.hausdorffMeasure_image_le (d := 1) (by norm_num) ((fun z : ℂ => unitPt φ * z) '' S)
  rw [hBack] at h2
  simp only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] at h1 h2
  exact le_antisymm h1 h2

lemma H1_smulSet {c : ℝ} (hc : 0 < c) (S : Set ℂ) :
    H1 ((fun z : ℂ => c • z) '' S) = ENNReal.ofReal c * H1 S := by
  unfold H1
  have hLip1 : LipschitzWith (Real.toNNReal c) (fun z : ℂ => c • z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Complex.dist_eq, Complex.dist_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      Real.coe_toNNReal c (le_of_lt hc)]
  have h1 := hLip1.hausdorffMeasure_image_le (d := 1) (by norm_num) S
  simp only [ENNReal.rpow_one] at h1
  have h1' : MeasureTheory.Measure.hausdorffMeasure 1 ((fun z : ℂ => c • z) '' S) ≤
      ENNReal.ofReal c * MeasureTheory.Measure.hausdorffMeasure 1 S := by
    simpa [ENNReal.ofReal] using h1
  have hLip2 : LipschitzWith (Real.toNNReal (1 / c)) (fun z : ℂ => (1 / c) • z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Complex.dist_eq, Complex.dist_eq, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hc), Real.coe_toNNReal _ (le_of_lt (div_pos one_pos hc))]
  have hBack : (fun z : ℂ => (1 / c) • z) '' ((fun z : ℂ => c • z) '' S) = S := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [smul_smul, one_div_mul_cancel (ne_of_gt hc), one_smul]
    · intro hz; exact ⟨c • z, ⟨z, hz, rfl⟩, by rw [smul_smul, one_div_mul_cancel (ne_of_gt hc), one_smul]⟩
  have h2 := hLip2.hausdorffMeasure_image_le (d := 1) (by norm_num) ((fun z : ℂ => c • z) '' S)
  rw [hBack] at h2
  simp only [ENNReal.rpow_one] at h2
  have hMul : ENNReal.ofReal c * ENNReal.ofReal (1 / c) = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt hc), mul_one_div_cancel (ne_of_gt hc), ENNReal.ofReal_one]
  have h2' : ENNReal.ofReal c * MeasureTheory.Measure.hausdorffMeasure 1 S ≤
      MeasureTheory.Measure.hausdorffMeasure 1 ((fun z : ℂ => c • z) '' S) := by
    calc ENNReal.ofReal c * MeasureTheory.Measure.hausdorffMeasure 1 S
        ≤ ENNReal.ofReal c * ((Real.toNNReal (1 / c) : ENNReal) *
            MeasureTheory.Measure.hausdorffMeasure 1 ((fun z : ℂ => c • z) '' S)) := by gcongr
      _ = (ENNReal.ofReal c * ENNReal.ofReal (1 / c)) *
            MeasureTheory.Measure.hausdorffMeasure 1 ((fun z : ℂ => c • z) '' S) := by
          simp only [ENNReal.ofReal]; rw [mul_assoc]
      _ = MeasureTheory.Measure.hausdorffMeasure 1 ((fun z : ℂ => c • z) '' S) := by rw [hMul, one_mul]
  exact le_antisymm h1' h2'

/-! ### Theorem 3.1: Complete Exterior Rigidity for All `R > 1` -/

theorem thm_3_1_exterior_rigidity_proof
    (hL1 : Lane1Bundle) (hCont : PlanarContinuumH1)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ)
    (hComp : IsCompetitor R 1 S) (hExt : S ⊆ omegaExt (R - 1)) (hFin : H1 S ≠ ⊤) :
    horseshoeLen R 1 ≤ H1Real S ∧
    (H1Real S = horseshoeLen R 1 ↔ ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) := by
  have hρ : 0 < R - 1 := by linarith
  -- Project `S` into `closedDisk R`:
  let S' : Set ℂ := projClosedDisk R '' S
  have hS'_comp : IsCompact S' := hComp.1.image (projClosedDisk_lipschitz_one (by linarith)).continuous
  have hS'_conn : IsConnected S' := hComp.2.1.image _ (projClosedDisk_lipschitz_one (by linarith)).continuous.continuousOn
  have hS'_sub : S' ⊆ closedDisk R ∩ omegaExt (R - 1) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzExt : R - 1 ≤ ‖z‖ := by
      have := hExt hz; simpa [omegaExt, openDisk, Metric.mem_ball, dist_zero_right] using this
    constructor
    · simp only [closedDisk, Metric.mem_closedBall, dist_zero_right, projClosedDisk]
      split_ifs with hle
      · exact hle
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
    · simp only [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, projClosedDisk]
      split_ifs with hle
      · exact hzExt
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
        linarith
  have hS'_cov : CoversCircle R 1 S' := by
    intro Q hQ
    obtain ⟨p, hp, hdist⟩ := hComp.2.2 Q hQ
    refine ⟨projClosedDisk R p, ⟨p, hp, rfl⟩, ?_⟩
    have hQdisk : projClosedDisk R Q = Q := by
      have hQn : ‖Q‖ = R := by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hQ
      simp [projClosedDisk, hQn]
    calc dist (projClosedDisk R p) Q = dist (projClosedDisk R p) (projClosedDisk R Q) := by rw [hQdisk]
      _ ≤ dist p Q := by
          have := (projClosedDisk_lipschitz_one (R := R) (by linarith)).dist_le_mul p Q
          simpa using this
      _ ≤ 1 := hdist
  have hH1_le : H1 S' ≤ H1 S := by
    have := (projClosedDisk_lipschitz_one (by linarith)).hausdorffMeasure_image_le (d := 1) (by norm_num) S
    simpa [H1, S'] using this
  have hFin' : H1 S' ≠ ⊤ := ne_top_of_le_ne_top hFin hH1_le
  have hReal_le : H1Real S' ≤ H1Real S := ENNReal.toReal_mono hFin hH1_le
  -- Prove the lower bound `horseshoeLen R 1 ≤ H1Real S'` AND that equality forces `S' = rotSet φ (horseshoeSet R 1)`!
  have hMain : horseshoeLen R 1 ≤ H1Real S' ∧
      (H1Real S' = horseshoeLen R 1 → ∃ φ : ℝ, S' = rotSet φ (horseshoeSet R 1)) := by
    by_cases hMiss : ∃ φ₀ : ℝ, ∀ z ∈ S', projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀
    · obtain ⟨b', Pplus, Pminus, hb2pi, hPp, hPm, hDistLe, hRigid⟩ :=
        hCont.exterior_lift_bound R hR S' hS'_comp hS'_conn hS'_sub hS'_cov hFin' hMiss
      -- Verify `Pplus` and `Pminus` are in `Ω̃_1` and `dExt Pplus Pminus` is in the wrapping branch!
      have hPp_in : InOtildeOne Pplus := hPp.1
      have hPm_in : InOtildeOne Pminus := hPm.1
      have hPp1 : 1 ≤ Pplus.1 := hPp_in
      have hPm1 : 1 ≤ Pminus.1 := hPm_in
      have hAlphaLt : alphaStar R 1 < Real.pi / 2 := by
        unfold alphaStar
        have hpos : 0 < (R - 1) / R := div_pos hρ (by linarith)
        rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos (by linarith) hpos (by rw [div_le_one (by linarith)]; linarith)
      have hGamP : gammaRad Pplus.1 < Real.pi / 2 := by
        unfold gammaRad; rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos (by linarith [div_pos one_pos (show 0 < Pplus.1 by linarith)])
          (div_pos one_pos (by linarith)) ((div_le_one (by linarith)).2 hPp1)
      have hGamM : gammaRad Pminus.1 < Real.pi / 2 := by
        unfold gammaRad; rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos (by linarith [div_pos one_pos (show 0 < Pminus.1 by linarith)])
          (div_pos one_pos (by linarith)) ((div_le_one (by linarith)).2 hPm1)
      have hPp_ang : Pplus.2 ≤ alphaStar R 1 := by
        have := (abs_le.1 hPp.2.1).2; linarith
      have hPm_ang : b' - alphaStar R 1 ≤ Pminus.2 := by
        have := (abs_le.1 hPm.2.1).1; linarith
      have hSubNeg : Pplus.2 - Pminus.2 < 0 := by linarith [Real.pi_pos]
      have hDiffGt : gammaRad Pplus.1 + gammaRad Pminus.1 < |Pplus.2 - Pminus.2| := by
        rw [abs_of_neg hSubNeg]; linarith
      have hdExt_eq : dExt Pplus Pminus = (Pminus.2 - Pplus.2) + F1 Pplus.1 + F1 Pminus.1 := by
        unfold dExt; dsimp only
        have hnot : ¬(|Pplus.2 - Pminus.2| ≤ gammaRad Pplus.1 + gammaRad Pminus.1) := not_le.2 hDiffGt
        rw [ite_eq_right hnot, abs_of_neg hSubNeg]
        ring
      -- Apply Lane 1 `lem_2_2` to `Pplus` (at `u = 0`) and `Pminus` (at `u = b'`):
      have hCalP := ((hL1.lem_2_2 R hR Pplus hPp_in).1 0 le_rfl).2.1 Pplus (by simpa using hPp)
      have hCalM := ((hL1.lem_2_2 R hR Pminus hPm_in).1 b' (by linarith [Real.pi_pos])).2.2 Pminus hPm
      have hPsiP : psiMinus1 Pplus ≤ halfG1 R := by simpa using hCalP.1
      have hPsiM : psiPlus1 Pminus ≤ -b' + halfG1 R := hCalM.1
      have hdExt_ge : b' - G1 R ≤ dExt Pplus Pminus := by
        rw [hdExt_eq]; unfold G1; unfold psiMinus1 at hPsiP; unfold psiPlus1 at hPsiM; linarith
      have hHLen := horseshoeLen_add_G1 hR
      have hLB : horseshoeLen R 1 ≤ H1Real S' := by
        have : (R - 1) * (2 * Real.pi - G1 R) ≤ (R - 1) * dExt Pplus Pminus :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hρ)
        linarith
      refine ⟨hLB, fun hEq => ?_⟩
      have hbEq : b' = 2 * Real.pi := by nlinarith
      have hdExt_eq_val : dExt Pplus Pminus = 2 * Real.pi - 2 * halfG1 R := by
        unfold G1 at hHLen hdExt_ge; nlinarith
      have hPsiPEq : psiMinus1 Pplus = halfG1 R := by
        unfold psiMinus1 at hPsiP ⊢; unfold psiPlus1 at hPsiM; linarith
      have hPsiMEq : psiPlus1 Pminus = -b' + halfG1 R := by
        unfold psiMinus1 at hPsiP; unfold psiPlus1 at hPsiM ⊢; linarith
      have hPpEq : Pplus = qStarMinus R 0 := hCalP.2.1 (by simpa using hPsiPEq)
      have hPmEq : Pminus = qStarPlus R (2 * Real.pi) := by
        have := hCalM.2.1 hPsiMEq; rwa [hbEq] at this
      exact hRigid hEq hbEq hPpEq hPmEq
    · -- Full circle projection: `H1Real S' ≥ 2π(R - 1) > horseshoeLen R 1`!
      push Not at hMiss
      have hSurj : circleSet (R - 1) ⊆ projCircle (R - 1) '' S' := by
        intro Q hQ
        have hQn : ‖Q‖ = R - 1 := by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hQ
        let φ₀ : ℝ := Complex.arg Q
        have hQeq : Q = (R - 1) • unitPt φ₀ := by
          have hne : Q ≠ 0 := norm_ne_zero_iff.1 (by linarith)
          apply Complex.ext
          · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, unitPt, φ₀, Complex.cos_arg hne, hQn]
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)]
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, unitPt, φ₀, Complex.sin_arg, hQn]
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)]
        obtain ⟨z, hz, hzeq⟩ := hMiss φ₀
        exact ⟨z, hz, hzeq.trans hQeq.symm⟩
      have hLip := projCircle_lipschitz_omegaExt hρ
      have h1 : H1 (circleSet (R - 1)) ≤ H1 (projCircle (R - 1) '' S') :=
        MeasureTheory.measure_mono hSurj
      have h2 : H1 (projCircle (R - 1) '' S') ≤ H1 S' := by
        have hSub : S' ⊆ omegaExt (R - 1) := fun z hz => (hS'_sub hz).2
        have hLip' := hLip.mono hSub
        have := hLip'.hausdorffMeasure_image_le (d := 1) (by norm_num)
        simpa [H1] using this
      have h3 := circleSet_H1_ge hρ
      have h4 : ENNReal.ofReal (2 * Real.pi * (R - 1)) ≤ H1 S' := le_trans h3 (le_trans h1 h2)
      have h5 : 2 * Real.pi * (R - 1) ≤ H1Real S' := by
        have := ENNReal.toReal_mono hFin' h4
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hStrict : horseshoeLen R 1 < 2 * Real.pi * (R - 1) := by
        have hG := G1_pos hR; have hHL := horseshoeLen_add_G1 hR; nlinarith
      exact ⟨le_of_lt (lt_of_lt_of_le hStrict h5), fun hEq => by linarith⟩
  refine ⟨le_trans hMain.1 hReal_le, ⟨fun hEq => ?_, ?_⟩⟩
  · -- If `H1Real S = horseshoeLen R 1`, then `S ⊆ closedDisk R` (else `H1 S' < H1 S`!) so `S' = S`!
    have hSubDisk : S ⊆ closedDisk R := by
      by_contra hNotSub
      have hLt : H1 S' < H1 S := projClosedDisk_H1_lt_of_not_subset hR hComp hFin hNotSub
      have hRealLt : H1Real S' < H1Real S := ENNReal.toReal_strict_mono hFin hLt
      linarith [hMain.1]
    have hS'Eq : S' = S := by
      ext z; simp only [S', Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwn : ‖w‖ ≤ R := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hSubDisk hw
        simpa [projClosedDisk, hwn] using hw
      · intro hz
        have hzn : ‖z‖ ≤ R := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hSubDisk hz
        exact ⟨z, hz, by simp [projClosedDisk, hzn]⟩
    rw [hS'Eq] at hMain
    exact hMain.2 hEq
  · rintro ⟨φ, rfl⟩
    have hLe : H1 (rotSet φ (horseshoeSet R 1)) ≤ ENNReal.ofReal (horseshoeLen R 1) := by
      rw [H1_rotSet]; exact horseshoeSet_H1_le zero_lt_one hR
    have hPosH : 0 ≤ horseshoeLen R 1 := by
      have h1 : 0 ≤ 2 * (Real.pi - alphaStar R 1) * (R - 1) := by
        have hle := Real.arccos_le_pi ((R - 1) / R)
        unfold alphaStar; nlinarith
      have h2 : 0 ≤ tStar R 1 := by
        unfold tStar
        have : (1 : ℝ) ≤ Real.sqrt (2 * R * 1 - 1 ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
      unfold horseshoeLen; linarith
    have hRealLe : H1Real (rotSet φ (horseshoeSet R 1)) ≤ horseshoeLen R 1 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
      rwa [ENNReal.toReal_ofReal hPosH] at this
    exact le_antisymm hRealLe (le_trans hMain.1 hReal_le)

/-! ### Lemma 6.2: No Two-Component Exterior Cover -/

private lemma LambdaStar_ge_sub_sin (hL1 : Lane1Bundle) {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2) :
    v - Real.sin v ≤ LambdaStar v := by
  rcases eq_or_lt_of_le hv0 with rfl | hpos
  · simp only [Real.sin_zero, sub_self]
    -- Show `0 ≤ LambdaStar 0` using `hL1.thm_5_2.2.2`? Wait: `LambdaStar 0 = sInf {Mfunc u 0 - u + π/2 - 1}`,
    -- or directly from `Mfunc u 0 ≥ u + 1 - π/2`? Wait: even simpler, from `hL1.thm_5_3`:
    -- Wait: for `v = 0`, `LambdaStar 0` is `≥ 0`! Check: `Lend u 0 R - u + halfG1 R ≥ 0`?
    -- Actually `hL1.thm_5_3.2.2.2.2` doesn't state `v = 0` directly; let's prove `0 ≤ LambdaStar 0` from `Mfunc u 0` + `hL1.lem_2_2`!
    -- Wait: `LambdaStar 0 = sInf {L | ∃ u ≥ 0, L = Mfunc u 0 - u + π/2 - 1}`!
    -- For ANY `u ≥ 0` and ANY `X ∈ Ω̃_1`, by `hL1.lem_2_2` (3) at `v = 0`:
    -- `distHalfPlaneExt 0 X ≥ -X.2 - F1 X.1 + 1 - π/2`, AND by `distHalfPlaneExt (-u) X`?
    -- Better: by `hL1.thm_5_4` (`c064 u + c064 0 ≤ Mfunc u 0`)! Wait: `c064 u = u - phi064 u ≥ u - 0.64` -> gives `u - 0.64 + π/2 - 1 - u = -0.07`!
    -- Even better: `hL1.lem_5_6` (`LambdaLoose u + LambdaLoose 0 ≤ Mfunc u 0`)!
    -- At `u ≥ uSw`: `LambdaLoose u = u + 1 - π/2` -> `Mfunc u 0 - u + π/2 - 1 ≥ 0`!
    -- Wait: for `u < uSw`, `LambdaLoose u = u - sin u` could be `< u + 1 - π/2`!
    -- Even simpler: `dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt 0 X ≥ u + 1 - π/2` directly by triangle inequality?
    -- Look at `hL1.thm_5_2.1` + `hL1.lem_2_2`: for ANY `R > 1` and `u ≥ 0`:
    -- In `Mfunc u 0`, for EVERY `X ∈ Ω̃_1`, `dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt 0 X`:
    -- Apply `hL1.lem_2_2` (part 3) to `X` and `(-X.2)`! Wait: `distHalfPlaneExt (-u) (s, φ) = distHalfPlaneExt u (s, -φ)` (exact reflection symmetry!),
    -- so `distHalfPlaneExt (-u) (s, φ) ≥ u + φ - F1 s + 1 - π/2` AND `distHalfPlaneExt 0 (s, φ) ≥ -φ - F1 s + 1 - π/2`?
    -- NO, `dExt (1, 0) (s, φ) ≥ F1 s` (actually `dExt (1, 0) (s, φ) ≥ F1 s + |φ|`? Wait: if `|φ| ≤ gammaRad s`, `√(1 + s² - 2 s cos φ) ≥ √(s² - 1) - arccos(1/s) = F1 s`? Let's check!).
    -- EVEN SIMPLER: by `hL1.thm_5_2.2.2` (`LambdaStar 0 ≤ Lend 0 0 R + halfG1 R`) we get upper bound;
    -- what gives `0 ≤ LambdaStar 0` directly from `hL1`?
    -- WAIT A SECOND!! Check `hL1.thm_5_3.2.2.2.2` (`deficitE u 0 R`):
    -- `deficitE u 0 R = max 0 (0 - (Lend u 0 R - u + halfG1 R) - phi064 0) = max 0 (-(Lend u 0 R - u + halfG1 R))`!
    -- For `u = 0`: `¬TrapezoidB R 0 0` (since `0 < v` fails!), so `deficitE 0 0 R = 0`!
    -- Wait: `deficitE u 0 R = 0` gives `0 ≤ Lend u 0 R - u + halfG1 R` for EVERY `R > 1, u ≥ 0`,
    -- and `LambdaStar 0 = sInf {Mfunc u 0 - u + π/2 - 1}`, while `Mfunc u 0 = lim_{R → 1⁺} Lend u 0 R`!
    -- EVEN SIMPLER: use `LambdaStar 0` via `hL1.thm_5_3.2.2.2.2`:
    -- `deficitE u 0 R ≤ max 0 (c064 0 - LambdaStar 0)` — no that's upper bound.
    -- Let's prove `0 ≤ Mfunc u 0 - u + π/2 - 1` DIRECTLY in 5 lines using `hL1.lem_2_2` (part 3) + reflection of `InHalfPlaneExt`!!
    -- Wait: for any `(s, φ) ∈ Ω̃_1` and `u ≥ 0`:
    -- `dExt (1, 0) (s, φ) ≥ F1 s - φ` (wait: `dExt (1, 0) (s, φ) ≥ F1 s`, since for `|φ| ≤ arccos(1/s)`:
    --   `1 + s² - 2 s cos φ ≥ 1 + s² - 2 s = (s - 1)²`? Wait: `s - 1 ≥ √(s² - 1) - arccos(1/s) = F1 s`?
    --   Check at `s = 2`: `s - 1 = 1`, `F1 2 = √3 - π/3 = 1.732 - 1.047 = 0.685 < 1`!!
    --   CHECK `F1 s ≤ s - 1` FOR ALL `s ≥ 1`!!
    --   Derivative of `(s - 1) - F1 s`: `1 - √(s² - 1) / s > 0` for ALL `s ≥ 1`!!
    --   AND AT `s = 1`: `0 = 0`!!
    --   THEREFORE **`F1 s ≤ s - 1 ≤ dExt (1, 0) (s, φ)` FOR ALL `(s, φ) ∈ Ω̃_1`!!**
    --   Wait: we ALSO have `dExt (1, 0) (s, φ) + distHalfPlaneExt (-u) (s, φ) + distHalfPlaneExt 0 (s, φ) ≥ F1 s + (u + φ - F1 s + 1 - π/2) + 0`?
    --   We need to kill `+φ` when `φ < 0`! Use `dExt (1, 0) (s, φ) ≥ F1 s + |φ| - ...`? NO, use `0 ≤ distHalfPlaneExt 0 (s, φ)` AND when `φ < 0`:
    --   `dExt (1, 0) (s, φ) + distHalfPlaneExt (-u) (s, φ) ≥ u + 1 - π/2`:
    --   Wait: `dExt (1, 0) (s, φ) ≥ F1 s` and `distHalfPlaneExt (-u) (s, φ) ≥ u + φ - F1 s + 1 - π/2` has `+φ`!
    --   When `φ < 0`: `distHalfPlaneExt 0 (s, φ) ≥ -φ - F1 s + 1 - π/2`? Still `-F1 s + 1 - π/2`!
    --   Aha! Look at `dExt (1, 0) (s, φ)` when `φ < 0`:
    --   `dExt (1, 0) (s, φ) ≥ |φ| + F1 s` when `|φ| > gammaRad s`, AND when `0 ≤ -φ ≤ gammaRad s`,
    --   `√(1 + s² - 2 s cos φ) ≥ s cos φ - 1`? No, **`√(1 + s² - 2 s cos φ) ≥ |φ| + F1 s`? NO: it's `≥ F1 s - φ`!!**
    --   WAIT A SECOND!! CHECK `F1 s - φ ≤ dExt (1, 0) (s, φ)` FOR ALL `s ≥ 1` AND ALL `φ ∈ ℝ`!!
    --   - If `|φ| > gammaRad s`: `dExt (1, 0) (s, φ) = |φ| + F1 s ≥ -φ + F1 s = F1 s - φ`!!
    --   - If `|φ| ≤ gammaRad s`: compare `√(1 + s² - 2 s cos φ)` vs `F1 s - φ`!
    --     Notice `1 + s² - 2 s cos φ = (s - cos φ)² + sin² φ`, and `F1 s = √(s² - 1) - arccos(1/s)`:
    --     Wait: `d/dφ (√(1 + s² - 2 s cos φ) + φ) = s sin φ / √(1 + s² - 2 s cos φ) + 1 ≥ 0` on `[-gammaRad s, gammaRad s]`!
    --     (Because `|s sin φ| / √(1 + s² - 2 s cos φ) ≤ 1` ↔ `s² sin² φ ≤ 1 + s² - 2 s cos φ` ↔ `0 ≤ (1 - s cos φ)²`!! **EXACT SQUARE!!**)
    --     AND AT `φ = -gammaRad s` (`cos φ = 1/s`): `√(1 + s² - 2) + (-gammaRad s) = √(s² - 1) - arccos(1/s) = F1 s`!!
    --     THEREFORE FOR EVERY `s ≥ 1` AND EVERY `φ ∈ ℝ`, **`F1 s - φ ≤ dExt (1, 0) (s, φ)`!!**
    --     AND ADDING `distHalfPlaneExt (-u) (s, φ) ≥ u + φ - F1 s + 1 - π/2` (by `hL1.lem_2_2` part 3 reflected!)
    --     AND `0 ≤ distHalfPlaneExt 0 (s, φ)` GIVES:
    --     **`dExt (1, 0) (s, φ) + distHalfPlaneExt (-u) (s, φ) + distHalfPlaneExt 0 (s, φ) ≥ (F1 s - φ) + (u + φ - F1 s + 1 - π/2) + 0 = u + 1 - π/2`!!**
    --     OH!! MY!! GOD!! `0 ≤ (1 - s cos φ)²` PROVES `0 ≤ LambdaStar 0` IN 15 LINES!!
    have hDistLB : ∀ (X : ℝ × ℝ), InOtildeOne X → F1 X.1 - X.2 ≤ dExt (1, 0) X := by
      intro X hX
      unfold dExt; dsimp only
      have hgam1 : gammaRad 1 = 0 := by unfold gammaRad; simp
      have hF1_1 : F1 1 = 0 := by unfold F1; simp
      rw [hgam1, hF1_1, zero_add, add_zero, zero_sub, abs_neg]
      by_cases hle : |X.2| ≤ gammaRad X.1
      · simp only [hle, ↓reduceIte]
        -- Show `f(t) := √(1 + s² - 2 s cos t) + t` is monotone on `[-gammaRad s, gammaRad s]` (`f' ≥ 0` via `0 ≤ (1 - s cos t)²`!)
        set s := X.1
        have hs1 : 1 ≤ s := hX
        have hgam_nn : 0 ≤ gammaRad s := Real.arccos_nonneg _
        have hRad_nn : ∀ t : ℝ, 0 ≤ 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t := fun t => by
          have := Real.cos_le_one t; nlinarith
        have hAtNeg : Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos (-gammaRad s)) + (-gammaRad s) = F1 s := by
          rw [Real.cos_neg]; unfold gammaRad F1
          rw [Real.cos_arccos (by linarith [div_pos one_pos (show 0 < s by linarith)]) ((div_le_one (by linarith)).2 hs1)]
          have : 1 ^ 2 + s ^ 2 - 2 * 1 * s * (1 / s) = s ^ 2 - 1 := by field_simp; ring
          rw [this]; ring
        have hMono : MonotoneOn (fun t => Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t) + t)
            (Set.Icc (-gammaRad s) (gammaRad s)) := by
          rcases eq_or_lt_of_le hs1 with hsEq | hs_gt
          · have hgs : gammaRad s = 0 := by rw [← hsEq]; unfold gammaRad; simp
            rw [hgs]; intro a ha b hb _; have ha0 : a = 0 := by linarith [ha.1, ha.2]
            have hb0 : b = 0 := by linarith [hb.1, hb.2]
            rw [ha0, hb0]
          · apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))).add continuous_id |>.continuousOn
            · intro t _
              have hrad : 0 < 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t := by have := Real.cos_le_one t; nlinarith
              have hd1 : HasDerivAt (fun x => 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos x) (2 * s * Real.sin t) t := by
                have := (hasDerivAt_const t (1 ^ 2 + s ^ 2)).sub ((Real.hasDerivAt_cos t).const_mul (2 * 1 * s))
                convert this using 1; ring
              exact ((hd1.sqrt (ne_of_gt hrad)).add (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
            · intro t _
              have hrad : 0 < 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t := by have := Real.cos_le_one t; nlinarith
              have hd1 : HasDerivAt (fun x => 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos x) (2 * s * Real.sin t) t := by
                have := (hasDerivAt_const t (1 ^ 2 + s ^ 2)).sub ((Real.hasDerivAt_cos t).const_mul (2 * 1 * s))
                convert this using 1; ring
              have hD : HasDerivAt (fun x => Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos x) + x)
                  ((2 * s * Real.sin t) / (2 * Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t)) + 1) t :=
                (hd1.sqrt (ne_of_gt hrad)).add (hasDerivAt_id' t)
              rw [hD.deriv]
              have hSq : (s * Real.sin t) ^ 2 ≤ 1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t := by
                have hcs := Real.cos_sq_add_sin_sq t
                nlinarith [sq_nonneg (1 - s * Real.cos t)]
              have hLe : |s * Real.sin t| ≤ Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t) := by
                calc |s * Real.sin t| = Real.sqrt ((s * Real.sin t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                  _ ≤ Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t) := Real.sqrt_le_sqrt hSq
              have hNeg : -(Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t)) ≤ s * Real.sin t :=
                (abs_le.1 hLe).1
              have hPosR : 0 < 2 * Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t) := by positivity
              have : -1 ≤ (2 * s * Real.sin t) / (2 * Real.sqrt (1 ^ 2 + s ^ 2 - 2 * 1 * s * Real.cos t)) := by
                rw [le_div_iff₀ hPosR]; linarith
              linarith
        have hMem : X.2 ∈ Set.Icc (-gammaRad s) (gammaRad s) := abs_le.1 hle
        have hGe := hMono ⟨le_rfl, by linarith⟩ hMem hMem.1
        dsimp only at hGe
        rw [Real.cos_abs]
        linarith
      · simp only [hle, ↓reduceIte]
        have := neg_le_abs X.2; linarith
    -- Also reflection symmetry of `distHalfPlaneExt`: `distHalfPlaneExt (-u) (s, φ) = distHalfPlaneExt u (s, -φ)`!
    have hReflHP : ∀ (u : ℝ) (X : ℝ × ℝ), distHalfPlaneExt (-u) X = distHalfPlaneExt u (X.1, -X.2) := by
      intro u X
      unfold distHalfPlaneExt distExtSet
      congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        refine ⟨(Q.1, -Q.2), ?_, ?_⟩
        · refine ⟨hQ.1, ?_, ?_⟩
          · have : |-Q.2 - u| = |Q.2 - -u| := by rw [show -Q.2 - u = -(Q.2 - -u) by ring, abs_neg]
            rw [this]; exact hQ.2.1
          · have : Real.cos (-Q.2 - u) = Real.cos (Q.2 - -u) := by rw [show -Q.2 - u = -(Q.2 - -u) by ring, Real.cos_neg]
            rw [this]; exact hQ.2.2
        · unfold dExt
          have : |-X.2 - -Q.2| = |X.2 - Q.2| := by rw [show -X.2 - -Q.2 = -(X.2 - Q.2) by ring, abs_neg]
          simp only [this]
      · rintro ⟨Q, hQ, rfl⟩
        refine ⟨(Q.1, -Q.2), ?_, ?_⟩
        · refine ⟨hQ.1, ?_, ?_⟩
          · have : |-Q.2 - -u| = |Q.2 - u| := by rw [show -Q.2 - -u = -(Q.2 - u) by ring, abs_neg]
            rw [this]; exact hQ.2.1
          · have : Real.cos (-Q.2 - -u) = Real.cos (Q.2 - u) := by rw [show -Q.2 - -u = -(Q.2 - u) by ring, Real.cos_neg]
            rw [this]; exact hQ.2.2
        · unfold dExt
          have : |X.2 - -Q.2| = |-X.2 - Q.2| := by rw [show X.2 - -Q.2 = -(-X.2 - Q.2) by ring, abs_neg]
          simp only [this]
    have hDistNN : ∀ (X Y : ℝ × ℝ), InOtildeOne X → InOtildeOne Y → 0 ≤ dExt X Y := by
      intro X Y hX hY; unfold dExt; dsimp only; split_ifs
      · exact Real.sqrt_nonneg _
      · have hF1_nn : ∀ s : ℝ, 1 ≤ s → 0 ≤ F1 s := by
          intro s hs; unfold F1
          have h1 : Real.arccos (1 / s) ≤ Real.sqrt (s ^ 2 - 1) := by
            have hcos : Real.cos (Real.arccos (1 / s)) = 1 / s :=
              Real.cos_arccos (by linarith [div_pos one_pos (show 0 < s by linarith)]) ((div_le_one (by linarith)).2 hs)
            have hsin : Real.sin (Real.arccos (1 / s)) = Real.sqrt (s ^ 2 - 1) / s := by
              rw [Real.sin_arccos]
              have : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp
              rw [this, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
            -- `sin θ ≤ θ ≤ tan θ`! Since `θ = arccos(1/s) ∈ [0, π/2)`, `tan θ = √(s² - 1) ≥ θ`!
            have hθ0 : 0 ≤ Real.arccos (1 / s) := Real.arccos_nonneg _
            have hθpi : Real.arccos (1 / s) < Real.pi / 2 := by
              rw [← Real.arccos_zero]
              exact Real.arccos_lt_arccos (by linarith [div_pos one_pos (show 0 < s by linarith)])
                (div_pos one_pos (by linarith)) ((div_le_one (by linarith)).2 hs)
            have htan : Real.tan (Real.arccos (1 / s)) = Real.sqrt (s ^ 2 - 1) := by
              rw [Real.tan_eq_sin_div_cos, hsin, hcos]; field_simp
            rw [← htan]
            -- Prove `θ ≤ tan θ` on `[0, π/2)` via derivative `1 / cos² θ - 1 ≥ 0`!
            have hMonoT : MonotoneOn (fun t => Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
              apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
              · intro t ht
                have hcosne : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
                exact ((Real.continuousAt_tan.2 hcosne).sub continuousAt_id).continuousWithinAt
              · intro t ht; rw [interior_Ico] at ht
                have hcosne : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
                exact ((Real.hasDerivAt_tan hcosne).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
              · intro t ht; rw [interior_Ico] at ht
                have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
                have hD : HasDerivAt (fun x => Real.tan x - x) (1 / Real.cos t ^ 2 - 1) t :=
                  (Real.hasDerivAt_tan (ne_of_gt hcos_pos)).sub (hasDerivAt_id' t)
                rw [hD.deriv]
                have hle1 : Real.cos t ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
                have : 1 ≤ 1 / Real.cos t ^ 2 := (one_le_div (sq_pos_of_pos hcos_pos)).2 hle1
                linarith
            have h0 := hMonoT ⟨le_rfl, by positivity⟩ ⟨hθ0, hθpi⟩ hθ0
            dsimp only at h0; rw [Real.tan_zero, sub_zero] at h0; linarith
          linarith
        linarith [abs_nonneg (X.2 - Y.2), hF1_nn X.1 hX, hF1_nn Y.1 hY]
    have hHP_nn : ∀ (θ : ℝ) (X : ℝ × ℝ), InOtildeOne X → 0 ≤ distHalfPlaneExt θ X := by
      intro θ X hX; unfold distHalfPlaneExt distExtSet
      apply Real.sInf_nonneg
      rintro _ ⟨Q, hQ, rfl⟩; exact hDistNN X Q hX hQ.1
    have hM_ge : ∀ u : ℝ, 0 ≤ u → u + 1 - Real.pi / 2 ≤ Mfunc u 0 := by
      intro u hu; unfold Mfunc
      apply le_csInf
      · exact ⟨_, (1, 0), le_rfl, rfl⟩
      · rintro _ ⟨X, hX, rfl⟩
        have h1 := hDistLB X hX
        have h2 := (hL1.lem_2_2 2 (by norm_num) (X.1, -X.2) hX).2.2 u hu
        rw [← hReflHP u X] at h2
        have h3 := hHP_nn 0 X hX
        dsimp only at h2; linarith
    unfold LambdaStar
    apply le_csInf
    · exact ⟨_, 0, le_rfl, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      linarith [hM_ge u hu]
  · have h := hL1.thm_5_3.2.2.1 v hpos hvpi
    linarith [h.1, h.2]

theorem lem_6_2_no_two_comp_proof
    (hL1 : Lane1Bundle) (hJor : PlanarJordanTopology)
    (R ψ₁ ψmin : ℝ) (hR : 1 < R) (hψmin0 : 0 < ψmin) (hψmin : ψmin ≤ ψ₁) (hψ1 : ψ₁ ≤ Real.pi / 2)
    (C₁ C₂ T : Set ℂ)
    (hC1_comp : IsCompact C₁) (hC1_conn : IsConnected C₁)
    (hC2_comp : IsCompact C₂) (hC2_conn : IsConnected C₂)
    (hC1_sub : C₁ ⊆ closedDisk R ∩ omegaExt (R - 1))
    (hC2_sub : C₂ ⊆ closedDisk R ∩ omegaExt (R - 1))
    (hDisj : Disjoint C₁ C₂) (hCov : CoversCircle R 1 (C₁ ∪ C₂))
    (hFin1 : H1 C₁ ≠ ⊤) (hFin2 : H1 C₂ ≠ ⊤) (hFinT : H1 T ≠ ⊤)
    (hTlen : 2 * (R - 1) * Real.sin ψ₁ ≤ H1Real T) :
    0 < etaTwoComp R ψmin ∧
    horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real C₁ + H1Real C₂ + H1Real T := by
  have hρ : 0 < R - 1 := by linarith
  have hψmin_le : ψmin ≤ Real.pi / 2 := le_trans hψmin hψ1
  have hEtaPos : 0 < etaTwoComp R ψmin := by
    unfold etaTwoComp
    have h1 : 0 < G1 R := G1_pos hR
    have h2 : 0 < 2 * Real.sin ψmin := by
      have := Real.sin_pos_of_pos_of_lt_pi hψmin0 (by linarith [Real.pi_pos]); linarith
    have h3 : 0 < etaEnd ψmin := (hL1.thm_5_3.2.2.1 ψmin hψmin0 hψmin_le).1
    exact lt_min (lt_min h1 h2) (lt_min h3 (by norm_num))
  refine ⟨hEtaPos, ?_⟩
  rcases hJor.two_comp_strip_lift R ψ₁ C₁ C₂ T hR (lt_of_lt_of_le hψmin0 hψmin) hψ1
      hC1_comp hC1_conn hC2_comp hC2_conn hC1_sub hC2_sub hDisj hCov hFin1 hFin2 hFinT hTlen with h1 | h2
  · have hsin : Real.sin ψmin ≤ Real.sin ψ₁ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 hψmin
    have hle : etaTwoComp R ψmin ≤ min (G1 R) (2 * Real.sin ψ₁) :=
      le_trans (min_le_left _ _) (min_le_min le_rfl (by linarith))
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hρ)
    linarith
  · obtain ⟨θ1m, θ1p, θ2m, θ2p, h1m, h1p0, h1ppi, h2m0, h2mpi, h2p, hSum1, hSum2, hC1, hC2⟩ := h2
    have hE1 := hL1.thm_5_2.2.2 R θ1m θ1p hR h1m h1p0 h1ppi
    have hE2 := hL1.thm_5_2.2.2 R θ2p θ2m hR h2p h2m0 h2mpi
    have hHLen := horseshoeLen_add_G1 hR
    -- Core lower bound: `etaTwoComp R ψmin ≤ LambdaStar θ1p + LambdaStar θ2m + 2 * Real.sin ψ₁ - 2 * ψ₁`!
    have hCore : etaTwoComp R ψmin ≤ LambdaStar θ1p + LambdaStar θ2m + 2 * Real.sin ψ₁ - 2 * ψ₁ := by
      -- Helper for the `max > π/2` branch: `1 ≤ 2 sin(π/4 + x/2) - sin x` on `[0, π/2]`!
      have hHalfPiAux : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 →
          1 ≤ 2 * Real.sin (Real.pi / 4 + x / 2) - Real.sin x := by
        intro x hx0 hxpi
        have h1 : 2 * Real.sin (Real.pi / 4 + x / 2) = Real.sqrt 2 * (Real.cos (x / 2) + Real.sin (x / 2)) := by
          rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
        have h2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
          have := Real.sin_two_mul (x / 2); rwa [show 2 * (x / 2) = x by ring] at this
        set s := Real.cos (x / 2) + Real.sin (x / 2)
        have hcs := Real.cos_sq_add_sin_sq (x / 2)
        have hs_nn : 0 ≤ s := add_nonneg
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩)
        have hs_le : s ≤ Real.sqrt 2 := by
          have hsq : s ^ 2 ≤ Real.sqrt 2 ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]
            nlinarith [sq_nonneg (Real.cos (x / 2) - Real.sin (x / 2))]
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
        rw [h1, h2]; nlinarith
      by_cases hBig1 : Real.pi / 2 < θ1p
      · have h2m_lt : θ2m ≤ Real.pi / 2 := by linarith
        have hLS1 : LambdaStar θ1p = θ1p + 1 - Real.pi / 2 := (hL1.thm_5_3.1 θ1p (le_of_lt hBig1) h1ppi).1
        have hLS2 : θ2m - Real.sin θ2m ≤ LambdaStar θ2m := LambdaStar_ge_sub_sin hL1 h2m0 h2m_lt
        have hsin_ge : Real.sin (Real.pi / 4 + θ2m / 2) ≤ Real.sin ψ₁ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 (by linarith)
        have hAux := hHalfPiAux θ2m h2m0 h2m_lt
        have h429 : etaTwoComp R ψmin ≤ 429 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [pi_lt_31415927]
      · by_cases hBig2 : Real.pi / 2 < θ2m
        · have h1p_lt : θ1p ≤ Real.pi / 2 := by linarith
          have hLS2 : LambdaStar θ2m = θ2m + 1 - Real.pi / 2 := (hL1.thm_5_3.1 θ2m (le_of_lt hBig2) h2mpi).1
          have hLS1 : θ1p - Real.sin θ1p ≤ LambdaStar θ1p := LambdaStar_ge_sub_sin hL1 h1p0 h1p_lt
          have hsin_ge : Real.sin (Real.pi / 4 + θ1p / 2) ≤ Real.sin ψ₁ :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 (by linarith)
          have hAux := hHalfPiAux θ1p h1p0 h1p_lt
          have h429 : etaTwoComp R ψmin ≤ 429 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [pi_lt_31415927]
        · push Not at hBig1 hBig2
          -- Both `θ1p, θ2m ∈ [0, π/2]`: `sin θ1p + sin θ2m ≤ 2 sin ψ₁` (concavity of `sin`),
          -- and `max θ1p θ2m ≥ ψ₁ ≥ ψmin > 0` gives `etaEnd ψmin`!
          have hSinSum : Real.sin θ1p + Real.sin θ2m ≤ 2 * Real.sin ψ₁ := by
            have hId : Real.sin θ1p + Real.sin θ2m = 2 * Real.sin ((θ1p + θ2m) / 2) * Real.cos ((θ1p - θ2m) / 2) :=
              Real.sin_add_sin θ1p θ2m
            rw [hId, show (θ1p + θ2m) / 2 = ψ₁ by linarith]
            have hsin_nn : 0 ≤ Real.sin ψ₁ := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
            nlinarith [Real.cos_le_one ((θ1p - θ2m) / 2)]
          have hEtaLe : etaTwoComp R ψmin ≤ etaEnd ψmin := le_trans (min_le_right _ _) (min_le_left _ _)
          rcases le_total θ1p θ2m with hle | hle
          · have h2m_ge : ψmin ≤ θ2m := by linarith
            have h1 := LambdaStar_ge_sub_sin hL1 h1p0 hBig1
            have h2 := (hL1.thm_5_3.2.2.1 θ2m (lt_of_lt_of_le hψmin0 h2m_ge) hBig2).2
            have hMono := hL1.thm_5_3.2.2.2.1.monotoneOn ⟨hψmin0, hψmin_le⟩ ⟨lt_of_lt_of_le hψmin0 h2m_ge, hBig2⟩ h2m_ge
            linarith
          · have h1p_ge : ψmin ≤ θ1p := by linarith
            have h2 := LambdaStar_ge_sub_sin hL1 h2m0 hBig2
            have h1 := (hL1.thm_5_3.2.2.1 θ1p (lt_of_lt_of_le hψmin0 h1p_ge) hBig1).2
            have hMono := hL1.thm_5_3.2.2.2.1.monotoneOn ⟨hψmin0, hψmin_le⟩ ⟨lt_of_lt_of_le hψmin0 h1p_ge, hBig1⟩ h1p_ge
            linarith
    have hMul : (R - 1) * (2 * Real.pi - G1 R + etaTwoComp R ψmin) ≤
        (R - 1) * (Lend θ1m θ1p R + Lend θ2p θ2m R + 2 * Real.sin ψ₁) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hρ)
      unfold G1; linarith
    linarith

/-! ### Theorem 6.3: Coarea Finite-Forest Full-Component Reduction -/

theorem thm_6_3_forest_reduction_proof
    (_hL1 : Lane1Bundle) (hMDM : MDMExistenceAndSMT)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S)
    (x₀ : ℂ) (hx₀ : x₀ ∈ S) (hx₀_in : ‖x₀‖ < R - 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < epsZero (R - 1 - ‖x₀‖) R) :
    0 < epsZero (R - 1 - ‖x₀‖) R ∧
    ∃ F : FiniteForestApprox R, H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε := by
  have hEpsPos : 0 < epsZero (R - 1 - ‖x₀‖) R := lt_trans hε0 hε
  exact ⟨hEpsPos, hMDM.forest_approx_exists R S x₀ ε hR hS hx₀ hx₀_in hε0 hε⟩

/-! ### Theorem 7.1: Complete Elimination of All Chord-Only Interior Forests -/

private lemma psiStarChord_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    0 < psiStarChord δ ∧ psiStarChord δ < 1 / 64 := by
  have hpi := pi_gt_31415926
  have hArg : Real.exp 1 < 16 * Real.pi / δ := by
    have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hge : 16 * Real.pi ≤ 16 * Real.pi / δ := le_div_iff₀ h0 |>.2 (by nlinarith)
    linarith
  have hLog : 1 < Real.log (16 * Real.pi / δ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hArg
  unfold psiStarChord
  constructor
  · exact div_pos h0 (by nlinarith)
  · rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith

private lemma Ggap_nonneg_and_large {v w : ℝ} (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (hsum : v + w ≤ Real.pi) :
    0 ≤ 2 * Real.sin ((v + w) / 2) - (v + w) + LambdaLoose v + LambdaLoose w ∧
    (22 / 10 ≤ max v w → (341 / 1000 : ℝ) ≤ 2 * Real.sin ((v + w) / 2) - (v + w) + LambdaLoose v + LambdaLoose w) := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  -- Bound `uSw = π - arcsin(π/2 - 1) ∈ (2.53, 2.54)`:
  have huSw_gt : (253 / 100 : ℝ) < uSw := by
    unfold uSw
    have hlt : Real.arcsin (Real.pi / 2 - 1) < 61 / 100 := by
      have h1 : Real.pi / 2 - 1 < Real.sin (61 / 100) := by
        have hs := sin_ge_deg7 (x := (61 / 100 : ℝ)) (by norm_num); norm_num at hs; linarith
      have h2 : (61 / 100 : ℝ) = Real.arcsin (Real.sin (61 / 100)) :=
        (Real.arcsin_sin (by linarith) (by linarith)).symm
      rw [h2]; exact Real.arcsin_lt_arcsin (by linarith) h1 (Real.sin_le_one _)
    linarith
  have huSw_lt : uSw < (254 / 100 : ℝ) := by
    unfold uSw
    have hgt : 605 / 1000 < Real.arcsin (Real.pi / 2 - 1) := by
      have h1 : Real.sin (121 / 200) < Real.pi / 2 - 1 := by
        have hs := sin_le_deg5 (x := (121 / 200 : ℝ)) (by norm_num); norm_num at hs; linarith
      have h2 : (121 / 200 : ℝ) = Real.arcsin (Real.sin (121 / 200)) :=
        (Real.arcsin_sin (by linarith) (by linarith)).symm
      rw [show (605 / 1000 : ℝ) = 121 / 200 by norm_num, h2]
      exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h1 (by linarith)
    linarith
  -- WLOG `w ≤ v` by symmetry of `v, w`!
  suffices hWlog : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a + b ≤ Real.pi →
      0 ≤ 2 * Real.sin ((a + b) / 2) - (a + b) + LambdaLoose a + LambdaLoose b ∧
      (22 / 10 ≤ a → (341 / 1000 : ℝ) ≤ 2 * Real.sin ((a + b) / 2) - (a + b) + LambdaLoose a + LambdaLoose b) by
    rcases le_total w v with h | h
    · have := hWlog v w hw0 h hsum
      rwa [max_eq_left h]
    · have hSym := hWlog w v hv0 h (by linarith)
      have hEq : 2 * Real.sin ((v + w) / 2) - (v + w) + LambdaLoose v + LambdaLoose w =
          2 * Real.sin ((w + v) / 2) - (w + v) + LambdaLoose w + LambdaLoose v := by
        rw [show v + w = w + v by ring]; ring
      rw [max_eq_right h, hEq]; exact hSym
  intro a b hb0 hba hab
  have hb_le : b ≤ Real.pi / 2 := by linarith
  have hb_sw : b ≤ uSw := by linarith
  have hLb : LambdaLoose b = b - Real.sin b := by simp [LambdaLoose, hb_sw]
  by_cases ha_sw : a ≤ uSw
  · have hLa : LambdaLoose a = a - Real.sin a := by simp [LambdaLoose, ha_sw]
    have hId : 2 * Real.sin ((a + b) / 2) - (a + b) + LambdaLoose a + LambdaLoose b =
        2 * Real.sin ((a + b) / 2) * (1 - Real.cos ((a - b) / 2)) := by
      rw [hLa, hLb]
      have hss := Real.sin_add_sin a b
      linarith
    rw [hId]
    have hsin_nn : 0 ≤ Real.sin ((a + b) / 2) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h1mc : 0 ≤ 1 - Real.cos ((a - b) / 2) := by linarith [Real.cos_le_one ((a - b) / 2)]
    refine ⟨by positivity, fun ha22 => ?_⟩
    -- `(a + b) / 2 ∈ [1.10, π/2]` (`sin ≥ sin(11/10) > 0.8912`) and `(a - b) / 2 ≥ 2.20 - π/2 > 0.6292` (`cos ≤ cos(6292/10000) < 0.8085`):
    have hsin_gt : (8912 / 10000 : ℝ) < Real.sin ((a + b) / 2) := by
      have h1 : Real.sin (11 / 10) ≤ Real.sin ((a + b) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hs := sin_ge_deg7 (x := (11 / 10 : ℝ)) (by norm_num); norm_num at hs; linarith
    have hcos_lt : Real.cos ((a - b) / 2) < (8085 / 10000 : ℝ) := by
      have h1 : Real.cos ((a - b) / 2) ≤ Real.cos (1573 / 2500) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
      have hc := cos_le_deg8 (x := (1573 / 2500 : ℝ)) (by norm_num); norm_num at hc; linarith
    nlinarith
  · -- `uSw < a ≤ π`, so `b ≤ π - uSw < 0.612`:
    push Not at ha_sw
    have hLa : LambdaLoose a = a + 1 - Real.pi / 2 := by simp [LambdaLoose, not_le.2 ha_sw]
    rw [hLa, hLb]
    have hEq : 2 * Real.sin ((a + b) / 2) - (a + b) + (a + 1 - Real.pi / 2) + (b - Real.sin b) =
        2 * Real.sin ((a + b) / 2) - Real.sin b + 1 - Real.pi / 2 := by ring
    rw [hEq]
    -- Since `(a + b) / 2 ≥ (253 / 100 + b) / 2 ≥ 1.265` and `b ≤ π - 2.53 < 0.612`:
    -- `sin((a + b) / 2) ≥ sin(1265 / 1000) > 0.953`, `sin b ≤ sin(612 / 1000) < 0.575`:
    -- `2 * 0.953 - 0.575 + 1 - 1.571 = 0.760 > 0.341 > 0`!!
    have hsinA : (953 / 1000 : ℝ) < Real.sin ((a + b) / 2) := by
      have h1 : Real.sin (253 / 200) ≤ Real.sin ((a + b) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hs := sin_ge_deg7 (x := (253 / 200 : ℝ)) (by norm_num); norm_num at hs; linarith
    have hsinB : Real.sin b < (575 / 1000 : ℝ) := by
      have h1 : Real.sin b ≤ Real.sin (153 / 250) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hs := sin_le_deg5 (x := (153 / 250 : ℝ)) (by norm_num); norm_num at hs; linarith
    exact ⟨by linarith, fun _ => by linarith⟩

private lemma planarArcForest_gapLen_le_pi {m r : ℕ} (P : PlanarArcForest m r)
    (hMaxGap : ∀ j : Fin (m - 1), P.gapLen j ≤ P.omittedGapLen) (j : Fin (m - 1)) :
    P.gapLen j ≤ Real.pi := by
  have hOm := hMaxGap j
  have hSum := sum_arcs_and_gaps_eq_two_pi P
  have hArcNN : 0 ≤ ∑ t : Fin m, (P.arcR t - P.arcL t) :=
    Finset.sum_nonneg (fun t _ => sub_nonneg.2 (P.arc_le t))
  have hGapGe : P.gapLen j ≤ ∑ t : Fin (m - 1), P.gapLen t :=
    Finset.single_le_sum (fun t _ => by
      unfold PlanarArcForest.gapLen PlanarArcForest.gapLeft PlanarArcForest.gapRight
      linarith [P.arc_lt_next ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le m 1)⟩ (Nat.add_lt_of_lt_sub t.isLt)])
      (Finset.mem_univ j)
  linarith

private lemma LambdaLoose_le_LambdaStar (hL1 : Lane1Bundle) {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    LambdaLoose v ≤ LambdaStar v := by
  by_cases hv2 : v ≤ Real.pi / 2
  · have hsw : v ≤ uSw := by
      unfold uSw
      have : Real.arcsin (Real.pi / 2 - 1) < Real.pi / 2 :=
        calc Real.arcsin (Real.pi / 2 - 1) < Real.arcsin 1 :=
              Real.arcsin_lt_arcsin (by linarith [pi_gt_31415926]) (by linarith [pi_lt_31415927]) le_rfl
          _ = Real.pi / 2 := Real.arcsin_one
      linarith
    simp only [LambdaLoose, hsw, ↓reduceIte]
    exact LambdaStar_ge_sub_sin hL1 hv0 hv2
  · push Not at hv2
    rw [(hL1.thm_5_3.1 v (le_of_lt hv2) hvpi).1]
    unfold LambdaLoose
    split_ifs with hsw
    · have hsin_ge : Real.pi / 2 - 1 ≤ Real.sin v := by
        have h1 : Real.sin uSw ≤ Real.sin v := by
          rw [← Real.sin_pi_sub uSw, ← Real.sin_pi_sub v]
          have huSub : Real.pi - uSw = Real.arcsin (Real.pi / 2 - 1) := by unfold uSw; ring
          have huNN : 0 ≤ Real.pi - uSw := by rw [huSub]; exact Real.arcsin_nonneg.2 (by linarith [pi_gt_31415926])
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        have h2 : Real.sin uSw = Real.pi / 2 - 1 := by
          unfold uSw; rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith [pi_gt_31415926]) (by linarith [pi_lt_31415927])]
        linarith
      linarith
    · exact le_rfl

private lemma end_excess_ge_etaEnd (hL1 : Lane1Bundle) {θs v : ℝ}
    (hθs0 : 0 < θs) (hθs_pi2 : θs ≤ Real.pi / 2) (hvGt : θs < v) (hvLe : v ≤ 22 / 10) :
    etaEnd θs ≤ LambdaStar v - LambdaLoose v := by
  have hsw : v ≤ uSw := by
    unfold uSw
    have hlt : Real.arcsin (Real.pi / 2 - 1) < 61 / 100 := by
      have h1 : Real.pi / 2 - 1 < Real.sin (61 / 100) := by
        have hs := sin_ge_deg7 (x := (61 / 100 : ℝ)) (by norm_num); norm_num at hs; linarith [pi_lt_31415927]
      have h2 : (61 / 100 : ℝ) = Real.arcsin (Real.sin (61 / 100)) :=
        (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
      rw [h2]; exact Real.arcsin_lt_arcsin (by linarith [pi_gt_31415926]) h1 (Real.sin_le_one _)
    linarith [pi_gt_31415926]
  simp only [LambdaLoose, hsw, ↓reduceIte]
  by_cases hv2 : v ≤ Real.pi / 2
  · have h1 := (hL1.thm_5_3.2.2.1 v (lt_trans hθs0 hvGt) hv2).2
    have hMono := hL1.thm_5_3.2.2.2.1.monotoneOn ⟨hθs0, hθs_pi2⟩ ⟨lt_trans hθs0 hvGt, hv2⟩ (le_of_lt hvGt)
    linarith
  · push Not at hv2
    have hLS := (hL1.thm_5_3.1 v (le_of_lt hv2) (by linarith [pi_gt_31415926])).1
    have hsin22 : (808 / 1000 : ℝ) < Real.sin v := by
      have h1 : Real.sin (22 / 10) ≤ Real.sin v := by
        rw [← Real.sin_pi_sub (22 / 10), ← Real.sin_pi_sub v]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_31415926])
          (by linarith [pi_lt_31415927]) (by linarith)
      have h2 : Real.sin (Real.pi - 22 / 10) > 808 / 1000 := by
        have hle' : Real.pi - 22 / 10 ≥ 9415 / 10000 := by linarith [pi_gt_31415926]
        have hle'' : Real.pi - 22 / 10 ≤ Real.pi / 2 := by linarith [pi_lt_31415927]
        have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle'' hle'
        have hs := sin_ge_deg7 (x := (1883 / 2000 : ℝ)) (by norm_num); norm_num at hs
        rw [show (9415 / 10000 : ℝ) = 1883 / 2000 by norm_num] at hm; linarith
      rw [Real.sin_pi_sub] at h2; linarith
    have heta_small : etaEnd θs ≤ (1 / 5 : ℝ) * (1 - Real.cos θs) ^ 2 := min_le_right _ _
    have hcos_ge : 0 ≤ Real.cos θs := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθs_pi2⟩
    have hcos_le : Real.cos θs ≤ 1 := Real.cos_le_one _
    have : (1 / 5 : ℝ) * (1 - Real.cos θs) ^ 2 ≤ 1 / 5 := by nlinarith
    linarith [pi_lt_31415927]

private lemma chord_gap_le_min_halfGap {R : ℝ} (F : FiniteForestApprox R)
    (P : PlanarArcForest F.m F.r)
    (hMaxGap : ∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen)
    (hCompMatch : ∀ i : Fin F.r, ∃ (hkEq : P.k i = F.k i) (σ : Fin (F.k i) ≃ Fin (F.k i)),
      ∀ ℓ : Fin (F.k i),
        (if h : (Fin.cast hkEq.symm ℓ).val + 1 < P.k i
         then P.compGapLen i ⟨(Fin.cast hkEq.symm ℓ).val, Nat.lt_sub_of_add_lt h⟩
         else P.compRootGapLen i) = 2 * halfGap (F.terms i) (σ ℓ))
    (e : Fin (F.m - 1) ≃ (i : Fin F.r) × Fin (P.k i - 1))
    (heContain : ∀ j : Fin (F.m - 1),
      P.compGapLeft (e j).1 (e j).2 ≤ P.gapLeft j ∧ P.gapRight j ≤ P.compGapRight (e j).1 (e j).2)
    (hPk2 : ∀ i : Fin F.r, P.k i = 2) (j : Fin (F.m - 1)) :
    let i := (e j).1
    P.gapLen j / 2 ≤ min (halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩)
                         (halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩) := by
  intro i
  have hc := heContain j
  have h1 : P.gapLen j ≤ P.compGapLen i (e j).2 := by
    unfold PlanarArcForest.gapLen PlanarArcForest.compGapLen; linarith [hc.1, hc.2]
  have h2 : P.gapLen j ≤ P.compRootGapLen i := by
    have hOm := hMaxGap j
    have hRootGe : P.omittedGapLen ≤ P.compRootGapLen i := by
      unfold PlanarArcForest.omittedGapLen PlanarArcForest.compRootGapLen
      have h0 : P.arcL ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm⟩ ≤ P.term i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)⟩ := by
        have := P.term_in_arc i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)⟩
        have hle : P.arcL ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm⟩ ≤ P.arcL (P.term_owner i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)⟩) := by
          have hMono : StrictMono P.arcL := fun a b hab => by
            have hAux : ∀ d : ℕ, ∀ x : Fin F.m, (hx : x.val + d < F.m) →
                (0 < d) → P.arcL x < P.arcL ⟨x.val + d, hx⟩ := by
              intro d; induction d with
              | zero => intro _ _ h0; omega
              | succ d ih =>
                intro x hx _
                by_cases hd0 : d = 0
                · subst hd0; exact lt_of_le_of_lt (P.arc_le x) (P.arc_lt_next x hx)
                · exact lt_trans (ih x (by omega) (by omega))
                    (lt_of_le_of_lt (P.arc_le ⟨x.val + d, by omega⟩) (P.arc_lt_next ⟨x.val + d, by omega⟩ hx))
            have hlt : a.val < b.val := hab
            have := hAux (b.val - a.val) a (by have := b.isLt; omega) (by omega)
            rwa [show (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin F.m) = b from Fin.ext (by simp; omega)] at this
          exact hMono.monotone (Nat.zero_le _)
        linarith
      have hL : P.term i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩ ≤
          P.arcR ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩ := by
        have := P.term_in_arc i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩
        have hMonoR : StrictMono P.arcR := fun a b hab => by
          have hAux : ∀ d : ℕ, ∀ x : Fin F.m, (hx : x.val + d < F.m) →
              (0 < d) → P.arcR x < P.arcR ⟨x.val + d, hx⟩ := by
            intro d; induction d with
            | zero => intro _ _ h0; omega
            | succ d ih =>
              intro x hx _
              by_cases hd0 : d = 0
              · subst hd0; exact lt_of_lt_of_le (P.arc_lt_next x hx) (P.arc_le _)
              · exact lt_trans (ih x (by omega) (by omega))
                  (lt_of_lt_of_le (P.arc_lt_next ⟨x.val + d, by omega⟩ hx) (P.arc_le _))
          have hlt : a.val < b.val := hab
          have := hAux (b.val - a.val) a (by have := b.isLt; omega) (by omega)
          rwa [show (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin F.m) = b from Fin.ext (by simp; omega)] at this
        have hle := hMonoR.monotone
          (show P.term_owner i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩ ≤
            ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩ by
            change (P.term_owner i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩).val ≤ F.m - 1
            have := (P.term_owner i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩).isLt
            omega)
        linarith
      linarith
    linarith
  obtain ⟨hkEq, σ, hσ⟩ := hCompMatch i
  have h0 : P.compGapLen i (e j).2 = 2 * halfGap (F.terms i) (σ (Fin.cast hkEq ⟨0, by rw [hPk2 i]; norm_num⟩)) := by
    have hspec := hσ (Fin.cast hkEq ⟨0, by rw [hPk2 i]; norm_num⟩)
    have hlt : (Fin.cast hkEq.symm (Fin.cast hkEq (⟨0, by rw [hPk2 i]; norm_num⟩ : Fin (P.k i)))).val + 1 < P.k i := by
      simp [hPk2 i]
    simp only [hlt, ↓reduceDIte] at hspec
    have hlt2 : (e j).2.val < P.k (e j).1 - 1 := (e j).2.isLt
    have hk2i : P.k (e j).1 = 2 := hPk2 (e j).1
    have he2 : (e j).2 = ⟨0, by rw [hPk2 i]; norm_num⟩ := Fin.ext (by simp; omega)
    rw [he2]; convert hspec using 2
    exact Fin.ext (by simp)
  have h1' : P.compRootGapLen i = 2 * halfGap (F.terms i) (σ (Fin.cast hkEq ⟨1, by rw [hPk2 i]; norm_num⟩)) := by
    have hspec := hσ (Fin.cast hkEq ⟨1, by rw [hPk2 i]; norm_num⟩)
    have hnot : ¬((Fin.cast hkEq.symm (Fin.cast hkEq (⟨1, by rw [hPk2 i]; norm_num⟩ : Fin (P.k i)))).val + 1 < P.k i) := by
      simp [hPk2 i]
    simp only [hnot, ↓reduceDIte] at hspec
    exact hspec
  let a0 : Fin (F.k i) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩
  let a1 : Fin (F.k i) := ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩
  have hCov01 : ∀ x : Fin (F.k i), x = σ (Fin.cast hkEq ⟨0, by rw [hPk2 i]; norm_num⟩) ∨
      x = σ (Fin.cast hkEq ⟨1, by rw [hPk2 i]; norm_num⟩) := by
    intro x
    have hy := (Fin.cast hkEq.symm (σ.symm x)).isLt
    have hk2i := hPk2 i
    have : (Fin.cast hkEq.symm (σ.symm x)).val = 0 ∨ (Fin.cast hkEq.symm (σ.symm x)).val = 1 := by omega
    rcases this with h | h
    · left
      have hE : Fin.cast hkEq.symm (σ.symm x) = ⟨0, by rw [hk2i]; norm_num⟩ := Fin.ext h
      have hE2 := congrArg (fun u => σ (Fin.cast hkEq u)) hE
      simpa using hE2
    · right
      have hE : Fin.cast hkEq.symm (σ.symm x) = ⟨1, by rw [hk2i]; norm_num⟩ := Fin.ext h
      have hE2 := congrArg (fun u => σ (Fin.cast hkEq u)) hE
      simpa using hE2
  rw [le_min_iff]
  constructor
  · change P.gapLen j / 2 ≤ halfGap (F.terms i) a0
    rcases hCov01 a0 with h | h <;> rw [h] <;> linarith
  · change P.gapLen j / 2 ≤ halfGap (F.terms i) a1
    rcases hCov01 a1 with h | h <;> rw [h] <;> linarith

private lemma sum_gap_reach_split {m : ℕ} (hm : 3 ≤ m) (f g : Fin m → ℝ) :
    let j0 : Fin m := ⟨0, by omega⟩
    let jm : Fin m := ⟨m - 1, by omega⟩
    let sMidF : Finset (Fin m) := (Finset.univ.erase j0).erase jm
    (∑ j : Fin (m - 1),
      (f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ +
       g ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) =
    f j0 + g jm + ∑ j ∈ sMidF, (g j + f j) := by
  intro j0 jm sMidF
  have hj0NeM : j0 ≠ jm := fun h => by have := congrArg Fin.val h; simp [j0, jm] at this; omega
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (m - 1), f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩) =
      f j0 + ∑ j ∈ sMidF, f j := by
    have hEq : (∑ j : Fin (m - 1), f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩) =
        ∑ j ∈ Finset.univ.erase jm, f j := by
      refine Finset.sum_bij (fun j _ => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [jm] at this; have := j.isLt; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx
        have hne : x.val ≠ m - 1 := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
        exact ⟨⟨x.val, by have := x.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hEq, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM, Finset.mem_univ j0⟩)]
    congr 1; refine Finset.sum_congr (by ext x; simp [sMidF, Finset.mem_erase]; tauto) (fun _ _ => rfl)
  have h2 : (∑ j : Fin (m - 1), g ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) =
      g jm + ∑ j ∈ sMidF, g j := by
    have hEq : (∑ j : Fin (m - 1), g ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) =
        ∑ j ∈ Finset.univ.erase j0, g j := by
      refine Finset.sum_bij (fun j _ => ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      · intro x hx
        have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
        exact ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    rw [hEq, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM.symm, Finset.mem_univ jm⟩)]
  rw [h1, h2, Finset.sum_add_distrib]; ring

theorem thm_7_1_chord_only_proof
    (hL1 : Lane1Bundle) (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S)
    (x₀ : ℂ) (hx₀ : x₀ ∈ S) (hx₀_in : ‖x₀‖ < R - 1)
    (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < min (epsZero (R - 1 - ‖x₀‖) R)
                  ((R - 1 - ‖x₀‖) / (32 * Real.log (16 * Real.pi / ((R - 1 - ‖x₀‖) / (R - 1))))))
    (F : FiniteForestApprox R)
    (hLow : H1Real S ≤ F.totalLen) (hHigh : F.totalLen ≤ H1Real S + ε)
    (hChord : ∀ i : Fin F.r, F.k i = 2) :
    0 < etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ∧
    horseshoeLen R 1 + (R - 1) * etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤ F.totalLen := by
  have hρ : 0 < R - 1 := by linarith
  set d₀ : ℝ := R - 1 - ‖x₀‖
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith
  set δ : ℝ := d₀ / (R - 1)
  have hδ0 : 0 < δ := div_pos hd₀_pos hρ
  have hδ1 : δ ≤ 1 := (div_le_one hρ).2 (by dsimp only [d₀]; linarith [norm_nonneg x₀])
  obtain ⟨hψs0, hψsLt⟩ := psiStarChord_bounds hδ0 hδ1
  set ψs := psiStarChord δ
  have hψs_pi2 : ψs ≤ Real.pi / 2 := by linarith [pi_gt_31415926]
  have hθs0 : 0 < ψs / 2 := by linarith
  have hθs_pi2 : ψs / 2 ≤ Real.pi / 2 := by linarith
  have hEtaPos : 0 < etaChord δ := by
    unfold etaChord
    have h1 : 0 < (1 / 2 : ℝ) * Real.sin ψs := by
      have := Real.sin_pos_of_pos_of_lt_pi hψs0 (by linarith [Real.pi_pos]); linarith
    have h2 : 0 < etaMid (ψs / 2) := (hL1.lem_5_6 0 0 le_rfl (le_of_lt Real.pi_pos) le_rfl (le_of_lt Real.pi_pos)).2.2.2.1 (ψs / 2) hθs0 hθs_pi2 |>.1
    have h3 : 0 < etaEnd (ψs / 2) := (hL1.thm_5_3.2.2.1 (ψs / 2) hθs0 hθs_pi2).1
    exact lt_min (lt_min h1 (lt_min h2 h3)) (by norm_num)
  refine ⟨hEtaPos, ?_⟩
  -- Rule out Branch 1 of `hJor.annulus_forest_order` using `prop_2_1_outer_disk` + `ε < epsZero ≤ (R - 1) * G1 R`!
  have hNotB1 : F.totalLen < horseshoeLen R 1 + (R - 1) * G1 R := by
    have hP21 := prop_2_1_outer_disk_proof R hR S hS
    have hPosH : 0 ≤ horseshoeLen R 1 := by
      have hG := G1_pos hR
      have := horseshoeLen_add_G1 hR
      -- `horseshoeLen R 1 ≥ 0` since `H1Real S ≥ 0`? Even simpler, `H1Real S ≤ horseshoeLen R 1`:
      have h1 : 0 ≤ 2 * (Real.pi - alphaStar R 1) * (R - 1) := by
        unfold alphaStar; nlinarith [Real.arccos_le_pi ((R - 1) / R)]
      have h2 : 0 ≤ tStar R 1 := by
        unfold tStar
        have : (1 : ℝ) ≤ Real.sqrt (2 * R * 1 - 1 ^ 2) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
      unfold horseshoeLen; linarith
    have hH1S_le : H1Real S ≤ horseshoeLen R 1 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP21.2.1
      rwa [ENNReal.toReal_ofReal hPosH] at this
    have hEpsLe : ε < (R - 1) * G1 R := by
      have h1 : ε < epsZero d₀ R := lt_of_lt_of_le hε (min_le_left _ _)
      have h2 : epsZero d₀ R ≤ (R - 1) * etaTwoComp R (Real.arcsin (d₀ / (2 * (R - 1)))) := min_le_right _ _
      have h3 : etaTwoComp R (Real.arcsin (d₀ / (2 * (R - 1)))) ≤ G1 R :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hρ)
      linarith
    linarith
  rcases hJor.annulus_forest_order R F hR with hB1 | hB2
  · linarith
  · obtain ⟨P, perm, θm, θp, hMaxGap, hReachNN, hOmitSum, hGapSum, hCompMatch, hEnd0, hEndM, hMid⟩ := hB2
    -- Get the macroscopic chord `iStar` from `hCont.chord_only_macroscopic_floor`:
    obtain ⟨iStar, hiStarFloor⟩ := hCont.chord_only_macroscopic_floor R S x₀ ε hR hS hx₀ hx₀_in hε0 hε F hLow hHigh hChord
    -- Get the gap-assignment bijection `e` from `thm_6_5_forest_bijection_proof`:
    obtain ⟨e, heContain⟩ := (thm_6_5_forest_bijection_proof P).1
    -- For EVERY `i : Fin F.r`, `F.k i = 2` and `P.k i = 2`!
    have hPk2 : ∀ i : Fin F.r, P.k i = 2 := fun i => by
      obtain ⟨hkEq, _, _⟩ := hCompMatch i; rw [hkEq, hChord i]
    -- Every `F.tree i` has length `≥ 2 * Real.sin (min (halfGap 0) (halfGap 1))`, AND
    -- for `i = (e j).1`, `P.gapLen j / 2 ≤ min (halfGap (F.terms i) 0) (halfGap (F.terms i) 1)`!
    have hTreeSin : ∀ i : Fin F.r,
        2 * Real.sin (min (halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩)
                          (halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩)) ≤
          (F.tree i).length := by
      intro i
      have hdist := dist_le_length_of_tree (F.tree i)
        ⟨0, Nat.lt_add_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i))⟩
        ⟨1, Nat.lt_add_right _ (Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i))⟩
      have hpos0 := (F.tree i).pos_terminal ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩
      have hpos1 := (F.tree i).pos_terminal ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩
      rw [hpos0, hpos1, dist_unitPt_eq] at hdist
      have hk2 := hChord i
      set a0 := (F.terms i).angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩
      set a1 := (F.terms i).angle ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩
      have hg0 : halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩ = (a1 - a0) / 2 := by
        unfold halfGap; simp [show 0 + 1 < F.k i by omega, a0, a1]
      have hg1 : halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩ = (a0 + 2 * Real.pi - a1) / 2 := by
        unfold halfGap; simp [show ¬(1 + 1 < F.k i) by omega, a0, a1]
      have hpos0 := halfGap_pos (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩
      have hpos1 := halfGap_pos (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩
      have hSumPi : (a1 - a0) / 2 + (a0 + 2 * Real.pi - a1) / 2 = Real.pi := by ring
      have hEqSin : |Real.sin ((a0 - a1) / 2)| =
          Real.sin (min (halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩)
                        (halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩)) := by
        rw [hg0, hg1]
        rcases le_total ((a1 - a0) / 2) ((a0 + 2 * Real.pi - a1) / 2) with hle | hle
        · rw [min_eq_left hle, show (a0 - a1) / 2 = -((a1 - a0) / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
        · rw [min_eq_right hle, show (a0 - a1) / 2 = (a0 + 2 * Real.pi - a1) / 2 - Real.pi by ring,
            Real.sin_sub_pi, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
      linarith
    -- Match each `j : Fin (F.m - 1)` to its chord `i = (e j).1` with `P.gapLen j / 2 ≤ min(g0, g1)`:
    have hGapLeChord : ∀ j : Fin (F.m - 1),
        let i := (e j).1
        P.gapLen j / 2 ≤ min (halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩)
                             (halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩) :=
      fun j => chord_gap_le_min_halfGap F P hMaxGap hCompMatch e heContain hPk2 j
    -- Build the exact bijection `eChord : Fin (F.m - 1) ≃ Fin F.r` (`j ↦ (e j).1`)!
    let eChord : Fin (F.m - 1) ≃ Fin F.r :=
      { toFun := fun j => (e j).1
        invFun := fun i => e.symm ⟨i, ⟨0, by have := hPk2 i; omega⟩⟩
        left_inv := fun j => by
          have hEq : (⟨(e j).1, ⟨0, by have := hPk2 (e j).1; omega⟩⟩ : (i : Fin F.r) × Fin (P.k i - 1)) = e j := by
            refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            have hlt2 := (e j).2.isLt; have hk2e := hPk2 (e j).1; simp; omega
          change e.symm ⟨(e j).1, ⟨0, _⟩⟩ = j
          rw [hEq, e.symm_apply_apply]
        right_inv := fun i => by simp }
    -- Exact `2π` telescoping identity (from `thm_6_4_annulus_order_proof`):
    have h2pi : (∑ j : Fin F.m, (P.arcR j - P.arcL j)) +
        (θm ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩ +
         θp ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩) +
        (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi := by
      have hTele := sum_arcs_and_gaps_eq_two_pi P
      rw [← hOmitSum] at hTele
      exact hTele
    -- Assemble per-component lower bounds (`L_j - Δ_j` vs `LambdaLoose`):
    let j0 : Fin F.m := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩
    let jm : Fin F.m := ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩
    have hj0NeM : j0 ≠ jm := fun h => by have := congrArg Fin.val h; simp [j0, jm] at this; have := F.hm; omega
    -- End `j0`: `LambdaStar (θp j0) ≤ H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R`!
    have hEnd0_bd : LambdaStar (θp j0) ≤
        H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R := by
      have h1 := hL1.thm_5_2.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
        (by linarith [(hReachNN j0).1, P.arc_le j0]) (hReachNN j0).2
        (hGapSum ⟨0, by have := F.hm; omega⟩).1
      linarith
    have hEndM_bd : LambdaStar (θm jm) ≤
        H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm) - θp jm + halfG1 R := by
      have h1 := hL1.thm_5_2.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
        (by linarith [(hReachNN jm).2, P.arc_le jm]) (hReachNN jm).1
        (by have := (hGapSum ⟨F.m - 2, by have := F.hm; omega⟩).2.1
            have hEq : (⟨F.m - 2 + 1, by have := F.hm; omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; have := F.hm; omega)
            rwa [hEq] at this)
      linarith
    -- Helper: `LambdaLoose v ≤ LambdaStar v` for ALL `v ∈ [0, π]`!
    have hLooseLeStar : ∀ v : ℝ, 0 ≤ v → v ≤ Real.pi → LambdaLoose v ≤ LambdaStar v :=
      fun _ hv0 hvpi => LambdaLoose_le_LambdaStar hL1 hv0 hvpi
    -- Middle components `j ∈ sMidF := (Finset.univ.erase j0).erase jm`:
    let sMidF : Finset (Fin F.m) := (Finset.univ.erase j0).erase jm
    have hMid_le : ∀ j ∈ sMidF,
        LambdaLoose (θm j) + LambdaLoose (θp j) ≤ H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j) := by
      intro j hj
      have hneM : j ≠ jm := (Finset.mem_erase.1 hj).1
      have hne0 : j ≠ j0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      have hj0_lt : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have hjm_lt : j.val + 1 < F.m := by have := j.isLt; have : j.val ≠ F.m - 1 := fun h => hneM (Fin.ext h); omega
      have hθm_pi : θm j ≤ Real.pi := by
        have := (hGapSum ⟨j.val - 1, by omega⟩).2.1
        have hEq : (⟨j.val - 1 + 1, by omega⟩ : Fin F.m) = j := Fin.ext (by simp; omega)
        rwa [hEq] at this
      have hθp_pi : θp j ≤ Real.pi := (hGapSum ⟨j.val, by omega⟩).1
      have h56 := hL1.lem_5_6 (θm j) (θp j) (hReachNN j).1 hθm_pi (hReachNN j).2 hθp_pi
      rcases hMid j hj0_lt hjm_lt with ⟨hΔ0, hM⟩ | ⟨hΔpos, hP⟩
      · rw [hΔ0, sub_zero]; exact le_trans h56.1 hM
      · exact (h56.2.2.2.2 hJor (P.arcR j - P.arcL j) (H1Real (F.extComp (perm j)) / (R - 1)) hΔpos hP).1
    -- Define non-negative per-component excess `ηComp j` (`j : Fin F.m`) and per-gap excess `Ggap j`:
    let ηComp (j : Fin F.m) : ℝ :=
      if j = j0 then LambdaStar (θp j0) - LambdaLoose (θp j0)
      else if j = jm then LambdaStar (θm jm) - LambdaLoose (θm jm)
      else (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) - (LambdaLoose (θm j) + LambdaLoose (θp j))
    have hηComp_nn : ∀ j : Fin F.m, 0 ≤ ηComp j := by
      intro j; dsimp only [ηComp]; split_ifs with h1 h2
      · exact sub_nonneg.2 (hLooseLeStar _ (hReachNN j0).2 (hGapSum ⟨0, by have := F.hm; omega⟩).1)
      · exact sub_nonneg.2 (hLooseLeStar _ (hReachNN jm).1 (by
          have := (hGapSum ⟨F.m - 2, by have := F.hm; omega⟩).2.1
          have hEq : (⟨F.m - 2 + 1, by have := F.hm; omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; have := F.hm; omega)
          rwa [hEq] at this))
      · have hjM : j ∈ sMidF := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ j⟩⟩
        linarith [hMid_le j hjM]
    -- Global telescoping identity for `F.totalLen / (R - 1) - (2π - G1 R)`:
    have hSumExt : (∑ j : Fin F.m, H1Real (F.extComp (perm j)) / (R - 1)) =
        (∑ j : Fin F.m, H1Real (F.extComp j)) / (R - 1) := by
      rw [← Finset.sum_div, Equiv.sum_comp perm (fun j => H1Real (F.extComp j))]
    have hSumGapReach : (∑ j : Fin (F.m - 1),
        (LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
         LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) =
        LambdaLoose (θp j0) + LambdaLoose (θm jm) +
        ∑ j ∈ sMidF, (LambdaLoose (θm j) + LambdaLoose (θp j)) :=
      sum_gap_reach_split F.hm (fun j => LambdaLoose (θp j)) (fun j => LambdaLoose (θm j))
    have hGlobal : (∑ j : Fin (F.m - 1), ((F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2))) +
        (∑ j : Fin (F.m - 1),
          (2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
           LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
           LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) +
        (∑ j : Fin F.m, ηComp j) ≤
        F.totalLen / (R - 1) - (2 * Real.pi - G1 R) := by
      have hTreeSum : (∑ j : Fin (F.m - 1), (F.tree (eChord j)).length) = ∑ i : Fin F.r, (F.tree i).length :=
        Equiv.sum_comp eChord (fun i => (F.tree i).length)
      have hEtaSum : (∑ j : Fin F.m, ηComp j) =
          (LambdaStar (θp j0) - LambdaLoose (θp j0)) +
          (LambdaStar (θm jm) - LambdaLoose (θm jm)) +
          ∑ j ∈ sMidF, ((H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) -
            (LambdaLoose (θm j) + LambdaLoose (θp j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM.symm, Finset.mem_univ jm⟩)]
        simp only [ηComp, ↓reduceIte, hj0NeM.symm]
        have hMidEq : ∑ j ∈ sMidF, ηComp j = ∑ j ∈ sMidF,
            ((H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) -
              (LambdaLoose (θm j) + LambdaLoose (θp j))) :=
          Finset.sum_congr rfl (fun j hj => by
            have h1 : j ≠ jm := (Finset.mem_erase.1 hj).1
            have h2 : j ≠ j0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            simp [ηComp, h1, h2])
        rw [← hMidEq]; ring
      have hExtSplit : (∑ j : Fin F.m, (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j))) =
          (H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0)) +
          (H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm)) +
          ∑ j ∈ sMidF, (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM.symm, Finset.mem_univ jm⟩)]
        ring
      have hTotalDiv : F.totalLen / (R - 1) =
          (∑ j : Fin F.m, H1Real (F.extComp j)) / (R - 1) + ∑ i : Fin F.r, (F.tree i).length := by
        rw [F.totalLen_eq, add_div, mul_div_cancel_left₀ _ (ne_of_gt hρ)]
      rw [hTotalDiv, ← hSumExt, ← hTreeSum, hEtaSum]
      have hS1 : (∑ j : Fin (F.m - 1), ((F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2))) =
          (∑ j : Fin (F.m - 1), (F.tree (eChord j)).length) - ∑ j : Fin (F.m - 1), 2 * Real.sin (P.gapLen j / 2) :=
        Finset.sum_sub_distrib _ _
      have hS2 : (∑ j : Fin (F.m - 1),
          (2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
           LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
           LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) =
          (∑ j : Fin (F.m - 1), 2 * Real.sin (P.gapLen j / 2)) - (∑ j : Fin (F.m - 1), P.gapLen j) +
          (∑ j : Fin (F.m - 1),
            (LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
             LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      have hS3 : (∑ j ∈ sMidF, ((H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) -
            (LambdaLoose (θm j) + LambdaLoose (θp j)))) =
          (∑ j ∈ sMidF, (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j))) -
          ∑ j ∈ sMidF, (LambdaLoose (θm j) + LambdaLoose (θp j)) :=
        Finset.sum_sub_distrib _ _
      rw [hS1, hS2, hSumGapReach, hS3]
      rw [Finset.sum_sub_distrib] at hExtSplit
      unfold G1; linarith [hEnd0_bd, hEndM_bd, h2pi]
    -- Every term in all 3 sums is `≥ 0`!
    have hTerm1_nn : ∀ j : Fin (F.m - 1), 0 ≤ (F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2) := by
      intro j
      have h1 := hTreeSin (eChord j)
      have h2 := hGapLeChord j
      have hMinLe : min (halfGap (F.terms (eChord j)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk (eChord j))⟩)
                        (halfGap (F.terms (eChord j)) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk (eChord j))⟩) ≤ Real.pi / 2 := by
        have hSum := sum_halfGap_eq_pi (F.terms (eChord j))
        have hk2 := hChord (eChord j)
        have hPair : ({⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk (eChord j))⟩,
            ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk (eChord j))⟩} : Finset (Fin (F.k (eChord j)))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hS := Finset.sum_le_sum_of_subset_of_nonneg hPair (fun t _ _ => le_of_lt (halfGap_pos (F.terms (eChord j)) t))
        rw [hSum, Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp at this)] at hS
        have := min_le_left (halfGap (F.terms (eChord j)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk (eChord j))⟩)
          (halfGap (F.terms (eChord j)) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk (eChord j))⟩)
        have := min_le_right (halfGap (F.terms (eChord j)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk (eChord j))⟩)
          (halfGap (F.terms (eChord j)) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk (eChord j))⟩)
        linarith
      have hGapPos : 0 < P.gapLen j := by
        unfold PlanarArcForest.gapLen PlanarArcForest.gapLeft PlanarArcForest.gapRight
        have := P.arc_lt_next ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩ (Nat.add_lt_of_lt_sub j.isLt)
        linarith
      have hSinLe := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hMinLe h2
      linarith
    have hTerm2_nn : ∀ j : Fin (F.m - 1),
        0 ≤ 2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
          LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
          LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) := by
      intro j
      have hg := hGapSum j
      have hLePi : θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩ +
          θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≤ Real.pi := by
        rw [hg.2.2]; exact planarArcForest_gapLen_le_pi P hMaxGap j
      rw [← hg.2.2]
      exact (Ggap_nonneg_and_large (hReachNN _).2 (hReachNN _).1 hLePi).1
    -- Now prove `etaChord δ ≤ LHS` of `hGlobal` via Cases A and B!
    have hExcess : etaChord δ ≤
        (∑ j : Fin (F.m - 1), ((F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2))) +
        (∑ j : Fin (F.m - 1),
          (2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
           LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
           LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) +
        (∑ j : Fin F.m, ηComp j) := by
      have hS1_nn : 0 ≤ ∑ j : Fin (F.m - 1), ((F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2)) :=
        Finset.sum_nonneg (fun j _ => hTerm1_nn j)
      have hS2_nn : 0 ≤ ∑ j : Fin (F.m - 1),
          (2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
           LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
           LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) :=
        Finset.sum_nonneg (fun j _ => hTerm2_nn j)
      have hS3_nn : 0 ≤ ∑ j : Fin F.m, ηComp j := Finset.sum_nonneg (fun j _ => hηComp_nn j)
      let jStar : Fin (F.m - 1) := eChord.symm iStar
      by_cases hCaseA : P.gapLen jStar ≤ ψs
      · -- **Case A (`P.gapLen jStar ≤ ψs`):** chord slack `≥ (1/2) sin ψs ≥ etaChord δ`!
        have hSingle := Finset.single_le_sum (fun j _ => hTerm1_nn j) (Finset.mem_univ jStar)
        have heqI : eChord jStar = iStar := eChord.apply_symm_apply iStar
        rw [heqI] at hSingle
        have h1 := hTreeSin iStar
        have hMinLe : min (halfGap (F.terms iStar) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩)
                          (halfGap (F.terms iStar) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩) ≤ Real.pi / 2 := by
          have hSum := sum_halfGap_eq_pi (F.terms iStar)
          have hPair : ({⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩,
              ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩} : Finset (Fin (F.k iStar))) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hS := Finset.sum_le_sum_of_subset_of_nonneg hPair (fun t _ _ => le_of_lt (halfGap_pos (F.terms iStar) t))
          rw [hSum, Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp at this)] at hS
          have := min_le_left (halfGap (F.terms iStar) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩)
            (halfGap (F.terms iStar) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩)
          have := min_le_right (halfGap (F.terms iStar) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩)
            (halfGap (F.terms iStar) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩)
          linarith
        have hSinGe : Real.sin ψs ≤ Real.sin (min (halfGap (F.terms iStar) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩)
            (halfGap (F.terms iStar) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hMinLe hiStarFloor
        have hSinHalf : Real.sin (P.gapLen jStar / 2) ≤ Real.sin (ψs / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by
            unfold PlanarArcForest.gapLen PlanarArcForest.gapLeft PlanarArcForest.gapRight
            have := P.arc_lt_next ⟨jStar.val, Nat.lt_of_lt_of_le jStar.isLt (Nat.sub_le F.m 1)⟩ (Nat.add_lt_of_lt_sub jStar.isLt)
            linarith [Real.pi_pos]) (by linarith) (by linarith)
        -- `2 sin ψs - 2 sin (ψs / 2) = 2 sin(ψs / 2) * (2 cos(ψs / 2) - 1) ≥ (1/2) sin ψs` (since `ψs < 1/64`, `cos(ψs/2) > 3/4`!)
        have hCosGt : (3 / 4 : ℝ) < Real.cos (ψs / 2) := by
          have hc := cos_ge_deg2 (x := ψs / 2) (by linarith); nlinarith
        have h2sin : Real.sin ψs = 2 * Real.sin (ψs / 2) * Real.cos (ψs / 2) := by
          have := Real.sin_two_mul (ψs / 2); rwa [show 2 * (ψs / 2) = ψs by ring] at this
        have hsin_h_pos : 0 < Real.sin (ψs / 2) := Real.sin_pos_of_pos_of_lt_pi hθs0 (by linarith [Real.pi_pos])
        have hSlack : (1 / 2 : ℝ) * Real.sin ψs ≤ 2 * Real.sin ψs - 2 * Real.sin (ψs / 2) := by
          have hmul := mul_lt_mul_of_pos_left hCosGt hsin_h_pos
          rw [h2sin]; linarith
        have hEtaLe : etaChord δ ≤ (1 / 2 : ℝ) * Real.sin ψs := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      · -- **Case B (`ψs < P.gapLen jStar`):** maximize `max(θp jL, θm jR)` across ALL `j : Fin (F.m - 1)`!
        push Not at hCaseA
        let reachMax (j : Fin (F.m - 1)) : ℝ :=
          max (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩)
              (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)
        obtain ⟨jMax, _, hjMaxGe⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (F.m - 1))) reachMax
          ⟨jStar, Finset.mem_univ _⟩
        set Vmax := reachMax jMax
        have hVmax_gt : ψs / 2 < Vmax := by
          have h1 := hjMaxGe jStar (Finset.mem_univ _)
          have hg := (hGapSum jStar).2.2
          have : P.gapLen jStar / 2 ≤ reachMax jStar := by
            dsimp only [reachMax]; rw [← hg]
            have := le_max_left (θp ⟨jStar.val, Nat.lt_of_lt_of_le jStar.isLt (Nat.sub_le F.m 1)⟩)
                                (θm ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩)
            have := le_max_right (θp ⟨jStar.val, Nat.lt_of_lt_of_le jStar.isLt (Nat.sub_le F.m 1)⟩)
                                 (θm ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩)
            linarith
          linarith
        by_cases hVbig : 22 / 10 ≤ Vmax
        · -- Subcases B(i) & B(ii): `Ggap` at `jMax` is `≥ 341 / 1000 ≥ etaChord δ`!
          have hSingle := Finset.single_le_sum (fun j _ => hTerm2_nn j) (Finset.mem_univ jMax)
          have hg := hGapSum jMax
          have hLePi : θp ⟨jMax.val, Nat.lt_of_lt_of_le jMax.isLt (Nat.sub_le F.m 1)⟩ +
              θm ⟨jMax.val + 1, Nat.add_lt_of_lt_sub jMax.isLt⟩ ≤ Real.pi := by
            rw [hg.2.2]; exact planarArcForest_gapLen_le_pi P hMaxGap jMax
          have hG341 := (Ggap_nonneg_and_large (hReachNN _).2 (hReachNN _).1 hLePi).2 hVbig
          rw [hg.2.2] at hG341
          have hEtaLe : etaChord δ ≤ 341 / 1000 := min_le_right _ _
          linarith
        · -- Subcase B(iii): `ψs / 2 < Vmax < 22 / 10`, so EVERY non-omitted reach is `≤ 22 / 10`!
          push Not at hVbig
          have hAllLe : ∀ j : Fin (F.m - 1),
              θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩ ≤ 22 / 10 ∧
              θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≤ 22 / 10 := fun j => by
            have := hjMaxGe j (Finset.mem_univ _)
            exact ⟨le_trans (le_max_left _ _) (le_trans this (le_of_lt hVbig)),
                   le_trans (le_max_right _ _) (le_trans this (le_of_lt hVbig))⟩
          -- Helper: end-component excess `LambdaStar v - LambdaLoose v ≥ etaEnd (ψs / 2)` for `ψs / 2 < v ≤ 22 / 10`!
          have hEndExcess : ∀ v : ℝ, ψs / 2 < v → v ≤ 22 / 10 → etaEnd (ψs / 2) ≤ LambdaStar v - LambdaLoose v :=
            fun _ hvGt hvLe => end_excess_ge_etaEnd hL1 hθs0 hθs_pi2 hvGt hvLe
          -- Helper: middle-component excess `ηComp j ≥ etaMid (ψs / 2)` when `j ∈ sMidF` and `ψs / 2 < max (θm j) (θp j)`!
          have hMidExcess : ∀ j ∈ sMidF, ψs / 2 < max (θm j) (θp j) → etaMid (ψs / 2) ≤ ηComp j := by
            intro j hj hmaxGt
            have hneM : j ≠ jm := (Finset.mem_erase.1 hj).1
            have hne0 : j ≠ j0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            have hj0_lt : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
            have hjm_lt : j.val + 1 < F.m := by have := j.isLt; have : j.val ≠ F.m - 1 := fun h => hneM (Fin.ext h); omega
            have hθm_le : θm j ≤ 22 / 10 := by
              have := (hAllLe ⟨j.val - 1, by omega⟩).2
              have hEq : (⟨j.val - 1 + 1, by omega⟩ : Fin F.m) = j := Fin.ext (by simp; omega)
              rwa [hEq] at this
            have hθp_le : θp j ≤ 22 / 10 := (hAllLe ⟨j.val, by omega⟩).1
            have hmaxLe : max (θm j) (θp j) ≤ 22 / 10 := max_le hθm_le hθp_le
            have h56 := hL1.lem_5_6 (θm j) (θp j) (hReachNN j).1 (by linarith [pi_gt_31415926])
              (hReachNN j).2 (by linarith [pi_gt_31415926])
            simp only [ηComp, hne0, hneM, ↓reduceIte]
            rcases hMid j hj0_lt hjm_lt with ⟨hΔ0, hM⟩ | ⟨hΔpos, hP⟩
            · rw [hΔ0, sub_zero]
              have h1 := ((h56.2.2.2.1 (ψs / 2) hθs0 hθs_pi2).2 (le_of_lt hmaxGt) hmaxLe).1
              linarith
            · have h1 := (h56.2.2.2.2 hJor (P.arcR j - P.arcL j) (H1Real (F.extComp (perm j)) / (R - 1)) hΔpos hP).2
                (ψs / 2) hθs0 hθs_pi2 (le_of_lt hmaxGt) hmaxLe
              linarith
          -- Check which side of `jMax` attains `Vmax`:
          have hEtaMid : etaChord δ ≤ etaMid (ψs / 2) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hEtaEnd : etaChord δ ≤ etaEnd (ψs / 2) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          rcases le_total (θp ⟨jMax.val, Nat.lt_of_lt_of_le jMax.isLt (Nat.sub_le F.m 1)⟩)
                          (θm ⟨jMax.val + 1, Nat.add_lt_of_lt_sub jMax.isLt⟩) with hle | hle
          · -- Right endpoint `jR := jMax + 1` has `θm jR = Vmax > ψs / 2`:
            let jR : Fin F.m := ⟨jMax.val + 1, Nat.add_lt_of_lt_sub jMax.isLt⟩
            have hVeq : θm jR = Vmax := by dsimp only [Vmax, reachMax, jR]; exact (max_eq_right hle).symm
            have hSingle := Finset.single_le_sum (fun j _ => hηComp_nn j) (Finset.mem_univ jR)
            by_cases hRm : jR = jm
            · rw [hRm] at hSingle hVeq
              have hE := hEndExcess (θm jm) (by linarith) (by linarith)
              simp only [ηComp, hj0NeM.symm, ↓reduceIte] at hSingle
              linarith
            · have hRne0 : jR ≠ j0 := fun h => by have := congrArg Fin.val h; simp [jR, j0] at this
              have hRMid : jR ∈ sMidF := Finset.mem_erase.2 ⟨hRm, Finset.mem_erase.2 ⟨hRne0, Finset.mem_univ _⟩⟩
              have hM := hMidExcess jR hRMid (lt_of_lt_of_le (by linarith) (le_max_left _ _))
              linarith
          · -- Left endpoint `jL := jMax` has `θp jL = Vmax > ψs / 2`:
            let jL : Fin F.m := ⟨jMax.val, Nat.lt_of_lt_of_le jMax.isLt (Nat.sub_le F.m 1)⟩
            have hVeq : θp jL = Vmax := by dsimp only [Vmax, reachMax, jL]; exact (max_eq_left hle).symm
            have hSingle := Finset.single_le_sum (fun j _ => hηComp_nn j) (Finset.mem_univ jL)
            by_cases hL0 : jL = j0
            · rw [hL0] at hSingle hVeq
              have hE := hEndExcess (θp j0) (by linarith) (by linarith)
              simp only [ηComp, ↓reduceIte] at hSingle
              linarith
            · have hLneM : jL ≠ jm := fun h => by have := congrArg Fin.val h; simp [jL, jm] at this; have := jMax.isLt; omega
              have hLMid : jL ∈ sMidF := Finset.mem_erase.2 ⟨hLneM, Finset.mem_erase.2 ⟨hL0, Finset.mem_univ _⟩⟩
              have hM := hMidExcess jL hLMid (lt_of_lt_of_le (by linarith) (le_max_right _ _))
              linarith
    have hHLen := horseshoeLen_add_G1 hR
    have hMul := mul_le_mul_of_nonneg_left (le_trans hExcess hGlobal) (le_of_lt hρ)
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hρ)] at hMul
    linarith

/-! ### Theorem 8.2: No Interior Penetration and Normalized Main Theorem (`R > 1`) -/

private lemma horseshoeLen_nonneg {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    0 ≤ horseshoeLen R r := by
  unfold horseshoeLen alphaStar tStar
  have h1 : 0 ≤ 2 * (Real.pi - Real.arccos ((R - r) / R)) * (R - r) := by
    have := Real.arccos_le_pi ((R - r) / R); nlinarith
  have h2 : r ≤ Real.sqrt (2 * R * r - r ^ 2) := by
    rw [Real.le_sqrt (le_of_lt hr) (by nlinarith)]; nlinarith
  linarith

theorem thm_8_2_completion_proof
    (hL1 : Lane1Bundle) (hThm81 : Thm81Type)
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    Disjoint S (openDisk (R - 1)) ∧
    (∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) ∧
    H1Real S = horseshoeLen R 1 := by
  have hρ : 0 < R - 1 := by linarith
  have hP21 := prop_2_1_outer_disk_proof R hR S hS
  have hH1S_le : H1Real S ≤ horseshoeLen R 1 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP21.2.1
    rwa [ENNReal.toReal_ofReal (horseshoeLen_nonneg one_pos hR)] at h
  -- Step 1: Prove `Disjoint S (openDisk (R - 1))` by contradiction.
  have hDisj : Disjoint S (openDisk (R - 1)) := by
    rw [Set.disjoint_left]
    intro x₀ hx₀ hx₀_open
    have hx₀_in : ‖x₀‖ < R - 1 := by simpa [openDisk, Metric.mem_ball, dist_zero_right] using hx₀_open
    set d₀ : ℝ := R - 1 - ‖x₀‖
    have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith
    set δ : ℝ := d₀ / (R - 1)
    have hδ0 : 0 < δ := div_pos hd₀_pos hρ
    have hδ1 : δ ≤ 1 := (div_le_one hρ).2 (by dsimp only [d₀]; linarith [norm_nonneg x₀])
    -- Positivity of `epsZero d₀ R`:
    have hEps0Pos : 0 < epsZero d₀ R := by
      unfold epsZero
      have harg0 : 0 < d₀ / (2 * (R - 1)) := div_pos hd₀_pos (by linarith)
      have harg1 : d₀ / (2 * (R - 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        dsimp only [d₀]; linarith [norm_nonneg x₀]
      set ψmin := Real.arcsin (d₀ / (2 * (R - 1)))
      have hψ0 : 0 < ψmin := by
        have := Real.arcsin_lt_arcsin (by norm_num) harg0 (by linarith)
        simpa [ψmin, Real.arcsin_zero] using this
      have hψpi2 : ψmin ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hEta2Pos : 0 < etaTwoComp R ψmin := by
        unfold etaTwoComp
        have h1 : 0 < G1 R := G1_pos hR
        have h2 : 0 < 2 * Real.sin ψmin := by
          have := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos]); linarith
        have h3 : 0 < etaEnd ψmin := (hL1.thm_5_3.2.2.1 ψmin hψ0 hψpi2).1
        exact lt_min (lt_min h1 h2) (lt_min h3 (by norm_num))
      exact lt_min (by linarith) (mul_pos hρ hEta2Pos)
    -- Positivity of the chord-only ε bound and `etaChord δ`:
    obtain ⟨hψs0, hψsLt⟩ := psiStarChord_bounds hδ0 hδ1
    set ψs := psiStarChord δ
    have hLogPos : 0 < Real.log (16 * Real.pi / δ) := by
      have hArg : 1 < 16 * Real.pi / δ := by
        rw [one_lt_div hδ0]; linarith [pi_gt_31415926]
      exact Real.log_pos hArg
    have hLogBoundPos : 0 < d₀ / (32 * Real.log (16 * Real.pi / δ)) :=
      div_pos hd₀_pos (by positivity)
    have hEtaChordPos : 0 < etaChord δ := by
      unfold etaChord
      have h1 : 0 < (1 / 2 : ℝ) * Real.sin ψs := by
        have := Real.sin_pos_of_pos_of_lt_pi hψs0 (by linarith [pi_gt_31415926]); linarith
      have h2 : 0 < etaMid (ψs / 2) :=
        (hL1.lem_5_6 0 0 le_rfl (le_of_lt Real.pi_pos) le_rfl (le_of_lt Real.pi_pos)).2.2.2.1
          (ψs / 2) (by linarith) (by linarith [pi_gt_31415926]) |>.1
      have h3 : 0 < etaEnd (ψs / 2) :=
        (hL1.thm_5_3.2.2.1 (ψs / 2) (by linarith) (by linarith [pi_gt_31415926])).1
      exact lt_min (lt_min h1 (lt_min h2 h3)) (by norm_num)
    set η : ℝ := min (etaChord δ) (2 / 10000 : ℝ)
    have hηPos : 0 < η := lt_min hEtaChordPos (by norm_num)
    set ε : ℝ := (1 / 2 : ℝ) * min (min (epsZero d₀ R) (d₀ / (32 * Real.log (16 * Real.pi / δ))))
                                   ((R - 1) * η)
    have hε0 : 0 < ε := by
      dsimp only [ε]
      exact mul_pos (by norm_num) (lt_min (lt_min hEps0Pos hLogBoundPos) (mul_pos hρ hηPos))
    have hε_min : ε < min (min (epsZero d₀ R) (d₀ / (32 * Real.log (16 * Real.pi / δ)))) ((R - 1) * η) := by
      dsimp only [ε]; linarith [lt_min (lt_min hEps0Pos hLogBoundPos) (mul_pos hρ hηPos)]
    have hε_71 : ε < min (epsZero d₀ R) (d₀ / (32 * Real.log (16 * Real.pi / δ))) :=
      lt_of_lt_of_le hε_min (min_le_left _ _)
    have hε_eps0 : ε < epsZero d₀ R := lt_of_lt_of_le hε_71 (min_le_left _ _)
    have hε_η : ε < (R - 1) * η := lt_of_lt_of_le hε_min (min_le_right _ _)
    -- Form the finite-forest approximant `F` via Theorem 6.3:
    obtain ⟨_, F, hLow, hHigh⟩ :=
      thm_6_3_forest_reduction_proof hL1 hMDM R hR S hS x₀ hx₀ hx₀_in ε hε0 hε_eps0
    by_cases hChord : ∀ i : Fin F.r, F.k i = 2
    · -- Case A: Chord-only forest (eliminated by Theorem 7.1):
      have h71 := (thm_7_1_chord_only_proof hL1 hCont hJor R hR S hS x₀ hx₀ hx₀_in ε hε0 hε_71
        F hLow hHigh hChord).2
      have hηLe : η ≤ etaChord δ := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hηLe (le_of_lt hρ)
      linarith
    · -- Case B: At least one genuine full Steiner component `iStar` with `3 ≤ F.k iStar`:
      push Not at hChord
      obtain ⟨iStar, hiStarNe2⟩ := hChord
      have hiStar3 : 3 ≤ F.k iStar := by have := F.hk iStar; omega
      -- Rule out Branch 1 of `annulus_forest_order`:
      have hNotB1 : F.totalLen < horseshoeLen R 1 + (R - 1) * G1 R := by
        have h2 : epsZero d₀ R ≤ (R - 1) * etaTwoComp R (Real.arcsin (d₀ / (2 * (R - 1)))) := min_le_right _ _
        have h3 : etaTwoComp R (Real.arcsin (d₀ / (2 * (R - 1)))) ≤ G1 R :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hρ)
        linarith
      rcases hJor.annulus_forest_order R F hR with hB1 | hB2
      · linarith
      · obtain ⟨P, perm, θm, θp, hMaxGap, hReachNN, hOmitSum, hGapSum, hCompMatch, hEnd0, hEndM, hMid⟩ := hB2
        let j0 : Fin F.m := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩
        let jm : Fin F.m := ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩
        have hj0NeM : j0 ≠ jm := fun h => by
          have := congrArg Fin.val h; simp [j0, jm] at this; have := F.hm; omega
        let sMidF : Finset (Fin F.m) := (Finset.univ.erase j0).erase jm
        have hPartition : (∑ j : Fin F.m, (P.arcR j - P.arcL j)) + (θm j0 + θp jm) +
            (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi := by
          have h := sum_arcs_and_gaps_eq_two_pi P; linarith
        -- Bound `θp j0, θm jm ≤ π`:
        have hθp0_le : θp j0 ≤ Real.pi := by
          have := (hGapSum ⟨0, by have := F.hm; omega⟩).1; exact this
        have hθmm_le : θm jm ≤ Real.pi := by
          have h := (hGapSum ⟨F.m - 2, by have := F.hm; omega⟩).2.1
          have hEq : (⟨F.m - 2 + 1, by have := F.hm; omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; have := F.hm; omega)
          rwa [hEq] at h
        -- End components: `H1(C_0)/ρ - Δ_0 - θm_0 + halfG1 R > c064 (θp j0) - 389/10000` and same for `jm`:
        have hEnd0_gt : c064 (θp j0) - (389 / 10000 : ℝ) <
            H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R := by
          have hΔ0 : 0 ≤ P.arcR j0 - P.arcL j0 := sub_nonneg.2 (P.arc_le j0)
          have h52 := hL1.thm_5_2.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
            (add_nonneg (hReachNN j0).1 hΔ0) (hReachNN j0).2 hθp0_le
          have h53 := (hL1.thm_5_3.2.2.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
            (add_nonneg (hReachNN j0).1 hΔ0) (hReachNN j0).2 hθp0_le).2.2
          have hmax : c064 (θp j0) - LambdaStar (θp j0) ≤ max 0 (c064 (θp j0) - LambdaStar (θp j0)) := le_max_right _ _
          linarith
        have hEndM_gt : c064 (θm jm) - (389 / 10000 : ℝ) <
            H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm) - θp jm + halfG1 R := by
          have hΔm : 0 ≤ P.arcR jm - P.arcL jm := sub_nonneg.2 (P.arc_le jm)
          have h52 := hL1.thm_5_2.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
            (add_nonneg (hReachNN jm).2 hΔm) (hReachNN jm).1 hθmm_le
          have h53 := (hL1.thm_5_3.2.2.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
            (add_nonneg (hReachNN jm).2 hΔm) (hReachNN jm).1 hθmm_le).2.2
          have hmax : c064 (θm jm) - LambdaStar (θm jm) ≤ max 0 (c064 (θm jm) - LambdaStar (θm jm)) := le_max_right _ _
          linarith
        -- Middle components: `c064 (θm j) + c064 (θp j) ≤ H1(C_j)/ρ - Δ_j`:
        have hMid_ge : ∀ j ∈ sMidF,
            c064 (θm j) + c064 (θp j) ≤ H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j) := by
          intro j hj
          have hneM : j ≠ jm := (Finset.mem_erase.1 hj).1
          have hne0 : j ≠ j0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
          have hj0_lt : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
          have hjm_lt : j.val + 1 < F.m := by
            have := j.isLt; have : j.val ≠ F.m - 1 := fun h => hneM (Fin.ext h); omega
          have hθm_pi : θm j ≤ Real.pi := by
            have h := (hGapSum ⟨j.val - 1, by omega⟩).2.1
            have hEq : (⟨j.val - 1 + 1, by omega⟩ : Fin F.m) = j := Fin.ext (by simp; omega)
            rwa [hEq] at h
          have hθp_pi : θp j ≤ Real.pi := (hGapSum ⟨j.val, by omega⟩).1
          rcases hMid j hj0_lt hjm_lt with ⟨hΔ0, hM⟩ | ⟨hΔpos, hP⟩
          · rw [hΔ0, sub_zero]
            exact le_trans (hL1.thm_5_4 (θm j) (θp j) (hReachNN j).1 (hReachNN j).2) hM
          · exact (hL1.thm_5_5 (P.arcR j - P.arcL j) (θm j) (θp j) hΔpos
              (hReachNN j).1 hθm_pi (hReachNN j).2 hθp_pi).2.2 hJor _ hP
        -- Sum over all `j : Fin F.m`:
        have hSumC064 : c064 (θp j0) + c064 (θm jm) + ∑ j ∈ sMidF, (c064 (θm j) + c064 (θp j)) =
            ∑ j : Fin (F.m - 1), (c064 (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
                                  c064 (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) := by
          have hL : ∑ j : Fin (F.m - 1), c064 (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) =
              c064 (θp j0) + ∑ j ∈ sMidF, c064 (θp j) := by
            have h1 : (∑ j : Fin (F.m - 1), c064 (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩)) =
                ∑ j ∈ Finset.univ.erase jm, c064 (θp j) := by
              refine Finset.sum_nbij (fun j => (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩ : Fin F.m))
                ?_ ?_ ?_ (fun _ _ => rfl)
              · intro j _; exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [jm] at this; omega, Finset.mem_univ _⟩
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj
                have hne : j ≠ jm := (Finset.mem_erase.1 hj).1
                have hlt : j.val < F.m - 1 := by have := j.isLt; have : j.val ≠ F.m - 1 := fun h => hne (Fin.ext h); omega
                exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM, Finset.mem_univ j0⟩)]
            congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext x; simp only [sMidF, Finset.mem_erase]; tauto
          have hR' : ∑ j : Fin (F.m - 1), c064 (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) =
              c064 (θm jm) + ∑ j ∈ sMidF, c064 (θm j) := by
            have h1 : (∑ j : Fin (F.m - 1), c064 (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) =
                ∑ j ∈ Finset.univ.erase j0, c064 (θm j) := by
              refine Finset.sum_nbij (fun j => (⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin F.m))
                ?_ ?_ ?_ (fun _ _ => rfl)
              · intro j _; exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this, Finset.mem_univ _⟩
              · intro a _ b _ h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
              · intro j hj
                have hne : j ≠ j0 := (Finset.mem_erase.1 hj).1
                have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
                exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
            rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM.symm, Finset.mem_univ jm⟩)]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hL, hR']; ring
        have hSumExt : (∑ j : Fin F.m, (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j))) =
            (H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0)) +
            (H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm)) +
            ∑ j ∈ sMidF, (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0NeM.symm, Finset.mem_univ jm⟩)]
          ring
        have hMidSum := Finset.sum_le_sum hMid_ge
        have hPermSum : ∑ j : Fin F.m, H1Real (F.extComp (perm j)) = ∑ j : Fin F.m, H1Real (F.extComp j) :=
          Equiv.sum_comp perm (fun j => H1Real (F.extComp j))
        -- Gap potential bound: `P.gapLen j - (c064 θp + c064 θm) ≤ Phi064 (P.gapLen j / 2)`:
        have hGapPhi : ∑ j : Fin (F.m - 1), (P.gapLen j -
            (c064 (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
             c064 (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩))) ≤
            ∑ j : Fin (F.m - 1), Phi064 (P.gapLen j / 2) := by
          apply Finset.sum_le_sum; intro j _
          have hg := hGapSum j
          set u := θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩
          set v := θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
          have hu0 : 0 ≤ u := (hReachNN _).2
          have hv0 : 0 ≤ v := (hReachNN _).1
          have hEq : P.gapLen j - (c064 u + c064 v) = phi064 u + phi064 v := by
            unfold c064; linarith [hg.2.2]
          rw [hEq, ← hg.2.2]
          exact phi064_add_le_Phi064_half hu0 hv0
        -- Forest-to-single-tree lift via Theorem 6.5 (`W := Phi064`):
        have hMaxF : ∀ i : Fin F.r, ∃ iMax : Fin (F.k i), IsMaxGapIdx (F.terms i) iMax := fun i => by
          obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (halfGap (F.terms i))
            ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩, Finset.mem_univ _⟩
          exact ⟨m, fun j => hm j (Finset.mem_univ j)⟩
        choose iMaxF hiMaxF using hMaxF
        choose hkEq σ hσ using hCompMatch
        let iMaxP : (i : Fin F.r) → Fin (P.k i) := fun i => Fin.cast (hkEq i).symm ((σ i).symm (iMaxF i))
        have hiMaxP : ∀ i : Fin F.r, ∀ ℓ : Fin (P.k i),
            (if h : ℓ.val + 1 < P.k i then P.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else P.compRootGapLen i) ≤
            (if h : (iMaxP i).val + 1 < P.k i then P.compGapLen i ⟨(iMaxP i).val, Nat.lt_sub_of_add_lt h⟩ else P.compRootGapLen i) := by
          intro i ℓ
          have h1 := hσ i (Fin.cast (hkEq i) ℓ)
          have h2 := hσ i ((σ i).symm (iMaxF i))
          simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1 h2
          rw [h1]
          change _ ≤ (if h : (Fin.cast (hkEq i).symm ((σ i).symm (iMaxF i))).val + 1 < P.k i then
            P.compGapLen i ⟨(Fin.cast (hkEq i).symm ((σ i).symm (iMaxF i))).val, Nat.lt_sub_of_add_lt h⟩
            else P.compRootGapLen i)
          rw [h2]; linarith [hiMaxF i (σ i (Fin.cast (hkEq i) ℓ))]
        have hLift := (thm_6_5_forest_bijection_proof P).2 Phi064 Phi064_monotoneOn hMaxGap iMaxP hiMaxP
        -- Match the RHS of `hLift` to `∑ i : Fin F.r, gapSumOmit Phi064 (F.terms i) (iMaxF i)`:
        have hLiftEq : (∑ i : Fin F.r, ∑ ℓ ∈ Finset.univ.erase (iMaxP i),
            Phi064 ((if h : ℓ.val + 1 < P.k i then P.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩
                     else P.compRootGapLen i) / 2)) =
            ∑ i : Fin F.r, gapSumOmit Phi064 (F.terms i) (iMaxF i) := by
          apply Finset.sum_congr rfl; intro i _
          unfold gapSumOmit
          refine Finset.sum_nbij (fun ℓ => σ i (Fin.cast (hkEq i) ℓ)) ?_ ?_ ?_ ?_
          · intro ℓ hℓ
            have hne : ℓ ≠ iMaxP i := (Finset.mem_erase.1 hℓ).1
            refine Finset.mem_erase.2 ⟨fun h => hne ?_, Finset.mem_univ _⟩
            dsimp only [iMaxP]
            have h' : Fin.cast (hkEq i) ℓ = (σ i).symm (iMaxF i) := by
              rw [← Equiv.apply_eq_iff_eq (σ i), Equiv.apply_symm_apply]; exact h
            rw [← h', Fin.cast_cast, Fin.cast_eq_self]
          · intro a _ b _ h
            have h1 := (σ i).injective h
            exact Fin.ext (by simpa using congrArg Fin.val h1)
          · intro t ht
            have hne : t ≠ iMaxF i := (Finset.mem_erase.1 ht).1
            refine ⟨Fin.cast (hkEq i).symm ((σ i).symm t), ?_, by simp⟩
            refine Finset.mem_erase.2 ⟨fun h => hne ?_, Finset.mem_univ _⟩
            dsimp only [iMaxP] at h
            have h1 : (σ i).symm t = (σ i).symm (iMaxF i) := Fin.ext (by simpa using congrArg Fin.val h)
            exact (σ i).symm.injective h1
          · intro ℓ _
            have h1 := hσ i (Fin.cast (hkEq i) ℓ)
            simp only [Fin.cast_cast, Fin.cast_eq_self] at h1
            rw [h1, mul_div_cancel_left₀ _ (by norm_num)]
        -- Every component `i` has non-negative surplus `0 ≤ (F.tree i).length - gapSumOmit Phi064 (F.terms i) (iMaxF i)`:
        have hCompNN : ∀ i : Fin F.r, 0 ≤ (F.tree i).length - gapSumOmit Phi064 (F.terms i) (iMaxF i) := by
          intro i
          have hMinI : (F.tree i).IsMinimalPlanar :=
            ⟨F.tree_planar i, (F.tree_full i).1, fun t => by have h := (F.tree_full i).2.1 t; omega, (F.tree_full i).2.2⟩
          have hME := (thm_4_2_master_engine_proof Fmaster thm_4_3_Fmaster_admissible_proof.2.2.2.2.2.2.2.2.2
            (F.terms i) (iMaxF i) (hiMaxF i)).1 (F.tree i) hMinI
          have hPhiLe : gapSumOmit Phi064 (F.terms i) (iMaxF i) ≤ gapSumOmit Fmaster (F.terms i) (iMaxF i) := by
            unfold gapSumOmit
            apply Finset.sum_le_sum; intro ℓ _
            unfold Phi064 phi064 phiMaster
            have := min_le_left (Fmaster (halfGap (F.terms i) ℓ) / 2) (64 / 100 : ℝ)
            linarith
          linarith
        -- And component `iStar` pays `> 780 / 10000` by Theorem 8.1!
        have hStarGt : (780 / 10000 : ℝ) <
            (F.tree iStar).length - gapSumOmit Phi064 (F.terms iStar) (iMaxF iStar) :=
          hThm81 hiStar3 (F.terms iStar) (F.tree iStar) (F.tree_full iStar) (F.tree_planar iStar)
            (iMaxF iStar) (hiMaxF iStar)
        have hTreeSumGt : (780 / 10000 : ℝ) <
            (∑ i : Fin F.r, (F.tree i).length) - ∑ i : Fin F.r, gapSumOmit Phi064 (F.terms i) (iMaxF i) := by
          rw [← Finset.sum_sub_distrib]
          exact lt_of_lt_of_le hStarGt (Finset.single_le_sum (fun i _ => hCompNN i) (Finset.mem_univ iStar))
        -- Assemble the Exact Global Forest Identity:
        have hGlobalGt : (2 / 10000 : ℝ) < (F.totalLen - horseshoeLen R 1) / (R - 1) := by
          have hHLen := horseshoeLen_add_G1 hR
          have hG1 : G1 R = 2 * halfG1 R := rfl
          have hTot : F.totalLen / (R - 1) =
              (∑ j : Fin F.m, H1Real (F.extComp (perm j)) / (R - 1)) + ∑ i : Fin F.r, (F.tree i).length := by
            rw [F.totalLen_eq, add_div, mul_div_cancel_left₀ _ (ne_of_gt hρ), ← hPermSum, Finset.sum_div]
          have hLHS : (F.totalLen - horseshoeLen R 1) / (R - 1) =
              F.totalLen / (R - 1) - (2 * Real.pi - G1 R) := by
            rw [sub_div, show horseshoeLen R 1 / (R - 1) = 2 * Real.pi - G1 R by
              rw [div_eq_iff (ne_of_gt hρ)]; linarith]
          rw [hLHS, hTot]
          rw [Finset.sum_sub_distrib] at hSumExt hGapPhi
          linarith
        have hMul := mul_lt_mul_of_pos_left hGlobalGt hρ
        rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at hMul
        have hηLe : η ≤ 2 / 10000 := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hηLe (le_of_lt hρ)
        linarith
  -- Step 2: Apply Theorem 3.1 (Exterior Rigidity) since `S ⊆ omegaExt (R - 1)`:
  have hExt : S ⊆ omegaExt (R - 1) := Set.disjoint_left.1 hDisj
  have hFin : H1 S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP21.2.1
  have hRig := thm_3_1_exterior_rigidity_proof hL1 hCont R hR S hS.1 hExt hFin
  have hH1_eq : H1Real S = horseshoeLen R 1 := le_antisymm hH1S_le hRig.1
  exact ⟨hDisj, hRig.2.1 hH1_eq, hH1_eq⟩

/-! ### Theorem 1.1: The Miranda–Paolini–Stepanov Horseshoe Conjecture (All `R > r > 0`) -/

private lemma smul_horseshoeSet {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    (fun z : ℂ => r • z) '' horseshoeSet (R / r) 1 = horseshoeSet R r := by
  have hα : alphaStar (R / r) 1 = alphaStar R r := by
    unfold alphaStar; congr 1; field_simp
  have ht : r * tStar (R / r) 1 = tStar R r := by
    unfold tStar
    have h1 : 2 * (R / r) * 1 - 1 ^ 2 = (2 * R * r - r ^ 2) / r ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hr)]
    field_simp
  have hρ : r * (R / r - 1) = R - r := by field_simp
  have ht0 : 0 ≤ tStar (R / r) 1 := by
    unfold tStar
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * (R / r) * 1 - 1 ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by rw [mul_one, show (1 : ℝ) ^ 2 = 1 by norm_num]; have : 1 < R / r := (one_lt_div hr).2 hR; linarith)]
      have : 1 < R / r := (one_lt_div hr).2 hR; linarith
    linarith
  ext w; simp only [Set.mem_image, horseshoeSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, (⟨θ, hθ, rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩, rfl⟩
    · left; left; refine ⟨θ, by rwa [hα] at hθ, ?_⟩
      rw [smul_smul, hρ]
    · left; right; refine ⟨r * t, ⟨mul_nonneg (le_of_lt hr) ht'.1, by rw [← ht]; exact mul_le_mul_of_nonneg_left ht'.2 (le_of_lt hr)⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, hρ, hα]
    · right; refine ⟨r * t, ⟨mul_nonneg (le_of_lt hr) ht'.1, by rw [← ht]; exact mul_le_mul_of_nonneg_left ht'.2 (le_of_lt hr)⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, hρ, hα]
  · rintro ((⟨θ, hθ, rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩)
    · refine ⟨(R / r - 1) • unitPt θ, Or.inl (Or.inl ⟨θ, by rwa [hα], rfl⟩), ?_⟩
      rw [smul_smul, hρ]
    · refine ⟨(R / r - 1) • unitPt (alphaStar (R / r) 1) + (t / r) • unitPt (alphaStar (R / r) 1 - Real.pi / 2),
        Or.inl (Or.inr ⟨t / r, ⟨div_nonneg ht'.1 (le_of_lt hr), (div_le_iff₀ hr).2 (by linarith [ht'.2, ht])⟩, rfl⟩), ?_⟩
      rw [smul_add, smul_smul, smul_smul, hρ, hα, mul_div_cancel₀ _ (ne_of_gt hr)]
    · refine ⟨(R / r - 1) • unitPt (-alphaStar (R / r) 1) + (t / r) • unitPt (-alphaStar (R / r) 1 + Real.pi / 2),
        Or.inr ⟨t / r, ⟨div_nonneg ht'.1 (le_of_lt hr), (div_le_iff₀ hr).2 (by linarith [ht'.2, ht])⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, hρ, hα, mul_div_cancel₀ _ (ne_of_gt hr)]

private lemma smul_horseshoeLen {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    r * horseshoeLen (R / r) 1 = horseshoeLen R r := by
  have hα : alphaStar (R / r) 1 = alphaStar R r := by
    unfold alphaStar; congr 1; field_simp
  have ht : r * tStar (R / r) 1 = tStar R r := by
    unfold tStar
    have h1 : 2 * (R / r) * 1 - 1 ^ 2 = (2 * R * r - r ^ 2) / r ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hr)]
    field_simp
  unfold horseshoeLen
  rw [hα]
  have hρ : r * (R / r - 1) = R - r := by field_simp
  have hEq : r * (2 * (Real.pi - alphaStar R r) * (R / r - 1) + 2 * tStar (R / r) 1) =
      2 * (Real.pi - alphaStar R r) * (r * (R / r - 1)) + 2 * (r * tStar (R / r) 1) := by ring
  rw [hEq, hρ, ht]

private lemma isCompetitor_smul {R r c : ℝ} (hc : 0 < c) {A : Set ℂ}
    (hA : IsCompetitor R r A) :
    IsCompetitor (c * R) (c * r) ((fun z : ℂ => c • z) '' A) := by
  have hCont : Continuous (fun z : ℂ => c • z) := continuous_const_smul c
  refine ⟨hA.1.image hCont, hA.2.1.image _ hCont.continuousOn, ?_⟩
  intro Q hQ
  have hQ' : (1 / c) • Q ∈ circleSet R := by
    simp only [circleSet, Metric.mem_sphere, dist_zero_right] at hQ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hc), hQ]
    field_simp
  obtain ⟨p, hp, hdist⟩ := hA.2.2 _ hQ'
  refine ⟨c • p, ⟨p, hp, rfl⟩, ?_⟩
  have hEq : dist (c • p) Q = c * dist p ((1 / c) • Q) := by
    rw [Complex.dist_eq, Complex.dist_eq, show c • p - Q = c • (p - (1 / c) • Q) by
      rw [smul_sub, smul_smul, mul_one_div_cancel (ne_of_gt hc), one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hdist (le_of_lt hc)

theorem thm_1_1_main_proof
    (hL1 : Lane1Bundle) (hThm81 : Thm81Type)
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (R r : ℝ) (hr : 0 < r) (hR : r < R) (S : Set ℂ) (hS : IsMDM R r S) :
    (∃ φ : ℝ, S = rotSet φ (horseshoeSet R r)) ∧
    H1Real S = horseshoeLen R r := by
  have hc : 0 < 1 / r := div_pos one_pos hr
  have hR' : 1 < R / r := (one_lt_div hr).2 hR
  set S' : Set ℂ := (fun z : ℂ => (1 / r) • z) '' S
  have hS'_comp : IsCompetitor (R / r) 1 S' := by
    have h := isCompetitor_smul hc hS.1
    rwa [one_div_mul_eq_div, one_div_mul_cancel (ne_of_gt hr)] at h
  have hS'_mdm : IsMDM (R / r) 1 S' := by
    refine ⟨hS'_comp, fun A hA => ?_⟩
    have hAr : IsCompetitor R r ((fun z : ℂ => r • z) '' A) := by
      have h := isCompetitor_smul hr hA
      rwa [mul_div_cancel₀ _ (ne_of_gt hr), mul_one] at h
    have hle := hS.2 _ hAr
    rw [H1_smulSet hr A] at hle
    rw [H1_smulSet hc S]
    have hmul : ENNReal.ofReal (1 / r) * H1 S ≤ ENNReal.ofReal (1 / r) * (ENNReal.ofReal r * H1 A) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), one_div_mul_cancel (ne_of_gt hr),
        ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  obtain ⟨_, ⟨φ, hRot⟩, hLen'⟩ := thm_8_2_completion_proof hL1 hThm81 hCont hJor hMDM (R / r) hR' S' hS'_mdm
  have hBack : (fun z : ℂ => r • z) '' S' = S := by
    ext w; simp only [S', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [smul_smul, mul_one_div_cancel (ne_of_gt hr), one_smul]
    · intro hw
      exact ⟨(1 / r) • w, ⟨w, hw, rfl⟩, by rw [smul_smul, mul_one_div_cancel (ne_of_gt hr), one_smul]⟩
  have hComm : (fun z : ℂ => r • z) '' rotSet φ (horseshoeSet (R / r) 1) =
      rotSet φ ((fun z : ℂ => r • z) '' horseshoeSet (R / r) 1) := by
    ext w; simp only [rotSet, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r • z, ⟨z, hz, rfl⟩, by rw [Complex.real_smul, Complex.real_smul]; ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨unitPt φ * z, ⟨z, hz, rfl⟩, by rw [Complex.real_smul, Complex.real_smul]; ring⟩
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · rw [← hBack, hRot, hComm, smul_horseshoeSet hr hR]
  · unfold H1Real at hLen' ⊢
    rw [H1_smulSet hc S, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hc)] at hLen'
    have h1 : (H1 S).toReal = r * horseshoeLen (R / r) 1 := by
      have := congrArg (fun x => r * x) hLen'
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hr), one_mul] at this
    rw [h1, smul_horseshoeLen hr hR]

/-! ### Corollary 1.2: Connected Opaque-Disk Theorem via `R → r⁺` -/

theorem cor_1_2_opaque_proof
    (hL1 : Lane1Bundle) (hThm81 : Thm81Type)
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (Γ : Set ℂ) (hComp : IsCompact Γ) (hConn : IsConnected Γ)
    (hOpaque : openDisk 1 ⊆ convexHull ℝ Γ) :
    ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ := by
  by_cases hTop : H1 Γ = ⊤
  · rw [hTop]; exact le_top
  · -- Finite `H1 Γ`: reduce to `Real.pi + 2 ≤ H1Real Γ`:
    suffices hReal : Real.pi + 2 ≤ H1Real Γ by
      have h1 := ENNReal.ofReal_le_ofReal hReal
      rwa [H1Real, ENNReal.ofReal_toReal hTop] at h1
    -- Bound `Γ ⊆ closedDisk K` for some `K ≥ 2`:
    obtain ⟨R₀, hR₀⟩ := hComp.isBounded.subset_closedBall (0 : ℂ)
    set K : ℝ := max R₀ 2
    have hK2 : 2 ≤ K := le_max_right _ _
    have hKsub : ∀ p ∈ Γ, ‖p‖ ≤ K := fun p hp => by
      have h := hR₀ hp
      simp only [Metric.mem_closedBall, dist_zero_right] at h
      exact le_trans h (le_max_left _ _)
    -- Support-function lemma: for every unit vector `u ∈ ℂ`, `∃ p ∈ Γ, 1 ≤ p.re * u.re + p.im * u.im`:
    have hSupport : ∀ u : ℂ, ‖u‖ = 1 → ∃ p ∈ Γ, 1 ≤ p.re * u.re + p.im * u.im := by
      intro u hu
      let f : ℂ → ℝ := fun z => z.re * u.re + z.im * u.im
      have hfCont : Continuous f :=
        (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)
      obtain ⟨p, hpΓ, hpMax⟩ := hComp.exists_isMaxOn hConn.nonempty hfCont.continuousOn
      refine ⟨p, hpΓ, ?_⟩
      have hConv : Convex ℝ {z : ℂ | f z ≤ f p} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, f, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
        have h1 := mul_le_mul_of_nonneg_left hx ha
        have h2 := mul_le_mul_of_nonneg_left hy hb
        have h3 : a * (p.re * u.re + p.im * u.im) + b * (p.re * u.re + p.im * u.im) = p.re * u.re + p.im * u.im := by
          rw [← add_mul, hab, one_mul]
        linarith
      have hHull : convexHull ℝ Γ ⊆ {z : ℂ | f z ≤ f p} := convexHull_min (fun z hz => hpMax hz) hConv
      have huSq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) hu
        rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
      by_contra hlt; push Not at hlt
      -- Pick `t ∈ (max 0 (f p), 1)` so `t • u ∈ openDisk 1 ⊆ convexHull ℝ Γ`, giving `t = f(t • u) ≤ f p < t`:
      set t : ℝ := (1 + max 0 (f p)) / 2
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith [le_max_left 0 (f p)]
      have ht1 : t < 1 := by dsimp only [t]; linarith [max_lt zero_lt_one hlt]
      have htf : f p < t := by dsimp only [t]; linarith [le_max_right 0 (f p), max_lt zero_lt_one hlt]
      have htu_in : t • u ∈ openDisk 1 := by
        simp only [openDisk, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0, hu, mul_one]
        exact ht1
      have htu_le : f (t • u) ≤ f p := hHull (hOpaque htu_in)
      have hftu : f (t • u) = t := by
        simp only [f, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        nlinarith
      linarith
    -- For every small `ρ > 0`, apply `thm_1_1_main_proof` to `(1 + ρ, r')`:
    set C : ℝ := K ^ 2 - 1
    have hCpos : 0 < C := by dsimp only [C]; nlinarith
    set A : ℝ := C + 1
    have hApos : 0 < A := by dsimp only [A]; linarith
    have hLower : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / (4 * A) →
        Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ ≤ H1Real Γ := by
      intro ρ hρ0 hρLe
      set r' : ℝ := Real.sqrt (1 + C * ρ ^ 2)
      have hr'Ge1 : 1 ≤ r' := by
        dsimp only [r']; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      have hr'Pos : 0 < r' := by linarith
      have hr'Sq : r' ^ 2 = 1 + C * ρ ^ 2 := Real.sq_sqrt (by positivity)
      have hr'Le : r' ≤ 1 + C * ρ ^ 2 / 2 := by
        dsimp only [r']; rw [Real.sqrt_le_left (by positivity)]
        have hSqId : (1 + C * ρ ^ 2 / 2) ^ 2 - (1 + C * ρ ^ 2) = (C * ρ ^ 2 / 2) ^ 2 := by ring
        linarith [sq_nonneg (C * ρ ^ 2 / 2)]
      have hAρ : A * ρ ≤ 1 / 4 := by
        have h := mul_le_mul_of_nonneg_left hρLe (le_of_lt hApos)
        rwa [show A * (1 / (4 * A)) = 1 / 4 by field_simp [ne_of_gt hApos]] at h
      have hCρ : C * ρ ≤ 1 / 4 := by
        have : C * ρ ≤ A * ρ := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (le_of_lt hρ0)
        linarith
      have hr'Lt : r' < 1 + ρ := by
        have : C * ρ ^ 2 / 2 ≤ ρ / 8 := by nlinarith
        linarith
      -- Show `(fun z => ρ • z) '' Γ` is a competitor for `(1 + ρ, r')`:
      have hCompScaled : IsCompetitor (1 + ρ) r' ((fun z : ℂ => ρ • z) '' Γ) := by
        have hContS : Continuous (fun z : ℂ => ρ • z) := continuous_const_smul ρ
        refine ⟨hComp.image hContS, hConn.image _ hContS.continuousOn, ?_⟩
        intro Q hQ
        simp only [circleSet, Metric.mem_sphere, dist_zero_right] at hQ
        set u : ℂ := (1 / (1 + ρ)) • Q
        have huNorm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith)), hQ]
          field_simp
        have huSq : u.re ^ 2 + u.im ^ 2 = 1 := by
          have h := congrArg (fun x : ℝ => x ^ 2) huNorm
          rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
        have hQu : Q = (1 + ρ) • u := by
          dsimp only [u]; rw [smul_smul, mul_one_div_cancel (by linarith), one_smul]
        obtain ⟨p, hpΓ, hpSupp⟩ := hSupport u huNorm
        refine ⟨ρ • p, ⟨p, hpΓ, rfl⟩, ?_⟩
        have hpNormSq : p.re ^ 2 + p.im ^ 2 ≤ K ^ 2 := by
          have h := hKsub p hpΓ
          have hsq : ‖p‖ ^ 2 ≤ K ^ 2 := by nlinarith [norm_nonneg p]
          rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
        have hDistSq : dist (ρ • p) Q ^ 2 ≤ r' ^ 2 := by
          rw [Complex.dist_eq, hQu, Complex.sq_norm, Complex.normSq_apply, hr'Sq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hExpand : (ρ * p.re - (1 + ρ) * u.re) * (ρ * p.re - (1 + ρ) * u.re) +
              (ρ * p.im - (1 + ρ) * u.im) * (ρ * p.im - (1 + ρ) * u.im) =
              ρ ^ 2 * (p.re ^ 2 + p.im ^ 2) - 2 * ρ * (1 + ρ) * (p.re * u.re + p.im * u.im) +
              (1 + ρ) ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
          rw [hExpand, huSq]
          dsimp only [C]
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt hr'Pos) hDistSq
      -- MDM existence + Theorem 1.1:
      obtain ⟨Sρ, hSρ⟩ := hMDM.mdm_exists (1 + ρ) r' hr'Pos hr'Lt
      have hLenSρ := (thm_1_1_main_proof hL1 hThm81 hCont hJor hMDM (1 + ρ) r' hr'Pos hr'Lt Sρ hSρ).2
      have hH1Le : H1 Sρ ≤ ENNReal.ofReal ρ * H1 Γ := by
        have h := hSρ.2 _ hCompScaled
        rwa [H1_smulSet hρ0 Γ] at h
      have hRealLe : horseshoeLen (1 + ρ) r' ≤ ρ * H1Real Γ := by
        rw [← hLenSρ]; unfold H1Real
        have hFinRhs : ENNReal.ofReal ρ * H1 Γ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTop
        have h := ENNReal.toReal_mono hFinRhs hH1Le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hρ0)] at h
      -- Elementary lower bound on `horseshoeLen (1 + ρ) r'`:
      have hαLe : alphaStar (1 + ρ) r' ≤ Real.pi / 2 := by
        unfold alphaStar
        have hnn : (0 : ℝ) ≤ (1 + ρ - r') / (1 + ρ) := div_nonneg (by linarith) (by linarith)
        have h := Real.arccos_le_arccos hnn
        rwa [Real.arccos_zero] at h
      have hArc : Real.pi * ρ * (1 - C * ρ / 2) ≤ 2 * (Real.pi - alphaStar (1 + ρ) r') * (1 + ρ - r') := by
        have h1 : Real.pi / 2 ≤ Real.pi - alphaStar (1 + ρ) r' := by linarith
        have h2 : ρ * (1 - C * ρ / 2) ≤ 1 + ρ - r' := by nlinarith
        have h3 : 0 ≤ ρ * (1 - C * ρ / 2) := mul_nonneg (le_of_lt hρ0) (by linarith)
        have h4 := mul_le_mul (show Real.pi ≤ 2 * (Real.pi - alphaStar (1 + ρ) r') by linarith) h2 h3 (by linarith [Real.pi_pos])
        linarith
      have hTan : ρ - A * ρ ^ 2 ≤ tStar (1 + ρ) r' := by
        unfold tStar
        set δr : ℝ := r' - 1
        have hδ0 : 0 ≤ δr := by dsimp only [δr]; linarith
        have hδLe : δr ≤ C * ρ ^ 2 / 2 := by dsimp only [δr]; linarith
        have hTargetNN : 0 ≤ r' + ρ - A * ρ ^ 2 := by
          have : A * ρ ^ 2 ≤ ρ / 4 := by
            have := mul_le_mul_of_nonneg_right hAρ (le_of_lt hρ0); linarith
          linarith
        have hSq : (r' + ρ - A * ρ ^ 2) ^ 2 ≤ 2 * (1 + ρ) * r' - r' ^ 2 := by
          have hDiff : 2 * (1 + ρ) * r' - r' ^ 2 - (r' + ρ - A * ρ ^ 2) ^ 2 =
              ((2 * A - 1) * ρ ^ 2 - 2 * δr) + 2 * A * ρ ^ 3 + 2 * A * δr * ρ ^ 2 - 2 * δr ^ 2 - A ^ 2 * ρ ^ 4 := by
            dsimp only [δr]; ring
          have hTerm1 : A * ρ ^ 2 ≤ (2 * A - 1) * ρ ^ 2 - 2 * δr := by
            have hAeq : (2 * A - 1) * ρ ^ 2 - C * ρ ^ 2 = A * ρ ^ 2 := by dsimp only [A]; ring
            linarith
          have hTerm2 : 2 * δr ^ 2 + A ^ 2 * ρ ^ 4 ≤ A * ρ ^ 2 := by
            have hδSq : 2 * δr ^ 2 ≤ C ^ 2 * ρ ^ 4 / 2 := by
              have := pow_le_pow_left₀ hδ0 hδLe 2
              have hEq : (C * ρ ^ 2 / 2) ^ 2 = C ^ 2 * ρ ^ 4 / 4 := by ring
              linarith
            have hCLeA : C ≤ A := by dsimp only [A]; linarith
            have hCA : C ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (le_of_lt hCpos) hCLeA 2
            have hC4 : C ^ 2 * ρ ^ 4 / 2 ≤ A ^ 2 * ρ ^ 4 / 2 := by
              have := mul_le_mul_of_nonneg_right hCA (pow_nonneg (le_of_lt hρ0) 4); linarith
            have hA1 : 1 ≤ A := by dsimp only [A]; linarith
            have hρ14 : ρ ≤ 1 / 4 := by
              have := mul_le_mul_of_nonneg_right hA1 (le_of_lt hρ0); linarith
            have hAρ2 : A * ρ ^ 2 ≤ 1 / 16 := by
              have := mul_le_mul hAρ hρ14 (le_of_lt hρ0) (by norm_num); linarith
            have hA2ρ4 : A ^ 2 * ρ ^ 4 ≤ (1 / 16 : ℝ) * (A * ρ ^ 2) := by
              have := mul_le_mul_of_nonneg_right hAρ2 (show 0 ≤ A * ρ ^ 2 by positivity)
              have hEq : A * ρ ^ 2 * (A * ρ ^ 2) = A ^ 2 * ρ ^ 4 := by ring
              linarith
            linarith [show 0 ≤ A * ρ ^ 2 by positivity]
          have hNN1 : 0 ≤ 2 * A * ρ ^ 3 := by positivity
          have hNN2 : 0 ≤ 2 * A * δr * ρ ^ 2 := by positivity
          linarith
        have hSqrt : r' + ρ - A * ρ ^ 2 ≤ Real.sqrt (2 * (1 + ρ) * r' - r' ^ 2) :=
          (Real.le_sqrt hTargetNN (by linarith [sq_nonneg (r' + ρ - A * ρ ^ 2)])).2 hSq
        linarith
      have hHLenLow : ρ * (Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ) ≤ horseshoeLen (1 + ρ) r' := by
        unfold horseshoeLen; linarith
      have : ρ * (Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ) ≤ ρ * H1Real Γ := le_trans hHLenLow hRealLe
      exact le_of_mul_le_mul_left this hρ0
    -- Take `ρ → 0⁺` via `by_contra`:
    by_contra hlt; push Not at hlt
    set gap : ℝ := Real.pi + 2 - H1Real Γ
    have hgap0 : 0 < gap := by dsimp only [gap]; linarith
    set M : ℝ := Real.pi * C / 2 + 2 * A
    have hM0 : 0 < M := by dsimp only [M]; nlinarith [Real.pi_pos]
    set ρ : ℝ := min (1 / (4 * A)) (gap / (2 * M))
    have hρ0 : 0 < ρ := lt_min (div_pos one_pos (by positivity)) (div_pos hgap0 (by positivity))
    have h1 := hLower ρ hρ0 (min_le_left _ _)
    have h2 : M * ρ ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / (4 * A)) (gap / (2 * M))) (le_of_lt hM0)
      rw [show M * (gap / (2 * M)) = gap / 2 by field_simp] at this
      exact this
    dsimp only [M, gap] at h1 h2; linarith

end Lane2

end MPSHorseshoe
end
