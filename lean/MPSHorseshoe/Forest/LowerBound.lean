/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Forest.Order
public import MPSHorseshoe.Cover.Rigidity
public import MPSHorseshoe.Planar.Scaling
public import MPSHorseshoe.Proofs.Lane2.SteinerSurplus

/-!
# Every finite forest has length at least `L_H(R)`

Also: Theorem 3.1 (`exterior_rigidity`), Lemma 6.2 (`no_two_comp`), and the behaviour of `ℋ¹`, of the horseshoe and of
competitors under rotations and scalings.
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Lane2

/-! ### Rotations and scalings -/

/-- The horseshoe for `(R, r)` is the horseshoe for `(R / r, 1)`, scaled by `r`. -/
lemma smul_horseshoeSet {R r : ℝ} (hr : 0 < r) (hR : r < R) :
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

/-- `L_H(R, r) = r L_H(R / r, 1)`. -/
lemma smul_horseshoeLen {R r : ℝ} (hr : 0 < r) (hR : r < R) :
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

/-- Competitors scale to competitors. -/
lemma isCompetitor_smul {R r c : ℝ} (hc : 0 < c) {A : Set ℂ}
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

/-- `L_H(R, r) ≥ 0`. -/
lemma horseshoeLen_nonneg {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    0 ≤ horseshoeLen R r := by
  unfold horseshoeLen alphaStar tStar
  have h1 : 0 ≤ 2 * (Real.pi - Real.arccos ((R - r) / R)) * (R - r) := by
    have := Real.arccos_le_pi ((R - r) / R); nlinarith
  have h2 : r ≤ Real.sqrt (2 * R * r - r ^ 2) := by
    rw [Real.le_sqrt (le_of_lt hr) (by nlinarith)]; nlinarith
  linarith

/-! ### Theorem 3.1: exterior rigidity -/

/-- A set outside the open inner disk whose projection to the inner circle is everything has length at least
    `2π(R - 1) = L_H(R) + (R - 1) G₁(R)`. -/
lemma H1Real_ge_of_goes_around {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hsub : S ⊆ omegaExt (R - 1)) (hfin : H1 S ≠ ⊤)
    (hMiss : ∀ φ₀ : ℝ, ∃ z ∈ S, projCircle (R - 1) z = (R - 1) • unitPt φ₀) :
    horseshoeLen R 1 + (R - 1) * G1 R ≤ H1Real S := by
  have hρ : 0 < R - 1 := by linarith
  have hSurj : circleSet (R - 1) ⊆ projCircle (R - 1) '' S := by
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
  have h1 : H1 (circleSet (R - 1)) ≤ H1 (projCircle (R - 1) '' S) :=
    MeasureTheory.measure_mono hSurj
  have h2 : H1 (projCircle (R - 1) '' S) ≤ H1 S := by
    have hSub : S ⊆ omegaExt (R - 1) := fun z hz => hsub hz
    have hLip' := hLip.mono hSub
    have := hLip'.hausdorffMeasure_image_le (d := 1) (by norm_num)
    simpa [H1] using this
  have h3 := circleSet_H1_ge hρ
  have h4 : ENNReal.ofReal (2 * Real.pi * (R - 1)) ≤ H1 S := le_trans h3 (le_trans h1 h2)
  have h5 : 2 * Real.pi * (R - 1) ≤ H1Real S := by
    have := ENNReal.toReal_mono hfin h4
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hHL := horseshoeLen_add_G1 hR
  linarith

/-- **Theorem 3.1 (exterior rigidity).** A compact connected covering set of finite length outside the open inner disk
    has length at least `L_H(R)`, with equality only for the rotated horseshoes. -/
theorem exterior_rigidity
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
  -- The bound for `S'`, and equality only for a rotated horseshoe:
  have hMain : horseshoeLen R 1 ≤ H1Real S' ∧
      (H1Real S' = horseshoeLen R 1 → ∃ φ : ℝ, S' = rotSet φ (horseshoeSet R 1)) := by
    by_cases hMiss : ∃ φ₀ : ℝ, ∀ z ∈ S', projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀
    · obtain ⟨b', Pplus, Pminus, hb2pi, hPp, hPm, hDistLe, hRigid⟩ :=
        Cover.exterior_lift_bound hR S' hS'_comp hS'_conn hS'_sub hS'_cov hFin' hMiss
      -- `dExt Pplus Pminus` is in the wrapping branch:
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
      -- Lemma 2.2 at `Pplus` (`u = 0`) and at `Pminus` (`u = b'`):
      have hCalP := ((Proofs.lem_2_2_calibrations R hR Pplus hPp_in).1 0 le_rfl).2.1 Pplus (by simpa using hPp)
      have hCalM := ((Proofs.lem_2_2_calibrations R hR Pminus hPm_in).1 b' (by linarith [Real.pi_pos])).2.2 Pminus hPm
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
    · -- The projection to the inner circle is everything:
      push Not at hMiss
      have h5 := H1Real_ge_of_goes_around hR (fun z hz => (hS'_sub hz).2) hFin' hMiss
      have hG := mul_pos hρ (G1_pos hR)
      exact ⟨by linarith, fun hEq => by linarith⟩
  refine ⟨le_trans hMain.1 hReal_le, ⟨fun hEq => ?_, ?_⟩⟩
  · -- If `H1Real S = horseshoeLen R 1`, then `S ⊆ closedDisk R` (else `H1 S' < H1 S`), so `S' = S`:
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
      rw [Planar.H1_rotSet]; exact horseshoeSet_H1_le zero_lt_one hR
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

/-! ### The end potential `Λ_*` against `v - sin v` and `Λ_loose` -/

/-- `Λ_*(v) ≥ v - sin v` on `[0, π/2]`. -/
lemma LambdaStar_ge_sub_sin {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2) :
    v - Real.sin v ≤ LambdaStar v := by
  rcases eq_or_lt_of_le hv0 with rfl | hpos
  · rw [Real.sin_zero, sub_self]
    unfold LambdaStar
    refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    have hM : u + 1 - Real.pi / 2 ≤ Mfunc u 0 := by
      unfold Mfunc
      refine le_csInf ⟨_, (1, 0), le_rfl, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      have h1 := (abs_le.1 (Proofs.phiMinus1_lipschitz (X := (1, 0)) (Y := X) le_rfl hX)).2
      have h2 := Proofs.distHalfPlaneExt_neg_cal (u := u) hX
      have h3 := Proofs.distHalfPlaneExt_nonneg (θ := 0) hX
      simp only [phiMinus1, Proofs.F1_one] at h1
      linarith
    linarith
  · have h := Proofs.thm_5_3_lambda_star_props.2.2.1 v hpos hvpi
    linarith [h.1, h.2]

/-- `0 < ψ_*(δ) < 1/64` for `0 < δ ≤ 1`. -/
lemma psiStarChord_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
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
  -- WLOG `w ≤ v` by symmetry of `v, w`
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
    -- `2 * 0.953 - 0.575 + 1 - 1.571 = 0.760 > 0.341 > 0`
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

private lemma LambdaLoose_le_LambdaStar {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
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
    exact LambdaStar_ge_sub_sin hv0 hv2
  · push Not at hv2
    rw [(Proofs.thm_5_3_lambda_star_props.1 v (le_of_lt hv2) hvpi).1]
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

private lemma end_excess_ge_etaEnd {θs v : ℝ}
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
  · have h1 := (Proofs.thm_5_3_lambda_star_props.2.2.1 v (lt_trans hθs0 hvGt) hv2).2
    have hMono := Proofs.thm_5_3_lambda_star_props.2.2.2.1.monotoneOn ⟨hθs0, hθs_pi2⟩ ⟨lt_trans hθs0 hvGt, hv2⟩ (le_of_lt hvGt)
    linarith
  · push Not at hv2
    have hLS := (Proofs.thm_5_3_lambda_star_props.1 v (le_of_lt hv2) (by linarith [pi_gt_31415926])).1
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

/-- `η` of a chord with half-gap at least `ψ` is positive. -/
lemma etaChordOf_pos {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ ≤ Real.pi / 2) : 0 < etaChordOf ψ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have h2 : 0 < etaMid (ψ / 2) :=
    ((Proofs.lem_5_6_lambda_loose 0 0 le_rfl Real.pi_pos.le le_rfl Real.pi_pos.le).2.2.2.1 (ψ / 2)
      (by linarith) (by linarith)).1
  have h3 : 0 < etaEnd (ψ / 2) :=
    (Proofs.thm_5_3_lambda_star_props.2.2.1 (ψ / 2) (by linarith) (by linarith)).1
  exact lt_min (lt_min (by linarith) (lt_min h2 h3)) (by norm_num)

private lemma chord_gap_le_min_halfGap {R : ℝ} (F : FiniteForest R)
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
          exact arcL_mono P (Nat.zero_le _)
        linarith
      have hL : P.term i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩ ≤
          P.arcR ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩ := by
        have := P.term_in_arc i ⟨P.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (P.hk i)) Nat.zero_lt_one⟩
        have hle := arcR_mono P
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

private lemma sum_gap_reach_split {m : ℕ} (hm : 2 ≤ m) (f g : Fin m → ℝ) :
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

/-! ### Ordered forests -/

/-- An ordered chord-only forest. The second part is step 3 of Theorem 7.1. -/
theorem ordered_chord_bound {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) (O : OrderedForest F hm)
    (hchord : ∀ i, F.k i = 2) :
    horseshoeLen R 1 ≤ F.totalLen ∧
    ∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 → (∃ i : Fin F.r, ∀ ℓ : Fin (F.k i), ψ ≤ halfGap (F.terms i) ℓ) →
      horseshoeLen R 1 + (R - 1) * etaChordOf ψ ≤ F.totalLen := by
  have hρ : 0 < R - 1 := by linarith
  obtain ⟨P, perm, θm, θp, hMaxGap, hReachNN, hOmitSum, hGapSum, hCompMatch, hEnd0, hEndM, _, hMid⟩ := O
  -- The gap assignment of Theorem 6.5:
  obtain ⟨e, heContain⟩ := forest_bijection P
  have hPk2 : ∀ i : Fin F.r, P.k i = 2 := fun i => by
    obtain ⟨hkEq, _, _⟩ := hCompMatch i; rw [hkEq, hchord i]
  -- Every `F.tree i` has length `≥ 2 * Real.sin (min (halfGap 0) (halfGap 1))`, and
  -- for `i = (e j).1`, `P.gapLen j / 2 ≤ min (halfGap (F.terms i) 0) (halfGap (F.terms i) 1)`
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
    have hk2 := hchord i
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
  -- The bijection `eChord : Fin (F.m - 1) ≃ Fin F.r` (`j ↦ (e j).1`)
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
  -- The arcs and gaps add up to `2π` :
  have h2pi : (∑ j : Fin F.m, (P.arcR j - P.arcL j)) +
      (θm ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ +
       θp ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_one⟩) +
      (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi := by
    have hTele := sum_arcs_and_gaps_eq_two_pi P
    rw [← hOmitSum] at hTele
    exact hTele
  -- Assemble per-component lower bounds (`L_j - Δ_j` vs `LambdaLoose`):
  let j0 : Fin F.m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let jm : Fin F.m := ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_one⟩
  have hj0NeM : j0 ≠ jm := fun h => by have := congrArg Fin.val h; simp [j0, jm] at this; omega
  -- End `j0`: `LambdaStar (θp j0) ≤ H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R`
  have hEnd0_bd : LambdaStar (θp j0) ≤
      H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R := by
    have h1 := Proofs.thm_5_2_R_elim.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
      (by linarith [(hReachNN j0).1, P.arc_le j0]) (hReachNN j0).2
      (hGapSum ⟨0, by omega⟩).1
    linarith
  have hEndM_bd : LambdaStar (θm jm) ≤
      H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm) - θp jm + halfG1 R := by
    have h1 := Proofs.thm_5_2_R_elim.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
      (by linarith [(hReachNN jm).2, P.arc_le jm]) (hReachNN jm).1
      (by have := (hGapSum ⟨F.m - 2, by omega⟩).2.1
          have hEq : (⟨F.m - 2 + 1, by omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; omega)
          rwa [hEq] at this)
    linarith
  -- `LambdaLoose v ≤ LambdaStar v` for `v ∈ [0, π]`
  have hLooseLeStar : ∀ v : ℝ, 0 ≤ v → v ≤ Real.pi → LambdaLoose v ≤ LambdaStar v :=
    fun _ hv0 hvpi => LambdaLoose_le_LambdaStar hv0 hvpi
  -- Middle components `j ∈ sMidF := (Finset.univ.erase j0).erase jm`:
  let sMidF : Finset (Fin F.m) := (Finset.univ.erase j0).erase jm
  have hMid_le : ∀ j ∈ sMidF,
      LambdaLoose (θm j) + LambdaLoose (θp j) ≤ H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j) := by
    intro j hj
    have hneM : j ≠ jm := (Finset.mem_erase.1 hj).1
    have hne0 : j ≠ j0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    have hj0_lt : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
    have hjm_lt : j.val + 1 < F.m := by have := j.isLt; have : j.val ≠ F.m - 1 := fun h => hneM (Fin.ext h); omega
    exact (hMid j hj0_lt hjm_lt).1
  -- Define non-negative per-component excess `ηComp j` (`j : Fin F.m`) and per-gap excess `Ggap j`:
  let ηComp (j : Fin F.m) : ℝ :=
    if j = j0 then LambdaStar (θp j0) - LambdaLoose (θp j0)
    else if j = jm then LambdaStar (θm jm) - LambdaLoose (θm jm)
    else (H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)) - (LambdaLoose (θm j) + LambdaLoose (θp j))
  have hηComp_nn : ∀ j : Fin F.m, 0 ≤ ηComp j := by
    intro j; dsimp only [ηComp]; split_ifs with h1 h2
    · exact sub_nonneg.2 (hLooseLeStar _ (hReachNN j0).2 (hGapSum ⟨0, by omega⟩).1)
    · exact sub_nonneg.2 (hLooseLeStar _ (hReachNN jm).1 (by
        have := (hGapSum ⟨F.m - 2, by omega⟩).2.1
        have hEq : (⟨F.m - 2 + 1, by omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; omega)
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
    sum_gap_reach_split hm (fun j => LambdaLoose (θp j)) (fun j => LambdaLoose (θm j))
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
      rw [show F.totalLen = (∑ j : Fin F.m, H1Real (F.extComp j)) + (R - 1) * ∑ i : Fin F.r, (F.tree i).length from rfl,
          add_div, mul_div_cancel_left₀ _ (ne_of_gt hρ)]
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
  -- Every term of the three sums is nonnegative
  have hTerm1_nn : ∀ j : Fin (F.m - 1), 0 ≤ (F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2) := by
    intro j
    have h1 := hTreeSin (eChord j)
    have h2 := hGapLeChord j
    have hMinLe : min (halfGap (F.terms (eChord j)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk (eChord j))⟩)
                      (halfGap (F.terms (eChord j)) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk (eChord j))⟩) ≤ Real.pi / 2 := by
      have hSum := sum_halfGap_eq_pi (F.terms (eChord j))
      have hk2 := hchord (eChord j)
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
  have hS1_nn : 0 ≤ ∑ j : Fin (F.m - 1), ((F.tree (eChord j)).length - 2 * Real.sin (P.gapLen j / 2)) :=
    Finset.sum_nonneg (fun j _ => hTerm1_nn j)
  have hS2_nn : 0 ≤ ∑ j : Fin (F.m - 1),
      (2 * Real.sin (P.gapLen j / 2) - P.gapLen j +
       LambdaLoose (θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩) +
       LambdaLoose (θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) :=
    Finset.sum_nonneg (fun j _ => hTerm2_nn j)
  have hS3_nn : 0 ≤ ∑ j : Fin F.m, ηComp j := Finset.sum_nonneg (fun j _ => hηComp_nn j)
  have hHLen := horseshoeLen_add_G1 hR
  -- From an excess `x` on the left of `hGlobal` to the length:
  have hFinish : ∀ x : ℝ, x ≤ F.totalLen / (R - 1) - (2 * Real.pi - G1 R) →
      horseshoeLen R 1 + (R - 1) * x ≤ F.totalLen := by
    intro x hx
    have hMul := mul_le_mul_of_nonneg_left hx (le_of_lt hρ)
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hρ)] at hMul
    linarith
  refine ⟨by have := hFinish 0 (by linarith); linarith, ?_⟩
  intro ψs hψs0 hψs_pi2 hiStar
  obtain ⟨iStar, hiStarAll⟩ := hiStar
  have hiStarFloor := le_min (hiStarAll ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk iStar)⟩)
    (hiStarAll ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk iStar)⟩)
  have hθs0 : 0 < ψs / 2 := by linarith
  have hθs_pi2 : ψs / 2 ≤ Real.pi / 2 := by linarith
  refine hFinish _ (le_trans ?_ hGlobal)
  let jStar : Fin (F.m - 1) := eChord.symm iStar
  by_cases hCaseA : P.gapLen jStar ≤ ψs
  · -- **Case A (`P.gapLen jStar ≤ ψs`):** chord slack `≥ (1/2) sin ψs ≥ etaChordOf ψs`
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
    -- `2 sin ψs - 2 sin (ψs / 2) ≥ (1/2) sin ψs`, since `cos (ψs / 2) ≥ cos (π / 4) > 2/3`:
    have hCosGt : (2 / 3 : ℝ) < Real.cos (ψs / 2) := by
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (ψs / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθs0.le (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.cos_pi_div_four] at h1
      have h2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have h2sin : Real.sin ψs = 2 * Real.sin (ψs / 2) * Real.cos (ψs / 2) := by
      have := Real.sin_two_mul (ψs / 2); rwa [show 2 * (ψs / 2) = ψs by ring] at this
    have hsin_h_pos : 0 < Real.sin (ψs / 2) := Real.sin_pos_of_pos_of_lt_pi hθs0 (by linarith [Real.pi_pos])
    have hSlack : (1 / 2 : ℝ) * Real.sin ψs ≤ 2 * Real.sin ψs - 2 * Real.sin (ψs / 2) := by
      have hmul := mul_lt_mul_of_pos_left hCosGt hsin_h_pos
      rw [h2sin]; linarith
    have hEtaLe : etaChordOf ψs ≤ (1 / 2 : ℝ) * Real.sin ψs := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · -- **Case B (`ψs < P.gapLen jStar`):** maximize `max(θp jL, θm jR)` over all `j : Fin (F.m - 1)`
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
    · -- Subcases B(i) & B(ii): `Ggap` at `jMax` is `≥ 341 / 1000 ≥ etaChordOf ψs`
      have hSingle := Finset.single_le_sum (fun j _ => hTerm2_nn j) (Finset.mem_univ jMax)
      have hg := hGapSum jMax
      have hLePi : θp ⟨jMax.val, Nat.lt_of_lt_of_le jMax.isLt (Nat.sub_le F.m 1)⟩ +
          θm ⟨jMax.val + 1, Nat.add_lt_of_lt_sub jMax.isLt⟩ ≤ Real.pi := by
        rw [hg.2.2]; exact planarArcForest_gapLen_le_pi P hMaxGap jMax
      have hG341 := (Ggap_nonneg_and_large (hReachNN _).2 (hReachNN _).1 hLePi).2 hVbig
      rw [hg.2.2] at hG341
      have hEtaLe : etaChordOf ψs ≤ 341 / 1000 := min_le_right _ _
      linarith
    · -- Subcase B(iii): `ψs / 2 < Vmax < 22 / 10`, so every non-omitted reach is `≤ 22 / 10`
      push Not at hVbig
      have hAllLe : ∀ j : Fin (F.m - 1),
          θp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩ ≤ 22 / 10 ∧
          θm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≤ 22 / 10 := fun j => by
        have := hjMaxGe j (Finset.mem_univ _)
        exact ⟨le_trans (le_max_left _ _) (le_trans this (le_of_lt hVbig)),
               le_trans (le_max_right _ _) (le_trans this (le_of_lt hVbig))⟩
      -- End-component excess `LambdaStar v - LambdaLoose v ≥ etaEnd (ψs / 2)` for `ψs / 2 < v ≤ 22 / 10`
      have hEndExcess : ∀ v : ℝ, ψs / 2 < v → v ≤ 22 / 10 → etaEnd (ψs / 2) ≤ LambdaStar v - LambdaLoose v :=
        fun _ hvGt hvLe => end_excess_ge_etaEnd hθs0 hθs_pi2 hvGt hvLe
      -- Middle-component excess `ηComp j ≥ etaMid (ψs / 2)` when `j ∈ sMidF` and `ψs / 2 < max (θm j) (θp j)`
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
        simp only [ηComp, hne0, hneM, ↓reduceIte]
        have h1 := (hMid j hj0_lt hjm_lt).2 (ψs / 2) hθs0 hθs_pi2 (le_of_lt hmaxGt) hmaxLe
        linarith
      -- Check which side of `jMax` attains `Vmax`:
      have hEtaMid : etaChordOf ψs ≤ etaMid (ψs / 2) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEtaEnd : etaChordOf ψs ≤ etaEnd (ψs / 2) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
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

/-- An ordered forest with a full tree on at least three terminals. -/
theorem ordered_steiner_bound {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) (O : OrderedForest F hm)
    (hstar : ∃ i, 3 ≤ F.k i) :
    horseshoeLen R 1 + (R - 1) * (2 / 10000 : ℝ) ≤ F.totalLen := by
  have hρ : 0 < R - 1 := by linarith
  obtain ⟨iStar, hiStar3⟩ := hstar
  obtain ⟨P, perm, θm, θp, hMaxGap, hReachNN, hOmitSum, hGapSum, hCompMatch, hEnd0, hEndM, hMid, _⟩ := O
  let j0 : Fin F.m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let jm : Fin F.m := ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_one⟩
  have hj0NeM : j0 ≠ jm := fun h => by
    have := congrArg Fin.val h; simp [j0, jm] at this; omega
  let sMidF : Finset (Fin F.m) := (Finset.univ.erase j0).erase jm
  have hPartition : (∑ j : Fin F.m, (P.arcR j - P.arcL j)) + (θm j0 + θp jm) +
      (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi := by
    have h := sum_arcs_and_gaps_eq_two_pi P; linarith
  -- Bound `θp j0, θm jm ≤ π`:
  have hθp0_le : θp j0 ≤ Real.pi := by
    have := (hGapSum ⟨0, by omega⟩).1; exact this
  have hθmm_le : θm jm ≤ Real.pi := by
    have h := (hGapSum ⟨F.m - 2, by omega⟩).2.1
    have hEq : (⟨F.m - 2 + 1, by omega⟩ : Fin F.m) = jm := Fin.ext (by simp [jm]; omega)
    rwa [hEq] at h
  -- End components: `H1(C_0)/ρ - Δ_0 - θm_0 + halfG1 R > c064 (θp j0) - 389/10000` and same for `jm`:
  have hEnd0_gt : c064 (θp j0) - (389 / 10000 : ℝ) <
      H1Real (F.extComp (perm j0)) / (R - 1) - (P.arcR j0 - P.arcL j0) - θm j0 + halfG1 R := by
    have hΔ0 : 0 ≤ P.arcR j0 - P.arcL j0 := sub_nonneg.2 (P.arc_le j0)
    have h52 := Proofs.thm_5_2_R_elim.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
      (add_nonneg (hReachNN j0).1 hΔ0) (hReachNN j0).2 hθp0_le
    have h53 := (Proofs.thm_5_3_lambda_star_props.2.2.2.2 R (θm j0 + (P.arcR j0 - P.arcL j0)) (θp j0) hR
      (add_nonneg (hReachNN j0).1 hΔ0) (hReachNN j0).2 hθp0_le).2.2
    have hmax : c064 (θp j0) - LambdaStar (θp j0) ≤ max 0 (c064 (θp j0) - LambdaStar (θp j0)) := le_max_right _ _
    linarith
  have hEndM_gt : c064 (θm jm) - (389 / 10000 : ℝ) <
      H1Real (F.extComp (perm jm)) / (R - 1) - (P.arcR jm - P.arcL jm) - θp jm + halfG1 R := by
    have hΔm : 0 ≤ P.arcR jm - P.arcL jm := sub_nonneg.2 (P.arc_le jm)
    have h52 := Proofs.thm_5_2_R_elim.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
      (add_nonneg (hReachNN jm).2 hΔm) (hReachNN jm).1 hθmm_le
    have h53 := (Proofs.thm_5_3_lambda_star_props.2.2.2.2 R (θp jm + (P.arcR jm - P.arcL jm)) (θm jm) hR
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
    exact hMid j hj0_lt hjm_lt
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
  -- Every component `i` has non-negative surplus by Theorem 4.2:
  have hCompNN : ∀ i : Fin F.r, 0 ≤ (F.tree i).length - gapSumOmit Phi064 (F.terms i) (iMaxF i) := by
    intro i
    have hMinI : (F.tree i).IsMinimalPlanar :=
      ⟨F.tree_planar i, (F.tree_full i).1, fun t => by have h := (F.tree_full i).2.1 t; omega, (F.tree_full i).2.2⟩
    have hME := thm_4_2_master_engine_tree Fmaster thm_4_3_Fmaster_admissible_proof.2.2.2.2.2.2.2.2.2
      (F.k i) (F.terms i) (iMaxF i) (hiMaxF i) (F.tree i) hMinI
    have hPhiLe : gapSumOmit Phi064 (F.terms i) (iMaxF i) ≤ gapSumOmit Fmaster (F.terms i) (iMaxF i) := by
      unfold gapSumOmit
      apply Finset.sum_le_sum; intro ℓ _
      unfold Phi064 phi064 phiMaster
      have := min_le_left (Fmaster (halfGap (F.terms i) ℓ) / 2) (64 / 100 : ℝ)
      linarith
    linarith
  -- The component `iStar` pays more than `780 / 10000` by Theorem 8.1:
  have hStarGt : (780 / 10000 : ℝ) <
      (F.tree iStar).length - gapSumOmit Phi064 (F.terms iStar) (iMaxF iStar) :=
    thm_8_1_steiner_surplus_proof hiStar3 (F.terms iStar) (F.tree iStar) (F.tree_full iStar) (F.tree_planar iStar)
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
      rw [show F.totalLen = (∑ j : Fin F.m, H1Real (F.extComp j)) + (R - 1) * ∑ i : Fin F.r, (F.tree i).length from rfl,
          add_div, mul_div_cancel_left₀ _ (ne_of_gt hρ), ← hPermSum, Finset.sum_div]
    have hLHS : (F.totalLen - horseshoeLen R 1) / (R - 1) =
        F.totalLen / (R - 1) - (2 * Real.pi - G1 R) := by
      rw [sub_div, show horseshoeLen R 1 / (R - 1) = 2 * Real.pi - G1 R by
        rw [div_eq_iff (ne_of_gt hρ)]; linarith]
    rw [hLHS, hTot]
    rw [Finset.sum_sub_distrib] at hSumExt hGapPhi
    linarith
  have hMul := mul_lt_mul_of_pos_left hGlobalGt hρ
  rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at hMul
  linarith

/-- All finite forests, whether or not an outer part goes around. -/
theorem forest_bound {R : ℝ} (hR : 1 < R) (F : FiniteForest R) :
    horseshoeLen R 1 ≤ F.totalLen ∧
    ((∃ i, 3 ≤ F.k i) → horseshoeLen R 1 + (R - 1) * min (G1 R) (2 / 10000 : ℝ) ≤ F.totalLen) ∧
    ((∀ i, F.k i = 2) → ∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 →
      (∃ i : Fin F.r, ∀ ℓ : Fin (F.k i), ψ ≤ halfGap (F.terms i) ℓ) →
      0 < etaChordOf ψ ∧ horseshoeLen R 1 + (R - 1) * etaChordOf ψ ≤ F.totalLen) := by
  have hρ : 0 < R - 1 := by linarith
  by_cases hm : 2 ≤ F.m
  · -- At least two outer parts: they can be ordered.
    obtain ⟨O⟩ := exists_orderedForest hR F hm
    have hSteiner : (∃ i, 3 ≤ F.k i) →
        horseshoeLen R 1 + (R - 1) * min (G1 R) (2 / 10000 : ℝ) ≤ F.totalLen := fun hstar => by
      have h1 := ordered_steiner_bound hR F hm O hstar
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (G1 R) (2 / 10000 : ℝ)) hρ.le
      linarith
    refine ⟨?_, hSteiner, fun hchord ψ h0 h1 hi =>
      ⟨etaChordOf_pos h0 h1, (ordered_chord_bound hR F hm O hchord).2 ψ h0 h1 hi⟩⟩
    by_cases hchord : ∀ i, F.k i = 2
    · exact (ordered_chord_bound hR F hm O hchord).1
    · push Not at hchord
      obtain ⟨i, hi⟩ := hchord
      have h1 := ordered_steiner_bound hR F hm O ⟨i, by have := F.hk i; omega⟩
      linarith
  · -- One outer part: there are no trees, and Theorem 3.1 applies.
    have hcount := tree_count (fun i => le_trans one_le_two (F.hk i)) F.owner_injective F.isTree
    have hNoTree : ∀ i : Fin F.r, False := fun i => by
      have h1 : F.k i - 1 ≤ ∑ i, (F.k i - 1) :=
        Finset.single_le_sum (f := fun i => F.k i - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := F.hk i
      omega
    have hm1 : F.m = 1 := by omega
    have : IsEmpty (Fin F.r) := ⟨hNoTree⟩
    refine ⟨?_, fun ⟨i, _⟩ => (hNoTree i).elim, fun _ _ _ _ ⟨i, _⟩ => (hNoTree i).elim⟩
    let j0 : Fin F.m := ⟨0, by omega⟩
    have hAll : ∀ j : Fin F.m, j = j0 := fun j => Fin.ext (by simp only [j0]; omega)
    have hCov : CoversCircle R 1 (F.extComp j0) := by
      intro Q hQ
      obtain ⟨p, hp, hd⟩ := F.ext_covers Q hQ
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
      rw [hAll j] at hj
      exact ⟨p, hj, hd⟩
    have h31 := (exterior_rigidity R hR (F.extComp j0) ⟨F.ext_compact j0, F.ext_connected j0, hCov⟩
      (fun z hz => (F.ext_in_annulus j0 hz).2) (F.ext_finite j0)).1
    have hTot : F.totalLen = H1Real (F.extComp j0) := by
      unfold FiniteForest.totalLen
      rw [Finset.univ_eq_empty (α := Fin F.r), Finset.sum_empty, mul_zero, add_zero]
      exact Finset.sum_eq_single_of_mem j0 (Finset.mem_univ _) (fun j _ hj => (hj (hAll j)).elim)
    rw [hTot]; exact h31

/-! ### Lemma 6.2: no two outer parts -/

/-- `η₂(R, ψ_min)` is positive. -/
lemma etaTwoComp_pos {R ψmin : ℝ} (hR : 1 < R) (h0 : 0 < ψmin) (h1 : ψmin ≤ Real.pi / 2) :
    0 < etaTwoComp R ψmin := by
  have h2 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  exact lt_min (lt_min (G1_pos hR) (by linarith))
    (lt_min (Proofs.thm_5_3_lambda_star_props.2.2.1 ψmin h0 h1).1 (by norm_num))

/-- Step 4 of Lemma 6.2: two end parts whose reaches over the chord add up to `2ψ₁`, together with the chord. -/
lemma two_comp_core {R ψ₁ ψmin θ1m θ1p θ2m θ2p : ℝ} (hR : 1 < R) (hψmin0 : 0 < ψmin) (hψmin : ψmin ≤ ψ₁)
    (hψ1 : ψ₁ ≤ Real.pi / 2) (h1m : 0 ≤ θ1m) (h1p0 : 0 ≤ θ1p) (h2m0 : 0 ≤ θ2m) (h2p : 0 ≤ θ2p)
    (hSum1 : θ1p + θ2m = 2 * ψ₁) (hSum2 : θ1m + θ2p = 2 * Real.pi - 2 * ψ₁) :
    horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤
      (R - 1) * (Lend θ1m θ1p R + Lend θ2p θ2m R + 2 * Real.sin ψ₁) := by
  have hρ : 0 < R - 1 := by linarith
  have hψmin_le : ψmin ≤ Real.pi / 2 := le_trans hψmin hψ1
  have h1ppi : θ1p ≤ Real.pi := by linarith
  have h2mpi : θ2m ≤ Real.pi := by linarith
  have hE1 := Proofs.thm_5_2_R_elim.2.2 R θ1m θ1p hR h1m h1p0 h1ppi
  have hE2 := Proofs.thm_5_2_R_elim.2.2 R θ2p θ2m hR h2p h2m0 h2mpi
  have hHLen := horseshoeLen_add_G1 hR
  -- The core: `etaTwoComp R ψmin ≤ LambdaStar θ1p + LambdaStar θ2m + 2 * Real.sin ψ₁ - 2 * ψ₁`
  have hCore : etaTwoComp R ψmin ≤ LambdaStar θ1p + LambdaStar θ2m + 2 * Real.sin ψ₁ - 2 * ψ₁ := by
    -- For the `max > π/2` branch: `1 ≤ 2 sin(π/4 + x/2) - sin x` on `[0, π/2]`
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
      have hLS1 : LambdaStar θ1p = θ1p + 1 - Real.pi / 2 := (Proofs.thm_5_3_lambda_star_props.1 θ1p (le_of_lt hBig1) h1ppi).1
      have hLS2 : θ2m - Real.sin θ2m ≤ LambdaStar θ2m := LambdaStar_ge_sub_sin h2m0 h2m_lt
      have hsin_ge : Real.sin (Real.pi / 4 + θ2m / 2) ≤ Real.sin ψ₁ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 (by linarith)
      have hAux := hHalfPiAux θ2m h2m0 h2m_lt
      have h429 : etaTwoComp R ψmin ≤ 429 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [pi_lt_31415927]
    · by_cases hBig2 : Real.pi / 2 < θ2m
      · have h1p_lt : θ1p ≤ Real.pi / 2 := by linarith
        have hLS2 : LambdaStar θ2m = θ2m + 1 - Real.pi / 2 := (Proofs.thm_5_3_lambda_star_props.1 θ2m (le_of_lt hBig2) h2mpi).1
        have hLS1 : θ1p - Real.sin θ1p ≤ LambdaStar θ1p := LambdaStar_ge_sub_sin h1p0 h1p_lt
        have hsin_ge : Real.sin (Real.pi / 4 + θ1p / 2) ≤ Real.sin ψ₁ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 (by linarith)
        have hAux := hHalfPiAux θ1p h1p0 h1p_lt
        have h429 : etaTwoComp R ψmin ≤ 429 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [pi_lt_31415927]
      · push Not at hBig1 hBig2
        -- Both `θ1p, θ2m ∈ [0, π/2]`: `sin θ1p + sin θ2m ≤ 2 sin ψ₁` (concavity of `sin`),
        -- and `max θ1p θ2m ≥ ψ₁ ≥ ψmin > 0` gives `etaEnd ψmin`
        have hSinSum : Real.sin θ1p + Real.sin θ2m ≤ 2 * Real.sin ψ₁ := by
          have hId : Real.sin θ1p + Real.sin θ2m = 2 * Real.sin ((θ1p + θ2m) / 2) * Real.cos ((θ1p - θ2m) / 2) :=
            Real.sin_add_sin θ1p θ2m
          rw [hId, show (θ1p + θ2m) / 2 = ψ₁ by linarith]
          have hsin_nn : 0 ≤ Real.sin ψ₁ := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
          nlinarith [Real.cos_le_one ((θ1p - θ2m) / 2)]
        have hEtaLe : etaTwoComp R ψmin ≤ etaEnd ψmin := le_trans (min_le_right _ _) (min_le_left _ _)
        rcases le_total θ1p θ2m with hle | hle
        · have h2m_ge : ψmin ≤ θ2m := by linarith
          have h1 := LambdaStar_ge_sub_sin h1p0 hBig1
          have h2 := (Proofs.thm_5_3_lambda_star_props.2.2.1 θ2m (lt_of_lt_of_le hψmin0 h2m_ge) hBig2).2
          have hMono := Proofs.thm_5_3_lambda_star_props.2.2.2.1.monotoneOn ⟨hψmin0, hψmin_le⟩ ⟨lt_of_lt_of_le hψmin0 h2m_ge, hBig2⟩ h2m_ge
          linarith
        · have h1p_ge : ψmin ≤ θ1p := by linarith
          have h2 := LambdaStar_ge_sub_sin h2m0 hBig2
          have h1 := (Proofs.thm_5_3_lambda_star_props.2.2.1 θ1p (lt_of_lt_of_le hψmin0 h1p_ge) hBig1).2
          have hMono := Proofs.thm_5_3_lambda_star_props.2.2.2.1.monotoneOn ⟨hψmin0, hψmin_le⟩ ⟨lt_of_lt_of_le hψmin0 h1p_ge, hBig1⟩ h1p_ge
          linarith
  have hMul : (R - 1) * (2 * Real.pi - G1 R + etaTwoComp R ψmin) ≤
      (R - 1) * (Lend θ1m θ1p R + Lend θ2p θ2m R + 2 * Real.sin ψ₁) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hρ)
    unfold G1; linarith
  linarith

/-- A connected set of finite length is at least as long as the distance of two of its points. -/
lemma dist_le_H1Real {T : Set ℂ} (hT : IsConnected T) (hfin : H1 T ≠ ⊤) {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) :
    dist a b ≤ H1Real T := by
  have hLip : LipschitzWith 1 (fun z : ℂ => dist a z) := LipschitzWith.dist_right a
  have hIcc : Set.Icc 0 (dist a b) ⊆ (fun z : ℂ => dist a z) '' T :=
    (hT.isPreconnected.image _ hLip.continuous.continuousOn).Icc_subset ⟨a, ha, dist_self a⟩ ⟨b, hb, rfl⟩
  have h1 := hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) T
  simp only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] at h1
  have h2 : ENNReal.ofReal (dist a b) ≤ H1 T := by
    calc ENNReal.ofReal (dist a b) = MeasureTheory.volume (Set.Icc 0 (dist a b)) := by
          rw [Real.volume_Icc, sub_zero]
      _ = MeasureTheory.Measure.hausdorffMeasure 1 (Set.Icc 0 (dist a b)) := by
          rw [MeasureTheory.hausdorffMeasure_real]
      _ ≤ _ := MeasureTheory.measure_mono hIcc
      _ ≤ H1 T := h1
  have h3 := ENNReal.toReal_mono hfin h2
  rwa [ENNReal.toReal_ofReal dist_nonneg] at h3

/-- The lengths of two disjoint compact sets and of a third set that meets them in measure zero add up. -/
lemma H1Real_add_add_le {S C₁ C₂ T : Set ℂ} (hFin : H1 S ≠ ⊤) (hC1 : IsCompact C₁) (hC2 : IsCompact C₂)
    (h1 : C₁ ⊆ S) (h2 : C₂ ⊆ S) (hT : T ⊆ S) (hDisj : Disjoint C₁ C₂) (hzero : H1 (T ∩ (C₁ ∪ C₂)) = 0) :
    H1Real C₁ + H1Real C₂ + H1Real T ≤ H1Real S := by
  have hne : ∀ A : Set ℂ, A ⊆ S → H1 A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono hA)
  have hmeas : MeasurableSet (C₁ ∪ C₂) := hC1.measurableSet.union hC2.measurableSet
  have hU : H1 (C₁ ∪ C₂) = H1 C₁ + H1 C₂ := MeasureTheory.measure_union hDisj hC2.measurableSet
  have hTd : H1 (T \ (C₁ ∪ C₂)) = H1 T := by
    have h : H1 (T ∩ (C₁ ∪ C₂)) + H1 (T \ (C₁ ∪ C₂)) = H1 T := MeasureTheory.measure_inter_add_sdiff T hmeas
    rwa [hzero, zero_add] at h
  have hAll : H1 ((C₁ ∪ C₂) ∪ T \ (C₁ ∪ C₂)) = H1 (C₁ ∪ C₂) + H1 (T \ (C₁ ∪ C₂)) :=
    MeasureTheory.measure_union' Set.disjoint_sdiff_right hmeas
  have hle : H1 C₁ + H1 C₂ + H1 T ≤ H1 S := by
    rw [← hU, ← hTd, ← hAll]
    exact MeasureTheory.measure_mono
      (Set.union_subset (Set.union_subset h1 h2) (Set.sdiff_subset.trans hT))
  have h := ENNReal.toReal_mono hFin hle
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne _ h1, hne _ h2⟩) (hne _ hT),
    ENNReal.toReal_add (hne _ h1) (hne _ h2)] at h

/-- A point of the lift over a point of the inner circle has radius one. -/
lemma lift_attachment {R : ℝ} (hR : 1 < R) {X : ℝ × ℝ} (hX : InOtildeOne X)
    (h : ‖(R - 1) • projExt X‖ = R - 1) : X = (1, X.2) ∧ (R - 1) • projExt X = (R - 1) • unitPt X.2 := by
  have hρ : 0 < R - 1 := by linarith
  have hX1 : 1 ≤ X.1 := hX
  have h1 : X.1 = 1 := by
    rw [norm_smul, projExt, norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ,
      abs_of_pos (by linarith : 0 < X.1)] at h
    exact mul_left_cancel₀ hρ.ne' (by linarith)
  exact ⟨Prod.ext h1 rfl, by rw [projExt, h1, one_smul]⟩

/-- **Lemma 6.2 (no two outer parts)**, with the excess `ρ η₂(R, ψ_min)`. -/
theorem no_two_comp
    (R : ℝ) (hR : 1 < R) (S C₁ C₂ T : Set ℂ)
    (_hS : IsCompetitor R 1 S) (hSsub : S ⊆ closedDisk R) (hFin : H1 S ≠ ⊤)
    (hC1_comp : IsCompact C₁) (hC1_conn : IsConnected C₁) (hC1_sub : C₁ ⊆ S ∩ omegaExt (R - 1))
    (hC2_comp : IsCompact C₂) (hC2_conn : IsConnected C₂) (hC2_sub : C₂ ⊆ S ∩ omegaExt (R - 1))
    (hDisj : Disjoint C₁ C₂) (hCov : CoversCircle R 1 (C₁ ∪ C₂))
    (hT_conn : IsConnected T) (hT_sub : T ⊆ S ∩ closedDisk (R - 1)) (hT_zero : H1 (T ∩ (C₁ ∪ C₂)) = 0)
    (u₁ u₂ : ℂ) (hu₁ : u₁ ∈ C₁ ∩ T ∩ circleSet (R - 1)) (hu₂ : u₂ ∈ C₂ ∩ T ∩ circleSet (R - 1)) :
    horseshoeLen R 1 < H1Real S ∧
    ∀ ψ₁ ψmin : ℝ, 0 < ψmin → ψmin ≤ ψ₁ → ψ₁ ≤ Real.pi / 2 → dist u₁ u₂ = 2 * (R - 1) * Real.sin ψ₁ →
      0 < etaTwoComp R ψmin ∧ horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real S := by
  have hρ : 0 < R - 1 := by linarith
  have hsub1 : C₁ ⊆ closedDisk R ∩ omegaExt (R - 1) := fun z hz => ⟨hSsub (hC1_sub hz).1, (hC1_sub hz).2⟩
  have hsub2 : C₂ ⊆ closedDisk R ∩ omegaExt (R - 1) := fun z hz => ⟨hSsub (hC2_sub hz).1, (hC2_sub hz).2⟩
  have hS1 : C₁ ⊆ S := fun z hz => (hC1_sub hz).1
  have hS2 : C₂ ⊆ S := fun z hz => (hC2_sub hz).1
  have hST : T ⊆ S := fun z hz => (hT_sub hz).1
  have hFin1 : H1 C₁ ≠ ⊤ := ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono hS1)
  have hFin2 : H1 C₂ ≠ ⊤ := ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono hS2)
  have hFinT : H1 T ≠ ⊤ := ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono hST)
  have hLen := H1Real_add_add_le hFin hC1_comp hC2_comp hS1 hS2 hST hDisj hT_zero
  have hTlen := dist_le_H1Real hT_conn hFinT hu₁.1.2 hu₂.1.2
  have hn1 : ‖u₁‖ = R - 1 := by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hu₁.2
  have hn2 : ‖u₂‖ = R - 1 := by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hu₂.2
  have hnn1 : 0 ≤ H1Real C₁ := ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ H1Real C₂ := ENNReal.toReal_nonneg
  have hMain : ∀ ψ₁ ψmin : ℝ, 0 < ψmin → ψmin ≤ ψ₁ → ψ₁ ≤ Real.pi / 2 →
      dist u₁ u₂ = 2 * (R - 1) * Real.sin ψ₁ →
      0 < etaTwoComp R ψmin ∧ horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real S := by
    intro ψ₁ ψmin h0 h01 h1 hd
    refine ⟨etaTwoComp_pos hR h0 (h01.trans h1), le_trans ?_ hLen⟩
    rw [hd] at hTlen
    have hsin : Real.sin ψmin ≤ Real.sin ψ₁ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h01
    have hsin0 : 0 ≤ Real.sin ψmin := Real.sin_nonneg_of_mem_Icc ⟨h0.le, by linarith [Real.pi_pos]⟩
    have hTnn : 0 ≤ (R - 1) * Real.sin ψ₁ := mul_nonneg hρ.le (by linarith)
    have hEtaG : (R - 1) * etaTwoComp R ψmin ≤ (R - 1) * G1 R :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hρ.le
    have hEtaS : (R - 1) * etaTwoComp R ψmin ≤ (R - 1) * (2 * Real.sin ψ₁) :=
      mul_le_mul_of_nonneg_left (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)) hρ.le
    -- One part goes around:
    by_cases hm1 : ∃ φ₀ : ℝ, ∀ z ∈ C₁, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀
    swap
    · push Not at hm1
      linarith [H1Real_ge_of_goes_around hR (fun z hz => (hsub1 hz).2) hFin1 hm1]
    by_cases hm2 : ∃ φ₀ : ℝ, ∀ z ∈ C₂, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀
    swap
    · push Not at hm2
      linarith [H1Real_ge_of_goes_around hR (fun z hz => (hsub2 hz).2) hFin2 hm2]
    -- One part covers alone:
    by_cases hc1 : CoversCircle R 1 C₁
    · linarith [(exterior_rigidity R hR C₁ ⟨hC1_comp, hC1_conn, hc1⟩ (fun z hz => (hsub1 hz).2) hFin1).1]
    by_cases hc2 : CoversCircle R 1 C₂
    · linarith [(exterior_rigidity R hR C₂ ⟨hC2_comp, hC2_conn, hc2⟩ (fun z hz => (hsub2 hz).2) hFin2).1]
    -- Two parts in cyclic order:
    let D : Fin 2 → Set ℂ := ![C₁, C₂]
    have hOther : ∀ j j' : Fin 2, j' ∈ Finset.univ.erase j → j' = 1 - j := by decide
    obtain ⟨c, K, ψ, _, hbij, hKper, hψper, hK, hatt, hattlt, hdisk, _⟩ :=
      exists_cyclic_order hR (m := 2) le_rfl (D := D)
        (Fin.forall_fin_two.2 ⟨hC1_comp, hC2_comp⟩) (Fin.forall_fin_two.2 ⟨hC1_conn, hC2_conn⟩)
        (Fin.forall_fin_two.2 ⟨hsub1, hsub2⟩) (Fin.forall_fin_two.2 ⟨hFin1, hFin2⟩)
        (by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hDisj
          · exact hDisj.symm
          · exact (hij rfl).elim)
        (by
          intro Q hQ
          obtain ⟨p, hp | hp, hpd⟩ := hCov Q hQ
          · exact ⟨p, Set.mem_iUnion.2 ⟨0, hp⟩, hpd⟩
          · exact ⟨p, Set.mem_iUnion.2 ⟨1, hp⟩, hpd⟩)
        (Fin.forall_fin_two.2 ⟨fun h => hc2 fun Q hQ => by
            obtain ⟨p, hp, hpd⟩ := h Q hQ
            obtain ⟨j', hj', hp'⟩ := Set.mem_iUnion₂.1 hp
            rw [hOther _ _ hj'] at hp'
            exact ⟨p, hp', hpd⟩, fun h => hc1 fun Q hQ => by
            obtain ⟨p, hp, hpd⟩ := h Q hQ
            obtain ⟨j', hj', hp'⟩ := Set.mem_iUnion₂.1 hp
            rw [hOther _ _ hj'] at hp'
            exact ⟨p, hp', hpd⟩⟩)
        (Fin.forall_fin_two.2 ⟨hm1, hm2⟩)
        (Fin.forall_fin_two.2 ⟨⟨u₁, hu₁.1.1, hn1⟩, ⟨u₂, hu₂.1.1, hn2⟩⟩)
    -- The bound for two consecutive parts whose attachments have the angle distance `2ψ₁`:
    have hKey : ∀ (i : ℤ) (p q : ℝ), ((1 : ℝ), p) ∈ K i → ((1 : ℝ), q) ∈ K (i + 1) → q - p = 2 * ψ₁ →
        horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real C₁ + H1Real C₂ + H1Real T := by
      intro i p q hp hq hpq
      obtain ⟨_, hconn, hIn, _, hcov, _⟩ := hK i
      obtain ⟨_, hconn', hIn', _, hcov', _⟩ := hK (i + 1)
      obtain ⟨hdi, hdi'⟩ := hdisk i
      obtain ⟨hdj, ⟨Y, hY, hYd⟩⟩ := hdisk (i + 1)
      rw [add_sub_cancel_right] at hYd
      obtain ⟨X, hX, hXd⟩ := hdi
      have hψ2 : ψ (i + 1) = ψ (i - 1) + 2 * Real.pi := by
        rw [← hψper (i - 1)]; congr 1; omega
      have hB1 := Cover.end_bound hR (fun X hX => (hIn X hX).1) hconn hcov hp hdi'
        ⟨X, hX, Cover.inHalfPlaneExt_of_inDiskExt hR hXd⟩
      have hB2 := Cover.end_bound_mirror hR (fun X hX => (hIn' X hX).1) hconn' hcov' hq
        ⟨Y, hY, Cover.inHalfPlaneExt_of_inDiskExt hR hYd⟩ hdj
      have ha1 := hatt i p hp
      have ha2 := hatt (i + 1) q hq
      rw [add_sub_cancel_right] at ha2
      have hCore := two_comp_core (θ1m := p - ψ (i - 1)) (θ1p := ψ i - p) (θ2m := q - ψ i) (θ2p := ψ (i + 1) - q)
        hR h0 h01 h1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      have hSumD : H1Real (D (c i)) + H1Real (D (c (i + 1))) = H1Real C₁ + H1Real C₂ := by
        have h := (hbij i).sum_comp (fun j => H1Real (D j))
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
        simpa [D] using h
      have hMul := mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) hρ.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hρ.ne', hSumD] at hMul
      linarith
    -- The two attachments:
    obtain ⟨j₁, hj₁⟩ := (hbij 0).2 0
    set i₁ : ℤ := 0 + (j₁ : ℕ)
    have hc0 : c i₁ = 0 := hj₁
    have hc1' : c (i₁ + 1) = 1 := by
      have hne : c (i₁ + 1) ≠ c i₁ := by
        intro h
        have h' : (1 : Fin 2) = 0 := (hbij i₁).1 (by simpa using h)
        exact absurd h' (by decide)
      rw [hc0] at hne
      revert hne; generalize c (i₁ + 1) = x; revert x; decide
    obtain ⟨X₁, hX₁, hXu₁⟩ : u₁ ∈ (fun X => (R - 1) • projExt X) '' K i₁ := by
      rw [(hK i₁).2.2.2.1, hc0]; exact hu₁.1.1
    obtain ⟨X₂, hX₂, hXu₂⟩ : u₂ ∈ (fun X => (R - 1) • projExt X) '' K (i₁ + 1) := by
      rw [(hK (i₁ + 1)).2.2.2.1, hc1']; exact hu₂.1.1
    dsimp only at hXu₁ hXu₂
    obtain ⟨hp, hup⟩ := lift_attachment hR ((hK i₁).2.2.1 X₁ hX₁).1 (by rw [hXu₁, hn1])
    obtain ⟨hq, huq⟩ := lift_attachment hR ((hK (i₁ + 1)).2.2.1 X₂ hX₂).1 (by rw [hXu₂, hn2])
    rw [hp] at hX₁; rw [hq] at hX₂
    rw [hXu₁] at hup; rw [hXu₂] at huq
    set p := X₁.2
    set q := X₂.2
    have hp' : ((1 : ℝ), p + 2 * Real.pi) ∈ K (i₁ + 1 + 1) := by
      rw [show i₁ + 1 + 1 = i₁ + ((2 : ℕ) : ℤ) by omega, hKper i₁]
      exact ⟨(1, p), hX₁, rfl⟩
    have hpq := hattlt i₁ p q hX₁ hX₂
    have hqp := hattlt (i₁ + 1) q (p + 2 * Real.pi) hX₂ hp'
    have hsinx : Real.sin ((q - p) / 2) = Real.sin ψ₁ := by
      rw [hup, huq, dist_smul₀, dist_unitPt_eq, Real.norm_eq_abs, abs_of_pos hρ,
        show (p - q) / 2 = -((q - p) / 2) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)] at hd
      exact mul_left_cancel₀ (mul_pos two_pos hρ).ne' (by linarith)
    have hψmem : ψ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], h1⟩
    rcases le_total ((q - p) / 2) (Real.pi / 2) with hx | hx
    · have := Real.injOn_sin ⟨by linarith [Real.pi_pos], hx⟩ hψmem hsinx
      exact hKey i₁ p q hX₁ hX₂ (by linarith)
    · rw [← Real.sin_pi_sub] at hsinx
      have := Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩ hψmem hsinx
      exact hKey (i₁ + 1) q (p + 2 * Real.pi) hX₂ hp' (by linarith)
  refine ⟨?_, hMain⟩
  have hdpos : 0 < dist u₁ u₂ := dist_pos.2 fun h => Set.disjoint_left.1 hDisj hu₁.1.1 (h ▸ hu₂.1.1)
  have hdle : dist u₁ u₂ ≤ 2 * (R - 1) := by
    have := dist_le_norm_add_norm u₁ u₂; linarith
  have hx0 : 0 < dist u₁ u₂ / (2 * (R - 1)) := div_pos hdpos (by linarith)
  have hx1 : dist u₁ u₂ / (2 * (R - 1)) ≤ 1 := (div_le_one (by linarith)).2 hdle
  have h := hMain (Real.arcsin (dist u₁ u₂ / (2 * (R - 1)))) _ (Real.arcsin_pos.2 hx0) le_rfl
    (Real.arcsin_le_pi_div_two _) (by
      rw [Real.sin_arcsin (by linarith) hx1, mul_div_cancel₀ _ (mul_pos two_pos hρ).ne'])
  linarith [h.2, mul_pos hρ h.1]

end MPSHorseshoe.Forest
end
