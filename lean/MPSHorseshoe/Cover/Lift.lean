/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lifting a planar set that misses a ray, and the angles it covers

`ρ = R - 1`. The lift of `z` has the coordinates `(‖z‖ / ρ, angle of z)` with the angle in `(φ₀, φ₀ + 2π)`.
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs

/-- Lift of a planar point to the cover, with angle in `(φ₀, φ₀ + 2π]`. -/
noncomputable def liftPt (R φ₀ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (‖z‖ / (R - 1), φ₀ + Real.pi + Complex.arg (z * unitPt (-(φ₀ + Real.pi))))

/-- Largest angle distance at which a point of the cover with radius `s` still lies in a covering disk. -/
noncomputable def coverWidth (R s : ℝ) : ℝ :=
  Real.arccos ((s ^ 2 + 2 * R1Val R - 1) / (2 * s * R1Val R))

/-- Bounds for the covering width, together with its cosine formula. -/
private lemma coverWidth_properties {R s : ℝ} (hR : 1 < R)
    (h1 : 1 ≤ s) (h2 : s ≤ R1Val R) :
    0 ≤ coverWidth R s ∧
      coverWidth R s ≤ alphaStar R 1 ∧
      Real.cos (coverWidth R s) =
        (s ^ 2 + 2 * R1Val R - 1) / (2 * s * R1Val R) := by
  let r : ℝ := R1Val R
  let q : ℝ := (s ^ 2 + 2 * r - 1) / (2 * s * r)
  have hr : 1 < r := R1Val_gt_one hR
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one h1
  have hsupper : s ≤ r := h2
  have hd : 0 < 2 * s * r :=
    mul_pos (mul_pos (by norm_num) hs0) hr0
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    apply div_nonneg
    · nlinarith only [sq_nonneg s, hr]
    · exact hd.le
  have hprod : 0 ≤ (s - 1) * (2 * r - 1 - s) :=
    mul_nonneg (sub_nonneg.mpr h1) (by linarith only [hr, hsupper])
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    apply (div_le_iff₀ hd).2
    nlinarith only [hprod]
  have hqlo : 1 / r ≤ q := by
    have hnonneg : 0 ≤ ((s - 1) ^ 2 + 2 * (r - 1)) * r :=
      mul_nonneg (by nlinarith only [sq_nonneg (s - 1), hr]) hr0.le
    dsimp only [q]
    apply (div_le_div_iff₀ hr0 hd).2
    nlinarith only [hnonneg]
  have hw0 : 0 ≤ coverWidth R s := Real.arccos_nonneg _
  have hwpi : coverWidth R s ≤ Real.pi := Real.arccos_le_pi _
  have hwcos : Real.cos (coverWidth R s) = q := by
    change Real.cos (Real.arccos q) = q
    exact Real.cos_arccos (by linarith only [hq0]) hq1
  have ha0 : 0 ≤ alphaStar R 1 := (alphaStar_pos hR).le
  have hapi : alphaStar R 1 ≤ Real.pi := by
    linarith [alphaStar_lt_half_pi hR, Real.pi_pos]
  have hwa : coverWidth R s ≤ alphaStar R 1 := by
    by_contra hnot
    have hc : Real.cos (coverWidth R s) < Real.cos (alphaStar R 1) :=
      Real.strictAntiOn_cos ⟨ha0, hapi⟩ ⟨hw0, hwpi⟩ (lt_of_not_ge hnot)
    rw [hwcos, cos_alphaStar_eq_inv_R1 hR] at hc
    exact (not_lt_of_ge hqlo) hc
  exact ⟨hw0, hwa, hwcos⟩

/-- A cosine superlevel set is a union of intervals centered at integer multiples of `2π`. -/
private lemma cos_le_iff_exists_int_abs {a t : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) :
    Real.cos a ≤ Real.cos t ↔
      ∃ k : ℤ, |t - 2 * Real.pi * k| ≤ a := by
  constructor
  · intro hcos
    let b : ℝ := Real.arccos (Real.cos t)
    have hb0 : 0 ≤ b := Real.arccos_nonneg _
    have hbpi : b ≤ Real.pi := Real.arccos_le_pi _
    have hbt : Real.cos b = Real.cos t :=
      Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)
    have hba : b ≤ a := by
      by_contra hnot
      have hlt : Real.cos b < Real.cos a :=
        Real.strictAntiOn_cos ⟨ha0, hapi⟩ ⟨hb0, hbpi⟩ (lt_of_not_ge hnot)
      rw [hbt] at hlt
      exact (not_lt_of_ge hcos) hlt
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hbt
    · refine ⟨k, ?_⟩
      have heq : t - 2 * Real.pi * (k : ℝ) = b := by
        rw [hk]
        ring
      rw [heq, abs_of_nonneg hb0]
      exact hba
    · refine ⟨k, ?_⟩
      have heq : t - 2 * Real.pi * (k : ℝ) = -b := by
        rw [hk]
        ring
      rw [heq, abs_neg, abs_of_nonneg hb0]
      exact hba
  · rintro ⟨k, hk⟩
    have hperiod :
        Real.cos (t - 2 * Real.pi * (k : ℝ)) = Real.cos t := by
      apply Real.cos_eq_cos_iff.mpr
      refine ⟨k, Or.inl ?_⟩
      ring
    have hc :
        Real.cos a ≤ Real.cos |t - 2 * Real.pi * (k : ℝ)| :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hk.trans hapi⟩ ⟨ha0, hapi⟩ hk
    simpa only [Real.cos_abs, hperiod] using hc

/-- Addition of arguments corresponds to multiplication of unit points. -/
private lemma lift_unitPt_add (a b : ℝ) :
    unitPt (a + b) = unitPt a * unitPt b := by
  apply Complex.ext
  · simp only [Complex.mul_re, unitPt_re, unitPt_im]
    exact Real.cos_add a b
  · simp only [Complex.mul_im, unitPt_re, unitPt_im]
    rw [Real.sin_add]
    ring

/-- Polar reconstruction using the complex argument. -/
private lemma lift_polar (z : ℂ) : ‖z‖ • unitPt (Complex.arg z) = z := by
  apply Complex.ext
  · simpa [unitPt] using Complex.norm_mul_cos_arg z
  · simpa [unitPt] using Complex.norm_mul_sin_arg z

/-- The rotated argument used by the lift reconstructs the original point. -/
private lemma lift_angle_reconstruct (φ₀ : ℝ) (z : ℂ) :
    ‖z‖ • unitPt
      (φ₀ + Real.pi + Complex.arg (z * unitPt (-(φ₀ + Real.pi)))) = z := by
  let a : ℝ := φ₀ + Real.pi
  let w : ℂ := z * unitPt (-a)
  have hn : ‖w‖ = ‖z‖ := by
    dsimp only [w]
    rw [norm_mul, norm_unitPt, mul_one]
  have hu : unitPt a * unitPt (-a) = (1 : ℂ) := by
    rw [← lift_unitPt_add, add_neg_cancel]
    apply Complex.ext <;> norm_num [unitPt]
  change ‖z‖ • unitPt (a + Complex.arg w) = z
  calc
    ‖z‖ • unitPt (a + Complex.arg w) =
        unitPt a * (‖w‖ • unitPt (Complex.arg w)) := by
          rw [lift_unitPt_add, hn, mul_smul_comm]
    _ = unitPt a * w := by rw [lift_polar]
    _ = z := by
      dsimp only [w]
      calc
        unitPt a * (z * unitPt (-a)) =
            z * (unitPt a * unitPt (-a)) := by ring
        _ = z := by rw [hu, mul_one]

/-- Scaling the projection of a lifted point recovers the point. -/
private lemma liftPt_reconstruct {R : ℝ} (hR : 1 < R) (φ₀ : ℝ) (z : ℂ) :
    (R - 1) • projExt (liftPt R φ₀ z) = z := by
  have hρ : 0 < R - 1 := sub_pos.mpr hR
  have hscale : (R - 1) * (‖z‖ / (R - 1)) = ‖z‖ := by
    field_simp [ne_of_gt hρ] <;> ring
  change (R - 1) •
    ((‖z‖ / (R - 1)) •
      unitPt (φ₀ + Real.pi + Complex.arg (z * unitPt (-(φ₀ + Real.pi))))) = z
  rw [smul_smul, hscale]
  exact lift_angle_reconstruct φ₀ z

/-- A compact planar set of finite length outside `B_ρ(0)` that misses a ray lifts to a compact connected subset
    `K` of the cover: `K` projects onto it, points with the same projection are equal, and `K` has small covers for
    the length divided by `ρ`. -/
theorem exists_lift {R : ℝ} (hR : 1 < R) {C : Set ℂ} (hC : IsCompact C) (hCc : IsConnected C)
    (hsub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) (hfin : H1 C ≠ ⊤) {φ₀ : ℝ}
    (hmiss : ∀ z ∈ C, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ IsConnected K ∧
      (∀ X ∈ K, InOtildeOne X ∧ X.1 ≤ R1Val R ∧ φ₀ < X.2 ∧ X.2 < φ₀ + 2 * Real.pi) ∧
      (fun X => (R - 1) • projExt X) '' K = C ∧
      HasSmallCovers dExt K (H1Real C / (R - 1)) := by
  have hρ : 0 < R - 1 := sub_pos.mpr hR
  have hnorm : ∀ z ∈ C, R - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
    intro z hz
    rcases hsub hz with ⟨hzR, hzρ⟩
    constructor
    · simpa only [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball,
        dist_zero_right, not_lt] using hzρ
    · simpa only [closedDisk, Metric.mem_closedBall, dist_zero_right] using hzR
  have hslit : ∀ z ∈ C,
      z * unitPt (-(φ₀ + Real.pi)) ∈ Complex.slitPlane := by
    intro z hz
    have hnpos : 0 < ‖z‖ := lt_of_lt_of_le hρ (hnorm z hz).1
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hnpos)
    have hu0 : unitPt (-(φ₀ + Real.pi)) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_unitPt]
      norm_num
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_, mul_ne_zero hz0 hu0⟩
    intro harg
    have hrec := lift_angle_reconstruct φ₀ z
    rw [harg] at hrec
    have hfull :
        unitPt (φ₀ + Real.pi + Real.pi) = unitPt φ₀ := by
      apply Complex.ext <;> simp [unitPt, Real.cos_add, Real.sin_add]
    rw [hfull] at hrec
    apply hmiss z hz
    change ((R - 1) / ‖z‖) • z = (R - 1) • unitPt φ₀
    calc
      ((R - 1) / ‖z‖) • z =
          ((R - 1) / ‖z‖) • (‖z‖ • unitPt φ₀) :=
        congrArg (fun w : ℂ => ((R - 1) / ‖z‖) • w) hrec.symm
      _ = (R - 1) • unitPt φ₀ := by
        rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hnpos)]
  have hf : ContinuousOn (liftPt R φ₀) C := by
    unfold liftPt
    refine (continuous_norm.continuousOn.div_const (R - 1)).prodMk ?_
    exact continuousOn_const.add
      (Complex.continuousOn_arg.comp
        (continuous_id.mul continuous_const).continuousOn hslit)
  have hcoords : ∀ z ∈ C,
      InOtildeOne (liftPt R φ₀ z) ∧
        (liftPt R φ₀ z).1 ≤ R1Val R ∧
        φ₀ < (liftPt R φ₀ z).2 ∧
        (liftPt R φ₀ z).2 < φ₀ + 2 * Real.pi := by
    intro z hz
    have hlo := Complex.neg_pi_lt_arg (z * unitPt (-(φ₀ + Real.pi)))
    have hhi :
        Complex.arg (z * unitPt (-(φ₀ + Real.pi))) < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (hslit z hz))
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 ≤ ‖z‖ / (R - 1)
      apply (le_div_iff₀ hρ).2
      simpa only [one_mul] using (hnorm z hz).1
    · change ‖z‖ / (R - 1) ≤ R / (R - 1)
      exact div_le_div_of_nonneg_right (hnorm z hz).2 hρ.le
    · change φ₀ <
        φ₀ + Real.pi + Complex.arg (z * unitPt (-(φ₀ + Real.pi)))
      linarith only [hlo]
    · change
        φ₀ + Real.pi + Complex.arg (z * unitPt (-(φ₀ + Real.pi))) <
          φ₀ + 2 * Real.pi
      linarith only [hhi]
  have hproj : ∀ z : ℂ, (R - 1) • projExt (liftPt R φ₀ z) = z :=
    liftPt_reconstruct hR φ₀
  have hu : UniformContinuousOn (fun z : ℂ => (liftPt R φ₀ z).2) C :=
    hC.uniformContinuousOn_of_continuous (continuous_snd.comp_continuousOn hf)
  have hloc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ δ →
        dExt (liftPt R φ₀ x) (liftPt R φ₀ y) ≤
          (1 / (R - 1) + η) * dist x y := by
    intro η hη
    obtain ⟨θ₀, hθ₀, hmetric⟩ :=
      dExt_le_mul_dist (η := η * (R - 1)) (mul_pos hη hρ)
    obtain ⟨δ, hδ, hclose⟩ :=
      (Metric.uniformContinuousOn_iff_le.mp hu) θ₀ hθ₀
    refine ⟨δ, hδ, ?_⟩
    intro x hx y hy hxy
    have hangle :
        |(liftPt R φ₀ x).2 - (liftPt R φ₀ y).2| ≤ θ₀ := by
      rw [← Real.dist_eq]
      apply hclose <;> assumption
    have hmetric' :=
      hmetric (liftPt R φ₀ x) (liftPt R φ₀ y)
        (hcoords x hx).1 (hcoords y hy).1 hangle
    have hdist :
        dist x y =
          (R - 1) * dist (projExt (liftPt R φ₀ x)) (projExt (liftPt R φ₀ y)) := by
      calc
        dist x y =
            dist ((R - 1) • projExt (liftPt R φ₀ x))
              ((R - 1) • projExt (liftPt R φ₀ y)) := by
          rw [hproj x, hproj y]
        _ = (R - 1) *
            dist (projExt (liftPt R φ₀ x)) (projExt (liftPt R φ₀ y)) := by
          rw [dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_eq_abs, abs_of_pos hρ, ← dist_eq_norm]
    calc
      dExt (liftPt R φ₀ x) (liftPt R φ₀ y) ≤
          (1 + η * (R - 1)) *
            dist (projExt (liftPt R φ₀ x)) (projExt (liftPt R φ₀ y)) := hmetric'
      _ = (1 / (R - 1) + η) * dist x y := by
        rw [hdist]
        field_simp [ne_of_gt hρ] <;> ring
  have hcov :
      HasSmallCovers dExt (liftPt R φ₀ '' C) ((1 / (R - 1)) * H1Real C) :=
    (hasSmallCovers_of_H1 hC hfin).image
      (show 0 ≤ H1Real C from ENNReal.toReal_nonneg)
      (div_nonneg (by norm_num) hρ.le) hf hloc
  refine ⟨liftPt R φ₀ '' C, hC.image_of_continuousOn hf,
    hCc.image (liftPt R φ₀) hf, ?_, ?_, ?_⟩
  · rintro X ⟨z, hz, rfl⟩
    exact hcoords z hz
  · ext z
    constructor
    · rintro ⟨X, hX, hXz⟩
      rcases hX with ⟨w, hw, rfl⟩
      change (R - 1) • projExt (liftPt R φ₀ w) = z at hXz
      rw [hproj w] at hXz
      exact hXz ▸ hw
    · intro hz
      exact ⟨liftPt R φ₀ z, ⟨z, hz, rfl⟩, hproj z⟩
  · convert hcov using 1 <;> ring

/-- The point `R e^{iθ}` is within distance one of a planar point if and only if some lift of the angle `θ` lies within
    `coverWidth` of the angle of the lifted point. -/
theorem dist_le_one_iff {R : ℝ} (hR : 1 < R) {X : ℝ × ℝ} (h1 : 1 ≤ X.1) (h2 : X.1 ≤ R1Val R) (θ : ℝ) :
    dist ((R - 1) • projExt X) (R • unitPt θ) ≤ 1 ↔
      ∃ k : ℤ, |X.2 - (θ + 2 * Real.pi * k)| ≤ coverWidth R X.1 := by
  obtain ⟨hw0, _, hwcos⟩ := coverWidth_properties hR h1 h2
  have hwpi : coverWidth R X.1 ≤ Real.pi := Real.arccos_le_pi _
  have hρ : 0 < R - 1 := sub_pos.mpr hR
  have hρ2 : 0 < (R - 1) ^ 2 := by positivity
  have hs0 : 0 < X.1 := lt_of_lt_of_le zero_lt_one h1
  have hr0 : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
  have hden : 0 < 2 * X.1 * R1Val R :=
    mul_pos (mul_pos (by norm_num) hs0) hr0
  have hρR : (R - 1) * R1Val R = R := by
    dsimp only [R1Val]
    field_simp [ne_of_gt hρ] <;> ring
  have hρrel : (R - 1) * (R1Val R - 1) = 1 := by
    nlinarith only [hρR]
  have hbase : (R - 1) ^ 2 * (R1Val R - 1) ^ 2 = 1 := by
    calc
      (R - 1) ^ 2 * (R1Val R - 1) ^ 2 =
          ((R - 1) * (R1Val R - 1)) ^ 2 := by ring
      _ = 1 := by rw [hρrel]; norm_num
  have hscale :
      (R - 1) • projExt (R1Val R, θ) = R • unitPt θ := by
    change (R - 1) • (R1Val R • unitPt θ) = R • unitPt θ
    rw [smul_smul, hρR]
  let d : ℝ := dist ((R - 1) • projExt X) (R • unitPt θ)
  let e : ℝ :=
    X.1 ^ 2 + 2 * R1Val R - 1 -
      Real.cos (X.2 - θ) * (2 * X.1 * R1Val R)
  have hsq :
      d ^ 2 =
        (R - 1) ^ 2 *
          (X.1 ^ 2 + R1Val R ^ 2 -
            2 * X.1 * R1Val R * Real.cos (X.2 - θ)) := by
    dsimp only [d]
    rw [← hscale, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρ, mul_pow, norm_sub_projExt_sq]
  have hdiff : d ^ 2 - 1 = (R - 1) ^ 2 * e := by
    dsimp only [e]
    rw [hsq]
    nlinarith only [hbase]
  have hdist_iff :
      d ≤ 1 ↔
        (X.1 ^ 2 + 2 * R1Val R - 1) / (2 * X.1 * R1Val R) ≤
          Real.cos (X.2 - θ) := by
    rw [div_le_iff₀ hden]
    constructor
    · intro hdist
      have hd2 : d ^ 2 ≤ (1 : ℝ) ^ 2 :=
        (sq_le_sq₀ (show 0 ≤ d from dist_nonneg) (by norm_num)).2 hdist
      have hprod : (R - 1) ^ 2 * e ≤ (R - 1) ^ 2 * 0 := by
        nlinarith only [hdiff, hd2]
      have he : e ≤ 0 := by
        by_contra hnot
        have hepos : 0 < e := lt_of_not_ge hnot
        have hpos : 0 < (R - 1) ^ 2 * e := mul_pos hρ2 hepos
        linarith only [hprod, hpos]
      dsimp only [e] at he
      linarith only [he]
    · intro hnum
      have he : e ≤ 0 := by
        dsimp only [e]
        linarith only [hnum]
      have hprod : (R - 1) ^ 2 * e ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρ2.le he
      have hd2 : d ^ 2 ≤ (1 : ℝ) ^ 2 := by
        nlinarith only [hdiff, hprod]
      exact (sq_le_sq₀ (show 0 ≤ d from dist_nonneg) (by norm_num)).mp hd2
  change d ≤ 1 ↔ _
  rw [hdist_iff, ← hwcos]
  simpa only [sub_add_eq_sub_sub] using
    (cos_le_iff_exists_int_abs (t := X.2 - θ) hw0 hwpi)

/-- Within `coverWidth` the point lies in the lifted covering disk. -/
theorem inDiskExt_of_abs_le {R : ℝ} (hR : 1 < R) {X : ℝ × ℝ} (h1 : 1 ≤ X.1) (h2 : X.1 ≤ R1Val R) {θ : ℝ}
    (h : |X.2 - θ| ≤ coverWidth R X.1) : InDiskExt R θ X := by
  obtain ⟨hw0, hwalpha, hwcos⟩ := coverWidth_properties hR h1 h2
  refine ⟨h1, h.trans hwalpha, ?_⟩
  have hwpi : coverWidth R X.1 ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (coverWidth R X.1) ≤ Real.cos |X.2 - θ| :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, h.trans hwpi⟩ ⟨hw0, hwpi⟩ h
  rw [hwcos, Real.cos_abs] at hcos
  have hs0 : 0 < X.1 := lt_of_lt_of_le zero_lt_one h1
  have hr0 : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
  have hd : 0 < 2 * X.1 * R1Val R :=
    mul_pos (mul_pos (by norm_num) hs0) hr0
  have hnum :
      X.1 ^ 2 + 2 * R1Val R - 1 ≤
        Real.cos (X.2 - θ) * (2 * X.1 * R1Val R) :=
    (div_le_iff₀ hd).mp hcos
  have hrel : R1Val R = 1 + r1Val R := R1Val_eq_one_add_r1Val hR
  have hdist :
      dist (projExt X) (R1Val R • unitPt θ) ^ 2 ≤ r1Val R ^ 2 := by
    rw [dist_eq_norm]
    change ‖projExt X - projExt (R1Val R, θ)‖ ^ 2 ≤ r1Val R ^ 2
    simp only [norm_sub_projExt_sq, Prod.fst, Prod.snd]
    rw [hrel] at hnum ⊢
    nlinarith only [hnum]
  exact (sq_le_sq₀ dist_nonneg (r1Val_pos hR).le).mp hdist

/-- The covering disk lies in the supporting half-plane at the same angle. -/
theorem inHalfPlaneExt_of_inDiskExt {R : ℝ} (hR : 1 < R) {θ : ℝ} {X : ℝ × ℝ} (h : InDiskExt R θ X) :
    InHalfPlaneExt θ X := by
  exact inDiskExt_subset_inHalfPlaneExt hR h

/-- The set of angles covered by a compact connected subset of the cover is a compact interval that contains the
    angle of every point of the set. -/
theorem exists_covered_interval {R : ℝ} (hR : 1 < R) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKc : IsConnected K) (hIn : ∀ X ∈ K, 1 ≤ X.1 ∧ X.1 ≤ R1Val R) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ X ∈ K, a ≤ X.2 ∧ X.2 ≤ b) ∧
      ∀ θ : ℝ, (θ ∈ Set.Icc a b ↔ ∃ X ∈ K, |X.2 - θ| ≤ coverWidth R X.1) := by
  have hwcont : ContinuousOn (fun X : ℝ × ℝ => coverWidth R X.1) K := by
    unfold coverWidth
    apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div
    · exact ((continuous_fst.continuousOn.pow 2).add continuousOn_const).sub
        continuousOn_const
    · exact (continuousOn_const.mul continuous_fst.continuousOn).mul
        continuousOn_const
    · intro X hX
      have hs0 : 0 < X.1 := lt_of_lt_of_le zero_lt_one (hIn X hX).1
      have hr0 : 0 < R1Val R := lt_trans zero_lt_one (R1Val_gt_one hR)
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) hs0) hr0)
  let S : Set ((ℝ × ℝ) × ℝ) := K ×ˢ Set.Icc (-1 : ℝ) 1
  let F : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun p => p.1.2 + p.2 * coverWidth R p.1.1
  let T : Set ℝ := F '' S
  have hF : ContinuousOn F S := by
    change ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => p.1.2 + p.2 * coverWidth R p.1.1) S
    exact (continuous_snd.comp continuous_fst).continuousOn.add
      (continuous_snd.continuousOn.mul
        (hwcont.comp continuous_fst.continuousOn (fun p hp => hp.1)))
  have hScompact : IsCompact S := hK.prod isCompact_Icc
  have hSconnected : IsConnected S :=
    hKc.prod (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hTcompact : IsCompact T := hScompact.image_of_continuousOn hF
  have hTconnected : IsConnected T := hSconnected.image F hF
  have hTchar : ∀ θ : ℝ,
      θ ∈ T ↔ ∃ X ∈ K, |X.2 - θ| ≤ coverWidth R X.1 := by
    intro θ
    constructor
    · rintro ⟨⟨X, t⟩, hp, rfl⟩
      rcases hp with ⟨hX, ht⟩
      refine ⟨X, hX, ?_⟩
      change |X.2 - (X.2 + t * coverWidth R X.1)| ≤ coverWidth R X.1
      have hw : 0 ≤ coverWidth R X.1 :=
        (coverWidth_properties hR (hIn X hX).1 (hIn X hX).2).1
      have hlo := mul_le_mul_of_nonneg_right ht.1 hw
      have hhi := mul_le_mul_of_nonneg_right ht.2 hw
      apply abs_le.mpr
      constructor <;> nlinarith only [hlo, hhi]
    · rintro ⟨X, hX, habs⟩
      have hw : 0 ≤ coverWidth R X.1 :=
        (coverWidth_properties hR (hIn X hX).1 (hIn X hX).2).1
      by_cases hz : coverWidth R X.1 = 0
      · have heq : X.2 = θ := by
          have hh : |X.2 - θ| ≤ 0 := by
            simpa only [hz] using habs
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
        refine ⟨(X, 0), ⟨hX, ?_⟩, ?_⟩
        · exact ⟨by norm_num, by norm_num⟩
        · change X.2 + (0 : ℝ) * coverWidth R X.1 = θ
          simpa only [zero_mul, add_zero] using heq
      · have hwpos : 0 < coverWidth R X.1 := lt_of_le_of_ne hw (Ne.symm hz)
        refine ⟨(X, (θ - X.2) / coverWidth R X.1), ⟨hX, ?_⟩, ?_⟩
        · constructor
          · apply (le_div_iff₀ hwpos).2
            have hh := (abs_le.mp habs).2
            nlinarith only [hh]
          · apply (div_le_iff₀ hwpos).2
            have hh := (abs_le.mp habs).1
            nlinarith only [hh]
        · change X.2 + ((θ - X.2) / coverWidth R X.1) * coverWidth R X.1 = θ
          rw [div_mul_cancel₀ _ hz]
          ring
  have ha : sInf T ∈ T := hTcompact.sInf_mem hTconnected.nonempty
  have hb : sSup T ∈ T := hTcompact.sSup_mem hTconnected.nonempty
  have hab : sInf T ≤ sSup T := csInf_le hTcompact.bddBelow hb
  have hinterval : ∀ θ : ℝ, θ ∈ Set.Icc (sInf T) (sSup T) ↔ θ ∈ T := by
    intro θ
    constructor
    · intro hθ
      exact hTconnected.isPreconnected.ordConnected.out ha hb hθ
    · intro hθ
      exact ⟨csInf_le hTcompact.bddBelow hθ, le_csSup hTcompact.bddAbove hθ⟩
  refine ⟨sInf T, sSup T, hab, ?_, ?_⟩
  · intro X hX
    have hw : 0 ≤ coverWidth R X.1 :=
      (coverWidth_properties hR (hIn X hX).1 (hIn X hX).2).1
    have hcenter : X.2 ∈ T :=
      (hTchar X.2).2 ⟨X, hX, by simpa only [sub_self, abs_zero] using hw⟩
    exact ⟨csInf_le hTcompact.bddBelow hcenter, le_csSup hTcompact.bddAbove hcenter⟩
  · intro θ
    exact (hinterval θ).trans (hTchar θ)

end MPSHorseshoe.Cover
end
