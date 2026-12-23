/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.Auxiliary
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets

/-!
# Lengths of rotated and scaled planar sets
-/

@[expose] public section

namespace MPSHorseshoe.Planar

open MPSHorseshoe.Lane2

/-- Rotations keep the length. -/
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

/-- Scaling by `c > 0` multiplies the length by `c`. -/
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

end MPSHorseshoe.Planar
end
