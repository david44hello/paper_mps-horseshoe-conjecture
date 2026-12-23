/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Tactic.FieldSimp
public import MPSHorseshoe.Proofs.Calibrations
public import MPSHorseshoe.Proofs.EndDualBounds

/-!
# The calibrations with their equality cases (Lemma 2.2)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Proofs

/-- Scaled trigonometric coordinates of a point on a tangent line. -/
private lemma tangent_scaled_trig (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (1 + t ^ 2) * Real.cos (Real.arctan t) = 1 ∧
    Real.sqrt (1 + t ^ 2) * Real.sin (Real.arctan t) = t := by
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg t])
  have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    nlinarith only [hsq, Real.sqrt_nonneg (1 + t ^ 2), sq_nonneg t]
  have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := by
    linarith
  have hroot :
      Real.sqrt ((Real.sqrt (1 + t ^ 2)) ^ 2 - 1) = t := by
    rw [hsq]
    have hrad : (1 + t ^ 2) - 1 = t ^ 2 := by ring
    rw [hrad]
    exact Real.sqrt_sq ht
  have hc := cos_gammaRad hs
  rw [gammaRad_sqrt_one_add_sq ht] at hc
  have hsin := sin_gammaRad hs
  rw [gammaRad_sqrt_one_add_sq ht, hroot] at hsin
  constructor
  · rw [hc]
    field_simp [hs_ne] <;> ring
  · rw [hsin]
    field_simp [hs_ne] <;> ring

/-- The exterior distance along a nonnegative tangent segment is its parameter difference. -/
private lemma calibrated_tangent_distance (a t T : ℝ)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    dExt
      (Real.sqrt (1 + t ^ 2), a - Real.arctan t)
      (Real.sqrt (1 + T ^ 2), a - Real.arctan T) = T - t := by
  have hT : 0 ≤ T := le_trans ht htT
  have hat : 0 ≤ Real.arctan t := by
    calc
      0 ≤ gammaRad (Real.sqrt (1 + t ^ 2)) := gammaRad_nonneg _
      _ = Real.arctan t := gammaRad_sqrt_one_add_sq ht
  have haT : 0 ≤ Real.arctan T := by
    calc
      0 ≤ gammaRad (Real.sqrt (1 + T ^ 2)) := gammaRad_nonneg _
      _ = Real.arctan T := gammaRad_sqrt_one_add_sq hT
  have hchord :
      |(a - Real.arctan t) - (a - Real.arctan T)| ≤
        gammaRad (Real.sqrt (1 + t ^ 2)) +
          gammaRad (Real.sqrt (1 + T ^ 2)) := by
    rw [gammaRad_sqrt_one_add_sq ht, gammaRad_sqrt_one_add_sq hT]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htrig_t := tangent_scaled_trig t ht
  have htrig_T := tangent_scaled_trig T hT
  have hdot :
      Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + T ^ 2) *
          Real.cos (Real.arctan T - Real.arctan t) = 1 + t * T := by
    rw [Real.cos_sub]
    calc
      _ =
          (Real.sqrt (1 + t ^ 2) * Real.cos (Real.arctan t)) *
              (Real.sqrt (1 + T ^ 2) * Real.cos (Real.arctan T)) +
            (Real.sqrt (1 + t ^ 2) * Real.sin (Real.arctan t)) *
              (Real.sqrt (1 + T ^ 2) * Real.sin (Real.arctan T)) := by
            ring
      _ = 1 + t * T := by
        rw [htrig_t.1, htrig_T.1, htrig_t.2, htrig_T.2]
        ring
  have hsq_t : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg t])
  have hsq_T : (Real.sqrt (1 + T ^ 2)) ^ 2 = 1 + T ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg T])
  have hrad :
      (Real.sqrt (1 + t ^ 2)) ^ 2 +
          (Real.sqrt (1 + T ^ 2)) ^ 2 -
          2 * Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + T ^ 2) *
            Real.cos (Real.arctan T - Real.arctan t) =
        (T - t) ^ 2 := by
    nlinarith only [hsq_t, hsq_T, hdot]
  have hangle :
      (a - Real.arctan t) - (a - Real.arctan T) =
        Real.arctan T - Real.arctan t := by
    ring
  rw [dExt_eq_chord
    (X := (Real.sqrt (1 + t ^ 2), a - Real.arctan t))
    (Y := (Real.sqrt (1 + T ^ 2), a - Real.arctan T)) hchord]
  change Real.sqrt
      ((Real.sqrt (1 + t ^ 2)) ^ 2 +
        (Real.sqrt (1 + T ^ 2)) ^ 2 -
        2 * Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + T ^ 2) *
          Real.cos |(a - Real.arctan t) - (a - Real.arctan T)|) = T - t
  rw [Real.cos_abs, hangle, hrad]
  exact Real.sqrt_sq (sub_nonneg.mpr htT)

/-- **Lemma 2.2 (Universal Calibration Bound on Disks and Half-Planes):**
In the cover `Ω̃_1 = [1, ∞) × ℝ` with its path metric `dExt`, for `R > 1` and `X = (s, φ)`:
(1) for `u ≥ 0`: `dExt(X, D_{-u}(R)) ≥ u + φ - F_1(s) - (1/2) G_1(R)`, with `Ψ_-^{(1)}(Q) ≤ -u + (1/2) G_1(R)`
    on `D_{-u}(R)` attaining equality uniquely at the point `Q_{-u}^*` of this disk, and symmetrically for `Ψ_+^{(1)}`
    on `D_b(R)` at `Q_b^*` for every real `b`, with `t_1^* = α^* - (1/2) G_1(R) > 0`; equality holds in the first bound on the calibrated tangent segment from
    `e^{i(-u + α)}` to `Q_{-u}^*` and on the arc `{(1, φ) : φ ≥ -u + α}`;
(2) Exact wrapping / non-wrapping distance formula `dExt(X, D_{-u}(R))` for `u ≥ 0` and `δ = u + φ ≥ 0`;
(3) `dExt(X, H̃_{+v}) ≥ v - φ - F_1(s) + 1 - π/2` for all `v ≥ 0`. -/
theorem lem_2_2_calibrations
    (R : ℝ) (hR : 1 < R) (X : ℝ × ℝ) (hX : InOtildeOne X) :
    (t1Star R = alphaStar R 1 - halfG1 R ∧ 0 < t1Star R) ∧
    (∀ u : ℝ, 0 ≤ u →
      u + X.2 - F1 X.1 - halfG1 R ≤ distDiskExt R (-u) X ∧
      InDiskExt R (-u) (qStarMinus R u) ∧
      (∀ Q : ℝ × ℝ, InDiskExt R (-u) Q →
        psiMinus1 Q ≤ -u + halfG1 R ∧
        (psiMinus1 Q = -u + halfG1 R ↔ Q = qStarMinus R u)) ∧
      ((∃ t ∈ Set.Icc 0 (t1Star R),
          X = (Real.sqrt (1 + t ^ 2), -u + alphaStar R 1 - Real.arctan t)) ∨
        (X.1 = 1 ∧ -u + alphaStar R 1 ≤ X.2) →
        distDiskExt R (-u) X = u + X.2 - F1 X.1 - halfG1 R)) ∧
    (∀ b : ℝ, InDiskExt R b (qStarPlus R b) ∧ ∀ Q : ℝ × ℝ, InDiskExt R b Q →
      psiPlus1 Q ≤ -b + halfG1 R ∧
      (psiPlus1 Q = -b + halfG1 R ↔ Q = qStarPlus R b)) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u + X.2 →
      distDiskExt R (-u) X =
        if alphaStar R 1 + gammaRad X.1 ≤ u + X.2 then
          u + X.2 + F1 X.1 - halfG1 R
        else
          max 0 (Real.sqrt (X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) - r1Val R)) ∧
    (∀ v : ℝ, 0 ≤ v →
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X) := by
  have hbase := MPSHorseshoe.Proofs.lem_2_2_calibrations R hR X hX
  refine ⟨⟨t1Star_eq_alphaStar_sub_halfG1 hR, t1Star_pos hR⟩, ?_, ?_, hbase.2.1, hbase.2.2⟩
  · intro u hu
    refine ⟨(hbase.1 u hu).1, qStarMinus_inDiskExt hR, (hbase.1 u hu).2.1, ?_⟩
    intro hcal
    rcases hcal with hseg | harc
    · rcases hseg with ⟨t, ht, hXt⟩
      have hupper : distDiskExt R (-u) X ≤ t1Star R - t := by
        calc
          distDiskExt R (-u) X ≤ dExt X (qStarMinus R u) :=
            distDiskExt_le_of_mem hR hX
              (qStarMinus_inDiskExt (u := u) hR)
          _ = t1Star R - t := by
            rw [hXt]
            exact calibrated_tangent_distance
              (-u + alphaStar R 1) t (t1Star R) ht.1 ht.2
      have hvalue :
          u + X.2 - F1 X.1 - halfG1 R = t1Star R - t := by
        rw [hXt]
        dsimp only
        rw [F1_sqrt_one_add_sq ht.1,
          t1Star_eq_alphaStar_sub_halfG1 hR]
        ring
      apply le_antisymm ?_ ((hbase.1 u hu).1)
      calc
        distDiskExt R (-u) X ≤ t1Star R - t := hupper
        _ = u + X.2 - F1 X.1 - halfG1 R := hvalue.symm
    · rcases harc with ⟨hs, hφ⟩
      have hδ0 : 0 ≤ u + X.2 := by
        have hα := alphaStar_pos hR
        linarith
      have hwrap :
          alphaStar R 1 + gammaRad X.1 ≤ u + X.2 := by
        rw [hs, gammaRad_one]
        linarith
      have heq :
          distDiskExt R (-u) X =
            u + X.2 + F1 X.1 - halfG1 R := by
        simpa only [hwrap, ite_true] using
          (hbase.2.1 u hu hδ0)
      simpa only [hs, F1_one, add_zero, sub_zero] using heq
  · intro b
    refine ⟨?_, ?_⟩
    · refine (inDiskExt_neg_iff (R := R) (u := b) (Q := qStarPlus R b)).mpr ?_
      have h := qStarMinus_inDiskExt (u := b) hR
      have he : ((qStarPlus R b).1, -(qStarPlus R b).2) = qStarMinus R b := by
        refine Prod.ext rfl ?_
        change -(b - alphaStar R 1 + Real.arctan (t1Star R)) = -b + alphaStar R 1 - Real.arctan (t1Star R)
        ring
      rw [he]
      exact h
    intro Q hQ
    have hQ' : InDiskExt R (-b) (Q.1, -Q.2) :=
      (inDiskExt_neg_iff (R := R) (u := b) (Q := Q)).mp hQ
    have hle : psiPlus1 Q ≤ -b + halfG1 R := by
      simpa only [psiMinus1, psiPlus1, Prod.fst, Prod.snd] using
        (psiMinus1_le_on_disk (u := b) hR hQ')
    refine ⟨hle, ?_⟩
    have heq :
        psiPlus1 Q = -b + halfG1 R ↔
          (Q.1, -Q.2) = qStarMinus R b := by
      simpa only [psiMinus1, psiPlus1, Prod.fst, Prod.snd] using
        (psiMinus1_eq_iff_qStarMinus (u := b) hR hQ')
    rw [heq]
    constructor
    · intro h
      apply Prod.ext
      · have hr := congrArg (fun P : ℝ × ℝ => P.1) h
        change Q.1 = Real.sqrt (1 + (t1Star R) ^ 2) at hr
        change Q.1 = Real.sqrt (1 + (t1Star R) ^ 2)
        exact hr
      · have hφ := congrArg (fun P : ℝ × ℝ => P.2) h
        change -Q.2 =
          -b + alphaStar R 1 - Real.arctan (t1Star R) at hφ
        change Q.2 =
          b - alphaStar R 1 + Real.arctan (t1Star R)
        linarith
    · rintro rfl
      apply Prod.ext
      · rfl
      · change -(b - alphaStar R 1 + Real.arctan (t1Star R)) =
          -b + alphaStar R 1 - Real.arctan (t1Star R)
        ring

end MPSHorseshoe.Rows
end
