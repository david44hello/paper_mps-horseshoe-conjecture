/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Defs.ExternalInputs
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit
public import MPSHorseshoe.Proofs.Lane2.SteinerCherry

/-!
# Master Circle-Steiner Lower Bound (Theorem 4.2)

Proves `thm_4_2_master_engine_proof`:
- Part (1) (100% unconditional): for every `W` satisfying `AdmissibleW W` (`(A1)–(A4)`), every `k ≥ 2`,
  every `S : CircleTerminals k`, every maximum-gap index `iMax`, and every minimal planar
  Euclidean Steiner tree `T : CircleSteinerTree S`, `gapSumOmit W S iMax < T.length`;
- Part (2) (via `MDMExistenceAndSMT.smt_dominates_continuum`): extension to every compact connected
  finite-`ℋ¹` continuum `T ⊂ ℂ` spanning `S`.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Helper Bounds for Cases II and III (`ψ ∈ (π/3, π/2]`) -/

private lemma melzakB_pi_div_three_sub_lt : melzakB (Real.pi / 3) - Real.pi / 3 < (6 / 10 : ℝ) := by
  have hrho : rhoTri (Real.pi / 3) = 2 := by
    rw [rhoTri_eq_two_sin, show Real.pi / 3 + Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  unfold melzakB
  rw [hrho]
  have h1 : Real.sqrt ((2 : ℝ) ^ 2 - 1 / 4) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 := sqrt3_gt
  have hpi := pi_gt_31415926
  have hasin : Real.arcsin (1 / (2 * 2 : ℝ)) < 1 / 2 := by
    have hlt : (1 / (2 * 2 : ℝ)) < Real.sin (1 / 2 : ℝ) := by
      have hs := sin_ge_deg3 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hs; linarith
    have h1' : (1 / 2 : ℝ) = Real.arcsin (Real.sin (1 / 2 : ℝ)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)).symm
    rw [h1']
    exact Real.arcsin_lt_arcsin (by norm_num) hlt (Real.sin_le_one _)
  linarith

private lemma rhoTri_ge_sqrt3_on_pi3_pi2 {ψ : ℝ} (h1 : Real.pi / 3 ≤ ψ) (h2 : ψ ≤ Real.pi / 2) :
    Real.sqrt 3 ≤ rhoTri ψ := by
  rw [rhoTri_eq_two_sin]
  have hsin : Real.sqrt 3 / 2 ≤ Real.sin (ψ + Real.pi / 6) := by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  linarith

private lemma dist_unitPt_rhoTri_ge {ψ ϑ : ℝ} (h0 : 0 ≤ ψ) (hpi : ψ ≤ Real.pi / 2) :
    rhoTri ψ - 1 ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) := by
  have hrho := rhoTri_ge_one h0 hpi
  rw [Complex.dist_eq, norm_sub_rev]
  have h1 := norm_sub_norm_le (rhoTri ψ : ℂ) (unitPt ϑ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), norm_unitPt] at h1
  linarith

private lemma melzakB_pi_div_two_gt : (12 / 10 : ℝ) < melzakB (Real.pi / 2) := by
  have hrho : rhoTri (Real.pi / 2) = Real.sqrt 3 := by
    unfold rhoTri; simp
  unfold melzakB
  rw [hrho, Real.sq_sqrt (by norm_num)]
  have h1 : (16 / 10 : ℝ) < Real.sqrt ((3 : ℝ) - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 := sqrt3_lt
  have hpi := pi_gt_31415926
  have hasin : 0 ≤ Real.arcsin (1 / (2 * Real.sqrt 3)) :=
    Real.arcsin_nonneg.2 (by positivity)
  linarith

private lemma melzakB_caseIII_bound {ψ : ℝ} (h1 : Real.pi / 3 ≤ ψ) (h2 : ψ ≤ Real.pi / 2) :
    melzakB (Real.pi / 3) - Real.pi / 3 ≤ melzakB ψ + 2 * ψ - Real.pi := by
  have hpi := Real.pi_pos
  let lam : ℝ := (ψ - Real.pi / 3) / (Real.pi / 6)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hpt : (1 - lam) * (Real.pi / 3) + lam * (Real.pi / 2) = ψ := by
    have hne : Real.pi / 6 ≠ 0 := by linarith
    have hEq : (1 - lam) * (Real.pi / 3) + lam * (Real.pi / 2) = Real.pi / 3 + lam * (Real.pi / 6) := by ring
    rw [hEq]; dsimp only [lam]; rw [div_mul_cancel₀ _ hne]; ring
  have hConc := melzakB_concaveOn.2 (x := Real.pi / 3) (y := Real.pi / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, hpt] at hConc
  have hEnd : melzakB (Real.pi / 3) - Real.pi / 3 ≤ melzakB (Real.pi / 2) := by
    linarith [melzakB_pi_div_three_sub_lt, melzakB_pi_div_two_gt]
  have hLin : 2 * ψ - Real.pi = (1 - lam) * (-(Real.pi / 3)) + lam * 0 := by
    rw [← hpt]; ring
  nlinarith

/-! ### Helper: `AdmissibleW W` Implies `MonotoneOn W [0, π/2]` and `0 ≤ W` -/

lemma AdmissibleW.monotoneOn {W : ℝ → ℝ} (hW : AdmissibleW W) :
    MonotoneOn W (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have h := hW.2.2.1 x y hx.1 hxy hy.2
  linarith

/-! ### Step 3: Closing All Gap-Order Cases of One Cherry Contraction -/

private lemma cherry_step_ineq (W : ℝ → ℝ) (hW : AdmissibleW W)
    {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (i iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) (hiNeMax : i ≠ iMax)
    (hAdjOrSmall :
      (((i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val) → halfGap S i ≤ Real.pi / 3))
    (S_red : CircleTerminals (k - 1)) (ϑ : ℝ)
    (hϑ1 : -halfGap S i < ϑ) (hϑ2 : ϑ < halfGap S i)
    (hGap0 : halfGap S_red ⟨0, by omega⟩ = halfGap (shiftTerminals S i) ⟨1, by omega⟩ + (halfGap S i - ϑ) / 2)
    (hGapLast : halfGap S_red ⟨k - 2, by omega⟩ = halfGap (shiftTerminals S i) ⟨k - 1, by omega⟩ + (halfGap S i + ϑ) / 2)
    (hGapMid : ∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
      halfGap S_red t = halfGap (shiftTerminals S i) ⟨t.val + 1, by omega⟩)
    (iMax_red : Fin (k - 1)) (hiMax_red : IsMaxGapIdx S_red iMax_red) :
    gapSumOmit W S iMax - gapSumOmit W S_red iMax_red < dist (unitPt ϑ) (rhoTri (halfGap S i) : ℂ) := by
  -- Work on `S' := shiftTerminals S i` (so cherry `i` is gap `0`, `ψ_R = halfGap S' 1`, `ψ_L = halfGap S' (k-1)`!):
  let S' := shiftTerminals S i
  obtain ⟨hiMax', hGapShift⟩ := shiftTerminals_gapSumOmit W S i iMax hiMax
  let iM : Fin k := ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩
  have hS'0 : halfGap S' ⟨0, by omega⟩ = halfGap S i := by
    rw [halfGap_shiftTerminals]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have hiM_ne0 : iM.val ≠ 0 := by
    intro h0
    have hhi := i.isLt; have hhm := iMax.isLt
    dsimp only [iM] at h0
    by_cases hle : i.val ≤ iMax.val
    · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h0
      exact hiNeMax (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  set ψ : ℝ := halfGap S i
  have hψ_pos : 0 < ψ := halfGap_pos S i
  have hψ_le : ψ ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S hiMax hiNeMax
  set α : ℝ := (ψ + ϑ) / 2
  set β : ℝ := (ψ - ϑ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hαβ : α + β = ψ := by dsimp only [α, β]; ring
  -- Barrier inequalities from `melzakB_le_melzakG`:
  have hBarβ : melzakB ψ ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) + β := by
    have := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
    rwa [melzakG_eq_norm] at this
  have hBarα : melzakB ψ ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) + α := by
    have := melzakB_le_melzakG hψ_pos hψ_le (by linarith : -ψ ≤ -ϑ) (by linarith : -ϑ ≤ ψ)
    rw [melzakG_eq_norm] at this
    have hEven : dist (unitPt (-ϑ)) (rhoTri ψ : ℂ) = dist (unitPt ϑ) (rhoTri ψ : ℂ) := by
      rw [Complex.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.norm_def,
          Complex.normSq_apply, Complex.normSq_apply]
      simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      congr 1; ring
    rw [hEven] at this
    simpa [α, sub_neg_eq_add] using this
  -- Let `ψR := halfGap S' 1`, `ψL := halfGap S' (k - 1)`, `t0 := 0 : Fin (k-1)`, `tL := k - 2 : Fin (k-1)`:
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  let tL : Fin (k - 1) := ⟨k - 2, by omega⟩
  have ht0NeL : t0 ≠ tL := fun h => by have := congrArg Fin.val h; simp [t0, tL] at this; omega
  let sMid : Finset (Fin (k - 1)) := (Finset.univ.erase t0).erase tL
  let sMidS' : Finset (Fin k) := ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩
  -- Sum of `W` over `sMid` equals sum of `W` over `sMidS'`!
  have hMidSum : (∑ t ∈ sMid, W (halfGap S_red t)) = ∑ j ∈ sMidS', W (halfGap S' j) := by
    refine Finset.sum_bij (fun t _ => (⟨t.val + 1, by have := t.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      refine Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · intro j hj
      have hjL : j.val ≠ k - 1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).2).1 (Fin.ext h)
      have hjLt := j.isLt
      refine ⟨⟨j.val - 1, by omega⟩,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tL] at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [t0] at this; omega, Finset.mem_univ _⟩⟩,
        Fin.ext (by simp; omega)⟩
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      rw [hGapMid t ht0 htL]
  have hSumAllR : (∑ t : Fin (k - 1), W (halfGap S_red t)) =
      W (halfGap S_red t0) + W (halfGap S_red tL) + ∑ t ∈ sMid, W (halfGap S_red t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ht0NeL.symm, Finset.mem_univ tL⟩)]
    ring
  have h01Ne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  have h0LNe : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1LNe : (⟨1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hSumAllS' : (∑ j : Fin k, W (halfGap S' j)) =
      W ψ + W (halfGap S' ⟨1, by omega⟩) + W (halfGap S' ⟨k - 1, by omega⟩) + ∑ j ∈ sMidS', W (halfGap S' j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h01Ne.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin k)⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h1LNe.symm, Finset.mem_erase.2 ⟨h0LNe.symm, Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)⟩⟩),
        hS'0]
    ring
  rw [← hGapShift]
  -- Now split into Case I (`iM = 1` or `iM = k - 1`) vs Case II & III (`1 < iM < k - 1`)!
  have hGapRed_eq_add : ∀ t : Fin (k - 1), gapSumOmit W S_red iMax_red + W (halfGap S_red iMax_red) =
      W (halfGap S_red t0) + W (halfGap S_red tL) + ∑ x ∈ sMid, W (halfGap S_red x) := fun _ => by
    unfold gapSumOmit; rw [Finset.sum_erase_add _ _ (Finset.mem_univ iMax_red), hSumAllR]
  have hGapS'_eq_add : gapSumOmit W S' iM + W (halfGap S' iM) =
      W ψ + W (halfGap S' ⟨1, by omega⟩) + W (halfGap S' ⟨k - 1, by omega⟩) + ∑ j ∈ sMidS', W (halfGap S' j) := by
    unfold gapSumOmit; rw [Finset.sum_erase_add _ _ (Finset.mem_univ iM), hSumAllS']
  -- Helper: check `(i - 1) % k = iMax` iff `iM = k - 1`, and `(i + 1) % k = iMax` iff `iM = 1`!
  have hiM_adj : (iM.val = 1 ∨ iM.val = k - 1) → ψ ≤ Real.pi / 3 := by
    intro h
    apply hAdjOrSmall
    have hiL := i.isLt; have hmL := iMax.isLt
    dsimp only [iM] at h
    rcases h with h1 | hL
    · right
      by_cases hle : i.val ≤ iMax.val
      · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        rw [show i.val + 1 = k by omega, Nat.mod_self]; omega
    · left
      by_cases hle : i.val ≤ iMax.val
      · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hL
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hL
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  -- Helper: in `S'`, every gap `j ∈ sMidS'` satisfies `halfGap S' j ≤ halfGap S' iM`!
  by_cases hCaseI : iM.val = 1 ∨ iM.val = k - 1
  · -- **CASE I (`iM ∈ {1, k - 1}`):** here `ψ ≤ π / 3`!
    have hψ_pi3 : ψ ≤ Real.pi / 3 := hiM_adj hCaseI
    have hA3 : W ψ < melzakB ψ := hW.2.2.2.2.1 ψ hψ_pos hψ_pi3
    -- Note that in `S_red`, EVERY gap `t ∈ sMid` equals `halfGap S' (t+1) ≤ halfGap S' iM < halfGap S_red t0` or `tL`!
    -- Therefore `iMax_red` is EITHER `t0` OR `tL` (up to equal-value ties — pick max of `t0, tL`)!
    have hMaxIn0L : IsMaxGapIdx S_red t0 ∨ IsMaxGapIdx S_red tL := by
      have hMaxT : ∀ t : Fin (k - 1), halfGap S_red t ≤ max (halfGap S_red t0) (halfGap S_red tL) := by
        intro t
        by_cases ht0 : t = t0
        · rw [ht0]; exact le_max_left _ _
        · by_cases htL : t = tL
          · rw [htL]; exact le_max_right _ _
          · have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
            have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
            rw [hGapMid t h1 h2]
            have hleM : halfGap S' ⟨t.val + 1, by omega⟩ ≤ halfGap S' iM := hiMax' ⟨t.val + 1, by omega⟩
            rcases hCaseI with h1' | hL'
            · have : iM = ⟨1, by omega⟩ := Fin.ext h1'
              rw [this] at hleM
              exact le_trans (by linarith [hGap0] : halfGap S' ⟨t.val + 1, by omega⟩ ≤ halfGap S_red t0) (le_max_left _ _)
            · have : iM = ⟨k - 1, by omega⟩ := Fin.ext hL'
              rw [this] at hleM
              exact le_trans (by linarith [hGapLast] : halfGap S' ⟨t.val + 1, by omega⟩ ≤ halfGap S_red tL) (le_max_right _ _)
      rcases le_total (halfGap S_red tL) (halfGap S_red t0) with h | h
      · left; intro t; have := hMaxT t; rwa [max_eq_left h] at this
      · right; intro t; have := hMaxT t; rwa [max_eq_right h] at this
    rcases hCaseI with hiM1 | hiML
    · -- `iM = 1` (`ψ_R` was largest):
      have hiMEq : iM = ⟨1, by omega⟩ := Fin.ext hiM1
      have hGapS' : gapSumOmit W S' iM = W ψ + W (halfGap S' ⟨k - 1, by omega⟩) + ∑ j ∈ sMidS', W (halfGap S' j) := by
        rw [hiMEq] at hGapS'_eq_add ⊢; linarith
      rcases hMaxIn0L with hM0 | hML
      · -- Subcase Ia (`t0` is largest in `S_red`):
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hM0]
        have hGapR : gapSumOmit W S_red t0 = W (halfGap S_red tL) + ∑ t ∈ sMid, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ t0)
          rw [hSumAllR] at h; linarith
        have htLLe : halfGap S_red tL ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hM0 ht0NeL.symm
        have hA1 : α ≤ W (halfGap S_red tL) - W (halfGap S' ⟨k - 1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨k - 1, by omega⟩) (halfGap S_red tL)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast]) htLLe
          linarith [hGapLast]
        rw [hGapS', hGapR, hMidSum]; linarith
      · -- Subcase Ib (`tL` is largest in `S_red`, flip!):
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hML]
        have hGapR : gapSumOmit W S_red tL = W (halfGap S_red t0) + ∑ t ∈ sMid, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ tL)
          rw [hSumAllR] at h; linarith
        have ht0Le : halfGap S_red t0 ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hML ht0NeL
        have hRgeL : halfGap S' ⟨k - 1, by omega⟩ ≤ halfGap S' ⟨1, by omega⟩ := by
          rw [← hiMEq]; exact hiMax' ⟨k - 1, by omega⟩
        have hA1 : (halfGap S' ⟨1, by omega⟩ - halfGap S' ⟨k - 1, by omega⟩) + β ≤
            W (halfGap S_red t0) - W (halfGap S' ⟨k - 1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨k - 1, by omega⟩) (halfGap S_red t0)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0]) ht0Le
          linarith [hGap0]
        rw [hGapS', hGapR, hMidSum]; linarith
    · -- `iM = k - 1` (`ψ_L` was largest): symmetric!
      have hiMEq : iM = ⟨k - 1, by omega⟩ := Fin.ext hiML
      have hGapS' : gapSumOmit W S' iM = W ψ + W (halfGap S' ⟨1, by omega⟩) + ∑ j ∈ sMidS', W (halfGap S' j) := by
        rw [hiMEq] at hGapS'_eq_add ⊢; linarith
      rcases hMaxIn0L with hM0 | hML
      · -- Subcase Ib (`t0` is largest in `S_red`, flip!):
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hM0]
        have hGapR : gapSumOmit W S_red t0 = W (halfGap S_red tL) + ∑ t ∈ sMid, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ t0)
          rw [hSumAllR] at h; linarith
        have htLLe : halfGap S_red tL ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hM0 ht0NeL.symm
        have hLgeR : halfGap S' ⟨1, by omega⟩ ≤ halfGap S' ⟨k - 1, by omega⟩ := by
          rw [← hiMEq]; exact hiMax' ⟨1, by omega⟩
        have hA1 : (halfGap S' ⟨k - 1, by omega⟩ - halfGap S' ⟨1, by omega⟩) + α ≤
            W (halfGap S_red tL) - W (halfGap S' ⟨1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨1, by omega⟩) (halfGap S_red tL)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast]) htLLe
          linarith [hGapLast]
        rw [hGapS', hGapR, hMidSum]; linarith
      · -- Subcase Ia (`tL` is largest in `S_red`):
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hML]
        have hGapR : gapSumOmit W S_red tL = W (halfGap S_red t0) + ∑ t ∈ sMid, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ tL)
          rw [hSumAllR] at h; linarith
        have ht0Le : halfGap S_red t0 ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hML ht0NeL
        have hA1 : β ≤ W (halfGap S_red t0) - W (halfGap S' ⟨1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨1, by omega⟩) (halfGap S_red t0)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0]) ht0Le
          linarith [hGap0]
        rw [hGapS', hGapR, hMidSum]; linarith
  · -- **CASES II & III (`iM ∈ sMidS'`, i.e., `1 < iM.val < k - 1`, so `k ≥ 4`!):**
    push Not at hCaseI
    have hiM_gt1 : 1 < iM.val := by omega
    have hiM_ltL : iM.val < k - 1 := by have := iM.isLt; omega
    let tM : Fin (k - 1) := ⟨iM.val - 1, by omega⟩
    have htM_mem : tM ∈ sMid := Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tM, tL] at this; omega,
      Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tM, t0] at this; omega, Finset.mem_univ _⟩⟩
    have htM_gap : halfGap S_red tM = halfGap S' iM := by
      have := hGapMid tM (by simp [tM]; omega) (by simp [tM]; omega)
      have hEq : (⟨tM.val + 1, by omega⟩ : Fin k) = iM := Fin.ext (by simp [tM]; omega)
      rwa [hEq] at this
    have hiM_memS' : iM ∈ sMidS' :=
      Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩⟩⟩
    have hMidErase : (∑ t ∈ sMid.erase tM, W (halfGap S_red t)) = ∑ j ∈ sMidS'.erase iM, W (halfGap S' j) := by
      have h1 := Finset.sum_erase_add sMid (fun t => W (halfGap S_red t)) htM_mem
      have h2 := Finset.sum_erase_add sMidS' (fun j => W (halfGap S' j)) hiM_memS'
      rw [htM_gap] at h1; linarith [hMidSum]
    have hGapS'_val : gapSumOmit W S' iM =
        W ψ + W (halfGap S' ⟨1, by omega⟩) + W (halfGap S' ⟨k - 1, by omega⟩) + ∑ j ∈ sMidS'.erase iM, W (halfGap S' j) := by
      have h2 := Finset.sum_erase_add sMidS' (fun j => W (halfGap S' j)) hiM_memS'
      linarith [hGapS'_eq_add]
    by_cases hCaseII : max (halfGap S_red t0) (halfGap S_red tL) ≤ halfGap S' iM
    · -- **CASE II (`tM` stays largest in `S_red`!):**
      have hMaxTM : IsMaxGapIdx S_red tM := by
        intro t
        rw [htM_gap]
        by_cases ht0 : t = t0
        · rw [ht0]; exact le_trans (le_max_left _ _) hCaseII
        · by_cases htL : t = tL
          · rw [htL]; exact le_trans (le_max_right _ _) hCaseII
          · have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
            have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
            rw [hGapMid t h1 h2]; exact hiMax' _
      rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hMaxTM]
      have hGapR : gapSumOmit W S_red tM =
          W (halfGap S_red t0) + W (halfGap S_red tL) + ∑ t ∈ sMid.erase tM, W (halfGap S_red t) := by
        unfold gapSumOmit
        have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ tM)
        have h2 := Finset.sum_erase_add sMid (fun t => W (halfGap S_red t)) htM_mem
        rw [hSumAllR] at h1; linarith
      have ht0NeM : t0 ≠ tM := fun h => by have := congrArg Fin.val h; simp [t0, tM] at this; omega
      have htLNeM : tL ≠ tM := fun h => by have := congrArg Fin.val h; simp [tL, tM] at this; omega
      have ht0Le : halfGap S_red t0 ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hMaxTM ht0NeM
      have htLLe : halfGap S_red tL ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hMaxTM htLNeM
      have hA1_0 : β ≤ W (halfGap S_red t0) - W (halfGap S' ⟨1, by omega⟩) := by
        have := hW.2.2.1 (halfGap S' ⟨1, by omega⟩) (halfGap S_red t0)
          (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0]) ht0Le
        linarith [hGap0]
      have hA1_L : α ≤ W (halfGap S_red tL) - W (halfGap S' ⟨k - 1, by omega⟩) := by
        have := hW.2.2.1 (halfGap S' ⟨k - 1, by omega⟩) (halfGap S_red tL)
          (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast]) htLLe
        linarith [hGapLast]
      have hDiff : gapSumOmit W S' iM - gapSumOmit W S_red tM ≤ W ψ - ψ := by
        rw [hGapS'_val, hGapR, hMidErase]; linarith
      by_cases hpi3 : ψ ≤ Real.pi / 3
      · have hA3 : W ψ < melzakB ψ := hW.2.2.2.2.1 ψ hψ_pos hpi3
        linarith
      · push Not at hpi3
        have hA4 : W ψ - ψ < melzakB (Real.pi / 3) - Real.pi / 3 := hW.2.2.2.2.2 ψ (le_of_lt hpi3) hψ_le
        have hDist := dist_unitPt_rhoTri_ge (ϑ := ϑ) (le_of_lt hψ_pos) hψ_le
        have hRho := rhoTri_ge_sqrt3_on_pi3_pi2 (le_of_lt hpi3) hψ_le
        linarith [melzakB_pi_div_three_sub_lt, sqrt3_gt]
    · -- **CASE III (`max (halfGap S_red t0) (halfGap S_red tL) > halfGap S' iM`):**
      push Not at hCaseII
      -- `iMax_red` is EITHER `t0` OR `tL`!
      have hMax0L : IsMaxGapIdx S_red t0 ∨ IsMaxGapIdx S_red tL := by
        have hAll : ∀ t : Fin (k - 1), halfGap S_red t ≤ max (halfGap S_red t0) (halfGap S_red tL) := by
          intro t
          by_cases ht0 : t = t0
          · rw [ht0]; exact le_max_left _ _
          · by_cases htL : t = tL
            · rw [htL]; exact le_max_right _ _
            · have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
              have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
              rw [hGapMid t h1 h2]; exact le_trans (hiMax' _) (le_of_lt hCaseII)
        rcases le_total (halfGap S_red tL) (halfGap S_red t0) with h | h
        · left; intro t; have := hAll t; rwa [max_eq_left h] at this
        · right; intro t; have := hAll t; rwa [max_eq_right h] at this
      have htM_ne0 : tM ≠ t0 := fun h => by have := congrArg Fin.val h; simp [tM, t0] at this; omega
      have htM_neL : tM ≠ tL := fun h => by have := congrArg Fin.val h; simp [tM, tL] at this; omega
      rcases hMax0L with hM0 | hML
      · -- `t0` is largest in `S_red`:
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hM0]
        have hGapR : gapSumOmit W S_red t0 =
            W (halfGap S_red tL) + W (halfGap S' iM) + ∑ t ∈ sMid.erase tM, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ t0)
          have h2 := Finset.sum_erase_add sMid (fun t => W (halfGap S_red t)) htM_mem
          rw [hSumAllR] at h1; rw [htM_gap] at h2; linarith
        have htMLe : halfGap S' iM ≤ Real.pi / 2 := by
          rw [← htM_gap]; exact halfGap_le_pi_div_two_of_ne_max S_red hM0 htM_ne0
        have htLLe : halfGap S_red tL ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hM0 ht0NeL.symm
        have hA1_M : halfGap S' iM - halfGap S' ⟨1, by omega⟩ ≤ W (halfGap S' iM) - W (halfGap S' ⟨1, by omega⟩) :=
          hW.2.2.1 _ _ (le_of_lt (halfGap_pos S' _)) (hiMax' ⟨1, by omega⟩) htMLe
        have hA1_L : α ≤ W (halfGap S_red tL) - W (halfGap S' ⟨k - 1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨k - 1, by omega⟩) (halfGap S_red tL)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast]) htLLe
          linarith [hGapLast]
        have hDiff : gapSumOmit W S' iM - gapSumOmit W S_red t0 ≤
            W ψ - (halfGap S' iM - halfGap S' ⟨1, by omega⟩) - α := by
          rw [hGapS'_val, hGapR, hMidErase]; linarith
        by_cases hpi3 : ψ ≤ Real.pi / 3
        · have hA3 : W ψ < melzakB ψ := hW.2.2.2.2.1 ψ hψ_pos hpi3
          have hge0 : 0 ≤ halfGap S' iM - halfGap S' ⟨1, by omega⟩ := sub_nonneg.2 (hiMax' ⟨1, by omega⟩)
          linarith
        · push Not at hpi3
          have hA4 : W ψ - ψ < melzakB (Real.pi / 3) - Real.pi / 3 := hW.2.2.2.2.2 ψ (le_of_lt hpi3) hψ_le
          have hSum3 : ψ + halfGap S' ⟨1, by omega⟩ + halfGap S' iM ≤ Real.pi := by
            have hT3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, iM} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hS := Finset.sum_le_sum_of_subset_of_nonneg hT3 (fun j _ _ => le_of_lt (halfGap_pos S' j))
            rw [sum_halfGap_eq_pi S'] at hS
            have hne1 : (⟨0, by omega⟩ : Fin k) ≠ iM := fun h => hiM_ne0 (congrArg Fin.val h).symm
            have hne2 : (⟨1, by omega⟩ : Fin k) ≠ iM := fun h => hCaseI.1 (congrArg Fin.val h).symm
            rw [Finset.sum_insert (by simp [h01Ne, hne1]), Finset.sum_insert (by simp [hne2]),
                Finset.sum_singleton, hS'0] at hS
            linarith
          have hMgeψ : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          have hC3 := melzakB_caseIII_bound (le_of_lt hpi3) hψ_le
          linarith
      · -- `tL` is largest in `S_red`: symmetric!
        rw [gapSumOmit_eq_of_isMax W S_red hiMax_red hML]
        have hGapR : gapSumOmit W S_red tL =
            W (halfGap S_red t0) + W (halfGap S' iM) + ∑ t ∈ sMid.erase tM, W (halfGap S_red t) := by
          unfold gapSumOmit
          have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => W (halfGap S_red t)) (Finset.mem_univ tL)
          have h2 := Finset.sum_erase_add sMid (fun t => W (halfGap S_red t)) htM_mem
          rw [hSumAllR] at h1; rw [htM_gap] at h2; linarith
        have htMLe : halfGap S' iM ≤ Real.pi / 2 := by
          rw [← htM_gap]; exact halfGap_le_pi_div_two_of_ne_max S_red hML htM_neL
        have ht0Le : halfGap S_red t0 ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S_red hML ht0NeL
        have hA1_M : halfGap S' iM - halfGap S' ⟨k - 1, by omega⟩ ≤ W (halfGap S' iM) - W (halfGap S' ⟨k - 1, by omega⟩) :=
          hW.2.2.1 _ _ (le_of_lt (halfGap_pos S' _)) (hiMax' ⟨k - 1, by omega⟩) htMLe
        have hA1_0 : β ≤ W (halfGap S_red t0) - W (halfGap S' ⟨1, by omega⟩) := by
          have := hW.2.2.1 (halfGap S' ⟨1, by omega⟩) (halfGap S_red t0)
            (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0]) ht0Le
          linarith [hGap0]
        have hDiff : gapSumOmit W S' iM - gapSumOmit W S_red tL ≤
            W ψ - (halfGap S' iM - halfGap S' ⟨k - 1, by omega⟩) - β := by
          rw [hGapS'_val, hGapR, hMidErase]; linarith
        by_cases hpi3 : ψ ≤ Real.pi / 3
        · have hA3 : W ψ < melzakB ψ := hW.2.2.2.2.1 ψ hψ_pos hpi3
          have hge0 : 0 ≤ halfGap S' iM - halfGap S' ⟨k - 1, by omega⟩ := sub_nonneg.2 (hiMax' ⟨k - 1, by omega⟩)
          linarith
        · push Not at hpi3
          have hA4 : W ψ - ψ < melzakB (Real.pi / 3) - Real.pi / 3 := hW.2.2.2.2.2 ψ (le_of_lt hpi3) hψ_le
          have hSum3 : ψ + halfGap S' ⟨k - 1, by omega⟩ + halfGap S' iM ≤ Real.pi := by
            have hT3 : ({⟨0, by omega⟩, ⟨k - 1, by omega⟩, iM} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hS := Finset.sum_le_sum_of_subset_of_nonneg hT3 (fun j _ _ => le_of_lt (halfGap_pos S' j))
            rw [sum_halfGap_eq_pi S'] at hS
            have hne1 : (⟨0, by omega⟩ : Fin k) ≠ iM := fun h => hiM_ne0 (congrArg Fin.val h).symm
            have hne2 : (⟨k - 1, by omega⟩ : Fin k) ≠ iM := fun h => hCaseI.2 (congrArg Fin.val h).symm
            rw [Finset.sum_insert (by simp [h0LNe, hne1]), Finset.sum_insert (by simp [hne2]),
                Finset.sum_singleton, hS'0] at hS
            linarith
          have hMgeψ : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          have hC3 := melzakB_caseIII_bound (le_of_lt hpi3) hψ_le
          linarith

/-! ### Theorem 4.2: Master Circle-Steiner Lower Bound -/

/-- Part (1) of Theorem 4.2 (100% unconditional): strong induction on `k ≥ 2`! -/
theorem thm_4_2_master_engine_tree (W : ℝ → ℝ) (hW : AdmissibleW W) :
    ∀ (k : ℕ) (S : CircleTerminals k) (iMax : Fin k), IsMaxGapIdx S iMax →
      ∀ (T : CircleSteinerTree S), T.IsMinimalPlanar → gapSumOmit W S iMax < T.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S iMax hiMax T hMin
    by_cases hk2 : k = 2
    · subst hk2; exact master_base_k2 W hW S iMax hiMax T
    · have hk3 : 3 ≤ k := by have := S.hk; omega
      -- Step 1: check if some terminal has degree `2` (non-full)!
      by_cases hDeg2 : ∃ p : Fin k, T.deg ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ = 2
      · obtain ⟨p, hpDeg⟩ := hDeg2
        have hWMono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)) :=
          fun x hx y hy hxy => by have := hW.2.2.1 x y hx.1 hxy hy.2; linarith
        obtain ⟨k₁, k₂, S₁, S₂, T₁, T₂, iMax₁, iMax₂, hk₁, hk₂', hMin₁, hMin₂, hMax₁, hMax₂, hLenEq, hGapLe⟩ :=
          nonfull_split_step W hWMono hk3 S T hMin p hpDeg iMax hiMax
        have hIH1 := ih k₁ hk₁ S₁ iMax₁ hMax₁ T₁ hMin₁
        have hIH2 := ih k₂ hk₂' S₂ iMax₂ hMax₂ T₂ hMin₂
        linarith
      · -- Step 2: `T.IsFull` (every terminal has degree `1`)!
        push Not at hDeg2
        have hFull : T.IsFull := ⟨hMin.2.1, fun i => by
          have h12 := hMin.2.2.1 i
          have hne2 := hDeg2 i
          omega, hMin.2.2.2⟩
        -- Choose a consecutive cherry `(i, j₀)` with `i ≠ iMax` and `(adjacent to iMax → ψ_i ≤ π/3)`:
        have hChoose : ∃ (i : Fin k) (j₀ : Fin T.nSteiner),
            i ≠ iMax ∧ IsConsecCherry T i j₀ ∧
            (((i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val) → halfGap S i ≤ Real.pi / 3) := by
          by_cases hk3eq : k = 3
          · subst hk3eq
            obtain ⟨j₀, hAll⟩ := full_k3_all_cherries S T hFull
            -- Pick the smaller of the two non-max gaps of `Fin 3` (`≤ π / 3`)!
            let sOther : Finset (Fin 3) := Finset.univ.erase iMax
            have hne : sOther.Nonempty := by
              have hcard : sOther.card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              exact Finset.card_pos.1 (by omega)
            obtain ⟨i, hiMem, hiMin⟩ := Finset.exists_min_image sOther (halfGap S) hne
            have hiNe : i ≠ iMax := (Finset.mem_erase.1 hiMem).1
            refine ⟨i, j₀, hiNe, hAll i, fun _ => ?_⟩
            -- Sum of the 3 gaps is `π`, and `halfGap S i ≤ halfGap S j` for both other gaps `j ≠ i`, so `3 * halfGap S i ≤ π`!
            have hLeAll : ∀ j : Fin 3, halfGap S i ≤ halfGap S j := fun j => by
              by_cases hj : j = iMax
              · rw [hj]; exact hiMax i
              · exact hiMin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
            have hSum := sum_halfGap_eq_pi S
            have h3 : 3 * halfGap S i ≤ ∑ j : Fin 3, halfGap S j := by
              calc 3 * halfGap S i = ∑ _j : Fin 3, halfGap S i := by simp
                _ ≤ ∑ j : Fin 3, halfGap S j := Finset.sum_le_sum (fun j _ => hLeAll j)
            linarith
          · have hk4 : 4 ≤ k := by omega
            obtain ⟨i₁, i₂, j₁, j₂, _, h12, h12a, h21a, hC1, hC2⟩ :=
              full_has_two_cherries hk4 S T hFull hMin.1
            by_cases h1Max : i₁ = iMax
            · -- `i₁ = iMax`, so `i₂ ≠ iMax` is strictly NON-ADJACENT to `iMax`!
              refine ⟨i₂, j₂, fun h => h12 (h1Max.trans h.symm), hC2, fun hAdj => ?_⟩
              exfalso
              rcases hAdj with hL | hR
              · -- `(i₂ + k - 1) % k = i₁` implies `(i₁ + 1) % k = i₂`, contradicting `h12a`!
                rw [← h1Max] at hL
                have hi1 := i₁.isLt; have hi2 := i₂.isLt
                by_cases h0 : i₂.val = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hL
                  have : (i₁.val + 1) % k = 0 := by rw [show i₁.val + 1 = k by omega, Nat.mod_self]
                  exact h12a (by omega)
                · rw [show i₂.val + k - 1 = (i₂.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hL
                  have : (i₁.val + 1) % k = i₂.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                  exact h12a this
              · rw [← h1Max] at hR; exact h21a hR
            · by_cases h2Max : i₂ = iMax
              · refine ⟨i₁, j₁, h1Max, hC1, fun hAdj => ?_⟩
                exfalso
                rcases hAdj with hL | hR
                · rw [← h2Max] at hL
                  have hi1 := i₁.isLt; have hi2 := i₂.isLt
                  by_cases h0 : i₁.val = 0
                  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hL
                    have : (i₂.val + 1) % k = 0 := by rw [show i₂.val + 1 = k by omega, Nat.mod_self]
                    exact h21a (by omega)
                  · rw [show i₁.val + k - 1 = (i₁.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hL
                    have : (i₂.val + 1) % k = i₁.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                    exact h21a this
                · rw [← h2Max] at hR; exact h12a hR
              · -- Neither `i₁` nor `i₂` is `iMax`! Pick the smaller one (`≤ π / 3`)!
                have hSum3 : halfGap S i₁ + halfGap S i₂ + halfGap S iMax ≤ Real.pi := by
                  have hSub : ({i₁, i₂, iMax} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                  have hS := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => le_of_lt (halfGap_pos S j))
                  rw [sum_halfGap_eq_pi S, Finset.sum_insert (by simp [h12, h1Max]),
                      Finset.sum_insert (by simp [h2Max]), Finset.sum_singleton] at hS
                  linarith
                rcases le_total (halfGap S i₁) (halfGap S i₂) with hle | hle
                · refine ⟨i₁, j₁, h1Max, hC1, fun _ => ?_⟩
                  linarith [hiMax i₁]
                · refine ⟨i₂, j₂, h2Max, hC2, fun _ => ?_⟩
                  linarith [hiMax i₂]
        obtain ⟨i, j₀, hiNeMax, hCherry, hAdjSmall⟩ := hChoose
        have hψ_le : halfGap S i ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S hiMax hiNeMax
        obtain ⟨S_red, T_red, ϑ, hϑ1, hϑ2, hFullR, hPlanarR, hLenEq, hGap0, hGapLast, hGapMid⟩ :=
          cherry_contraction hk3 S T hFull hMin.1 i j₀ hCherry hψ_le
        obtain ⟨iMax_red, _, hiMax_red0⟩ := Finset.exists_max_image Finset.univ (halfGap S_red)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hiMax_red : IsMaxGapIdx S_red iMax_red := fun t => hiMax_red0 t (Finset.mem_univ t)
        have hMinR : T_red.IsMinimalPlanar :=
          ⟨hPlanarR, hFullR.1, fun t => by have := hFullR.2.1 t; omega, hFullR.2.2⟩
        have hIH := ih (k - 1) (by omega) S_red iMax_red hiMax_red T_red hMinR
        have hStep := cherry_step_ineq W hW hk3 S i iMax hiMax hiNeMax hAdjSmall S_red ϑ hϑ1 hϑ2
          hGap0 hGapLast hGapMid iMax_red hiMax_red
        linarith

/-- **Theorem 4.2 (Master Circle-Steiner Lower Bound):** exact statement matching `Paper/Statements.lean`! -/
theorem thm_4_2_master_engine_proof
    (W : ℝ → ℝ) (hW : AdmissibleW W)
    {k : ℕ} (S : CircleTerminals k)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    (∀ (T : CircleSteinerTree S), T.IsMinimalPlanar → gapSumOmit W S iMax < T.length) ∧
    (MDMExistenceAndSMT → ∀ (T : Set ℂ), IsCompact T → IsConnected T →
      (∀ i : Fin k, unitPt (S.angle i) ∈ T) → H1 T ≠ ⊤ →
      gapSumOmit W S iMax < H1Real T) := by
  refine ⟨fun T hMin => thm_4_2_master_engine_tree W hW k S iMax hiMax T hMin,
    fun hMDM T hComp hConn hSpan hFin => ?_⟩
  obtain ⟨T', hMin', hLe⟩ := hMDM.smt_dominates_continuum S T hComp hConn hSpan hFin
  exact lt_of_lt_of_le (thm_4_2_master_engine_tree W hW k S iMax hiMax T' hMin') hLe

end Lane2

end MPSHorseshoe
end
