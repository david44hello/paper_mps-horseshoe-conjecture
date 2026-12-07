/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.LambdaStarProps

/-!
# Single-Attachment Middle-Component Separation & Global Uncapped Separation

Establishes 100% unconditionally:
- **Theorem 5.4 (`thm_5_4_single_attach`)**: `c064 α + c064 β ≤ Mfunc α β` for all `α, β ≥ 0`
  (with explicit `+303/10000` margin `thm_5_4_partB_margin` when `uCap ≤ max α β`);
- **Corollary B.6 (`cor_B_6_uncapped_sep`)**: `muBar α + muBar β ≤ Mfunc α β` for all `α, β ≥ 0`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Exact Regime-4 Algebraic Reduction and Case A2 Polynomial -/

/-- Exact Regime-4 identity: for `α, β` with `0 < α + β < π` and `w = (α+β)/2, d = (β-α)/2, c = cos w, t = 1 - cos d`,
    `√(A² + B² - 2 A B cos(α + β)) / sin(α + β) = √((1 - c)² + 2 c t) / c`. -/
private lemma regime4_sqrt_eq {α β : ℝ} (hsum0 : 0 < α + β) (hsumpi : α + β < Real.pi) :
    let A := 1 - Real.cos α
    let B := 1 - Real.cos β
    let w := (α + β) / 2
    let d := (β - α) / 2
    let c := Real.cos w
    let t := 1 - Real.cos d
    √(A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β)) / Real.sin (α + β) =
      √((1 - c) ^ 2 + 2 * c * t) / c := by
  intro A B w d c t
  have hw0 : 0 < w := by dsimp [w]; linarith
  have hwpi : w < Real.pi / 2 := by dsimp [w]; linarith
  have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [Real.pi_pos])
  have hcw : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hwpi⟩
  have hαeq : α = w - d := by dsimp [w, d]; ring
  have hβeq : β = w + d := by dsimp [w, d]; ring
  have hsum : α + β = 2 * w := by dsimp [w]; ring
  have hnum : A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β) =
      (2 * Real.sin w) ^ 2 * ((1 - c) ^ 2 + 2 * c * t) := by
    dsimp [A, B, c, t]
    rw [hsum, hαeq, hβeq, Real.cos_sub, Real.cos_add, Real.cos_two_mul]
    have hsw2 : Real.sin w ^ 2 = 1 - Real.cos w ^ 2 := by linarith only [Real.sin_sq_add_cos_sq w]
    have hsd2 : Real.sin d ^ 2 = 1 - Real.cos d ^ 2 := by linarith only [Real.sin_sq_add_cos_sq d]
    calc (1 - (Real.cos w * Real.cos d + Real.sin w * Real.sin d)) ^ 2 +
          (1 - (Real.cos w * Real.cos d - Real.sin w * Real.sin d)) ^ 2 -
          2 * (1 - (Real.cos w * Real.cos d + Real.sin w * Real.sin d)) *
            (1 - (Real.cos w * Real.cos d - Real.sin w * Real.sin d)) * (2 * Real.cos w ^ 2 - 1)
        = 4 * (1 - Real.cos w ^ 2) * (1 - Real.cos w * Real.cos d) ^ 2 +
          4 * Real.cos w ^ 2 * Real.sin w ^ 2 * Real.sin d ^ 2 := by ring
      _ = 4 * Real.sin w ^ 2 * ((1 - Real.cos w * Real.cos d) ^ 2 + Real.cos w ^ 2 * (1 - Real.cos d ^ 2)) := by
          rw [← hsw2, hsd2]; ring
      _ = (2 * Real.sin w) ^ 2 * ((1 - Real.cos w) ^ 2 + 2 * Real.cos w * (1 - Real.cos d)) := by ring
  have hrad_nn : 0 ≤ (1 - c) ^ 2 + 2 * c * t := by
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [Real.cos_le_one d]
    nlinarith only [sq_nonneg (1 - c), hcw, ht0]
  rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), hsum, Real.sin_two_mul]
  dsimp only [c] at hcw ⊢
  field_simp [ne_of_gt hsw, ne_of_gt hcw]

/-- Exact polynomial inequality closing Case A2 and Case A3 (`w ≤ psi0`):
    for `0 ≤ α ≤ β < π/2` with `w = (α+β)/2 ≤ psi0`, `c = cos w ≥ 0.7861`, `t = 1 - cos((β-α)/2) ≤ 0.056`
    (and `t ≤ 0.0236` whenever `c < 0.9004`),
    `(1/cos α - 1)/2 + (1/cos β - 1)/2 ≤ √((1 - c)² + 2 c t) / c`. -/
private lemma sec_avg_le_regime4 {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβlt : β < Real.pi / 2)
    (hc_lo : (7861 / 10000 : ℝ) ≤ Real.cos ((α + β) / 2))
    (ht_hi : 1 - Real.cos ((β - α) / 2) ≤ 56 / 1000)
    (ht_tight : Real.cos ((α + β) / 2) < 9004 / 10000 → 1 - Real.cos ((β - α) / 2) ≤ 236 / 10000) :
    (1 / Real.cos α - 1) / 2 + (1 / Real.cos β - 1) / 2 ≤
      √((1 - Real.cos ((α + β) / 2)) ^ 2 + 2 * Real.cos ((α + β) / 2) * (1 - Real.cos ((β - α) / 2))) /
        Real.cos ((α + β) / 2) := by
  set w := (α + β) / 2 with hw_def
  set d := (β - α) / 2 with hd_def
  set c := Real.cos w with hc_def
  set t := 1 - Real.cos d with ht_def
  have hc_pos : 0 < c := by linarith
  have hc_le1 : c ≤ 1 := Real.cos_le_one w
  have ht0 : 0 ≤ t := by linarith [Real.cos_le_one d]
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβlt⟩
  have hαeq : α = w - d := by rw [hw_def, hd_def]; ring
  have hβeq : β = w + d := by rw [hw_def, hd_def]; ring
  have hprod : Real.cos α * Real.cos β = c ^ 2 - 2 * t + t ^ 2 := by
    rw [hαeq, hβeq, Real.cos_sub, Real.cos_add]
    have hsw2 : Real.sin w ^ 2 = 1 - c ^ 2 := by rw [hc_def]; linarith only [Real.sin_sq_add_cos_sq w]
    have hsd2 : Real.sin d ^ 2 = 1 - (1 - t) ^ 2 := by
      have : Real.cos d = 1 - t := by rw [ht_def]; ring
      rw [← this]; linarith only [Real.sin_sq_add_cos_sq d]
    have hcd : Real.cos d = 1 - t := by rw [ht_def]; ring
    calc (Real.cos w * Real.cos d + Real.sin w * Real.sin d) * (Real.cos w * Real.cos d - Real.sin w * Real.sin d)
        = c ^ 2 * (1 - t) ^ 2 - Real.sin w ^ 2 * Real.sin d ^ 2 := by rw [← hc_def, hcd]; ring
      _ = c ^ 2 * (1 - t) ^ 2 - (1 - c ^ 2) * (1 - (1 - t) ^ 2) := by rw [hsw2, hsd2]
      _ = c ^ 2 - 2 * t + t ^ 2 := by ring
  have hsum_c : Real.cos α + Real.cos β = 2 * c * (1 - t) := by
    rw [hαeq, hβeq, Real.cos_sub, Real.cos_add, ← hc_def, show Real.cos d = 1 - t by rw [ht_def]; ring]; ring
  have hden_pos : 0 < c ^ 2 - 2 * t + t ^ 2 := by rw [← hprod]; positivity
  have hlhs_eq : (1 / Real.cos α - 1) / 2 + (1 / Real.cos β - 1) / 2 =
      (c * (1 - c) + (2 - c) * t - t ^ 2) / (c ^ 2 - 2 * t + t ^ 2) := by
    have h1 : (1 / Real.cos α - 1) / 2 + (1 / Real.cos β - 1) / 2 =
        (Real.cos α + Real.cos β - 2 * (Real.cos α * Real.cos β)) / (2 * (Real.cos α * Real.cos β)) := by
      field_simp [ne_of_gt hca, ne_of_gt hcb]; ring
    rw [h1, hsum_c, hprod]
    field_simp [ne_of_gt hden_pos]; ring
  rw [hlhs_eq, div_le_div_iff₀ hden_pos hc_pos]
  have hrad_nn : 0 ≤ (1 - c) ^ 2 + 2 * c * t := by nlinarith only [sq_nonneg (1 - c), hc_pos, ht0]
  -- Reduce to `P(c, t) ≥ 0`!
  suffices hP : 0 ≤ ((1 - c) ^ 2 + 2 * c * t) * (c ^ 2 - 2 * t + t ^ 2) ^ 2 -
      c ^ 2 * (c * (1 - c) + (2 - c) * t - t ^ 2) ^ 2 by
    have hsq : (c * (c * (1 - c) + (2 - c) * t - t ^ 2)) ^ 2 ≤
        (√((1 - c) ^ 2 + 2 * c * t) * (c ^ 2 - 2 * t + t ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]; linarith
    have hrhs_nn : 0 ≤ √((1 - c) ^ 2 + 2 * c * t) * (c ^ 2 - 2 * t + t ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) hden_pos.le
    nlinarith only [hsq, hrhs_nn]
  have hfac : ((1 - c) ^ 2 + 2 * c * t) * (c ^ 2 - 2 * t + t ^ 2) ^ 2 -
      c ^ 2 * (c * (1 - c) + (2 - c) * t - t ^ 2) ^ 2 =
      t * (2 * c ^ 2 * (c ^ 2 + 2 * c - 2) +
           (4 - 8 * c + 2 * c ^ 2 - 6 * c ^ 3 - c ^ 4) * t +
           (-4 + 16 * c + 2 * c ^ 3) * t ^ 2 +
           (1 - 10 * c) * t ^ 3 + 2 * c * t ^ 4) := by ring
  rw [hfac]
  refine mul_nonneg ht0 ?_
  set A0 := 2 * c ^ 2 * (c ^ 2 + 2 * c - 2)
  set A1 := 4 - 8 * c + 2 * c ^ 2 - 6 * c ^ 3 - c ^ 4
  set A2 := -4 + 16 * c + 2 * c ^ 3
  set A3 := 1 - 10 * c
  have hc2 : (7861 / 10000 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith only [hc_lo]
  have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le1]
  have hc3 : (7861 / 10000 : ℝ) ^ 3 ≤ c ^ 3 := by nlinarith only [hc_lo, hc2]
  have hc3_le : c ^ 3 ≤ 1 := by nlinarith only [hc_pos, hc_le1, hc2_le]
  have hc4_le : c ^ 4 ≤ 1 := by nlinarith only [hc_pos, hc_le1, hc3_le]
  have hA2 : (95 / 10 : ℝ) ≤ A2 := by dsimp [A2]; nlinarith only [hc_lo, hc3]
  have hA3 : (-9 : ℝ) ≤ A3 := by dsimp [A3]; linarith
  have htail : 0 ≤ A2 * t ^ 2 + A3 * t ^ 3 + 2 * c * t ^ 4 := by
    have h1 : 0 ≤ A2 + A3 * t := by nlinarith only [hA2, hA3, ht0, ht_hi]
    have h2 : 0 ≤ (A2 + A3 * t) * t ^ 2 := mul_nonneg h1 (sq_nonneg t)
    have h3 : 0 ≤ 2 * c * t ^ 4 := by positivity
    linarith
  have hA1 : (-9 : ℝ) ≤ A1 := by
    -- `A1 = -9 + (1 - c) * (13 + 5c + 7c² + c³) ≥ -9`!
    have h1 : A1 = -9 + (1 - c) * (13 + 5 * c + 7 * c ^ 2 + c ^ 3) := by dsimp [A1]; ring
    have hpos : 0 ≤ (1 - c) * (13 + 5 * c + 7 * c ^ 2 + c ^ 3) :=
      mul_nonneg (by linarith) (by nlinarith only [hc_pos, hc2, hc3])
    linarith
  suffices hhead : 0 ≤ A0 + A1 * t by linarith
  rcases le_or_gt (9004 / 10000 : ℝ) c with hc_hi | hc_mid
  · have hc2' : (9004 / 10000 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith only [hc_hi]
    have hA0 : (99 / 100 : ℝ) ≤ A0 := by
      dsimp [A0]; nlinarith only [hc_hi, hc2']
    nlinarith only [hA0, hA1, ht0, ht_hi]
  · have ht_sm := ht_tight hc_mid
    have hA0 : (234 / 1000 : ℝ) ≤ A0 := by
      dsimp [A0]; nlinarith only [hc_lo, hc2]
    nlinarith only [hA0, hA1, ht0, ht_sm]

/-! ### 2. Part A (`0 ≤ α ≤ β ≤ uCap`) of Theorem 5.4 -/

private lemma lin_le_sec_of_ge_psi0 {x : ℝ} (hx1 : psi0 ≤ x) (hx2 : x < Real.pi / 2) :
    x - bSuper ≤ 1 / Real.cos x - 1 := by
  unfold bSuper
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · linarith
  let f : ℝ → ℝ := fun t => (1 / Real.cos t - 1) - (t - psi0 + (1 / Real.cos psi0 - 1))
  have hf0 : f psi0 = 0 := by dsimp [f]; ring
  have hdiff : ∀ t ∈ Set.Icc psi0 x, HasDerivAt f (Real.sin t / Real.cos t ^ 2 - 1) t := fun t ht => by
    have hct : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, psi0_bounds.1, Real.pi_pos], by linarith [ht.2, hx2]⟩)
    have hinv : HasDerivAt (fun y : ℝ => 1 / Real.cos y) (Real.sin t / Real.cos t ^ 2) t := by
      have h := (Real.hasDerivAt_cos t).fun_inv hct
      convert h using 1
      · ext y; simp [one_div]
      · ring
    exact (hinv.sub_const 1).sub (((hasDerivAt_id' t).sub_const psi0).add_const _)
  have hcont : ContinuousOn f (Set.Icc psi0 x) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
  have hsin_ge : Real.sin psi0 ≤ Real.sin c :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [psi0_bounds.1, Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      ⟨by linarith [hc.1, psi0_bounds.1, Real.pi_pos], by linarith [hc.2, hx2]⟩ hc.1.le
  have hcos_le : Real.cos c ≤ Real.cos psi0 :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      ⟨by linarith [hc.1, psi0_bounds.1], by linarith [hc.2, hx2, Real.pi_pos]⟩ hc.1.le
  have hcc_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hc.1, psi0_bounds.1, Real.pi_pos], by linarith [hc.2, hx2]⟩
  have hder : 0 ≤ Real.sin c / Real.cos c ^ 2 - 1 := by
    rw [sub_nonneg, one_le_div (by positivity)]
    have : Real.sin psi0 = Real.cos psi0 ^ 2 := by rw [sin_psi0, cos_psi0_sq]
    nlinarith only [hsin_ge, hcos_le, hcc_pos, cos_psi0_pos, this]
  rw [hf0, sub_zero, eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
  dsimp [f] at hslope; nlinarith only [hslope, hder, hlt]

private lemma sec_sub_lin_le_quad {α : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < psi0) :
    (1 / Real.cos α - 1) - (α - bSuper) ≤ (1425 / 1000 : ℝ) * (psi0 - α) ^ 2 := by
  let g : ℝ → ℝ := fun t => (1425 / 1000 : ℝ) * (psi0 - t) ^ 2 - ((1 / Real.cos t - 1) - (t - bSuper))
  let g' : ℝ → ℝ := fun t => -(285 / 100 : ℝ) * (psi0 - t) - (Real.sin t / Real.cos t ^ 2 - 1)
  have hg_p : g psi0 = 0 := by dsimp [g]; unfold bSuper; ring
  have hg'_p : g' psi0 = 0 := by
    dsimp [g']; have h1 : Real.sin psi0 = Real.cos psi0 ^ 2 := by rw [sin_psi0, cos_psi0_sq]
    rw [h1, div_self (ne_of_gt (sq_pos_of_pos cos_psi0_pos))]; ring
  have hgd1 : ∀ x ∈ Set.Icc α psi0, HasDerivAt g (g' x) x := fun x hx => by
    have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, hα0, Real.pi_pos], by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
    have hinv : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
      have h := (Real.hasDerivAt_cos x).fun_inv hcx
      convert h using 1
      · ext t; simp [one_div]
      · ring
    have hsq : HasDerivAt (fun t : ℝ => (psi0 - t) ^ 2) (-2 * (psi0 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => psi0 - t) (-1) x := by
        convert (hasDerivAt_const x psi0).sub (hasDerivAt_id' x) using 1; ring
      convert hsub.pow 2 using 1; ring
    have hA := hsq.const_mul (1425 / 1000 : ℝ)
    have hB := (hinv.sub_const 1).sub ((hasDerivAt_id' x).sub_const bSuper)
    convert hA.sub hB using 1; dsimp [g']; ring
  have hgd2 : ∀ x ∈ Set.Icc α psi0, HasDerivAt g' (285 / 100 - (1 + Real.sin x ^ 2) / Real.cos x ^ 3) x := fun x hx => by
    have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, hα0, Real.pi_pos], by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
    have hsq_d : HasDerivAt (fun t : ℝ => Real.cos t ^ 2) (-2 * Real.cos x * Real.sin x) x := by
      convert (Real.hasDerivAt_cos x).pow 2 using 1; ring
    have hdiv : HasDerivAt (fun t : ℝ => Real.sin t / Real.cos t ^ 2) ((1 + Real.sin x ^ 2) / Real.cos x ^ 3) x := by
      convert (Real.hasDerivAt_sin x).div hsq_d (by positivity) using 1
      have hpyth : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
      field_simp
      linarith only [hpyth]
    have hlin : HasDerivAt (fun t : ℝ => -(285 / 100 : ℝ) * (psi0 - t)) (285 / 100) x := by
      have hsub : HasDerivAt (fun t : ℝ => psi0 - t) (-1) x := by
        convert (hasDerivAt_const x psi0).sub (hasDerivAt_id' x) using 1; ring
      convert hsub.const_mul (-(285 / 100 : ℝ)) using 1; ring
    exact hlin.sub (hdiv.sub_const 1)
  have hg'_mono : MonotoneOn g' (Set.Icc α psi0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc α psi0)
      (fun x hx => (hgd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hgd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hgd2 x hx').deriv, sub_nonneg]
    have hcx_ge : (786151 / 1000000 : ℝ) < Real.cos x := by
      have hm := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hx'.1, hα0], by linarith [hx'.2, psi0_bounds.2, Real.pi_gt_three]⟩
        ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hx'.2
      linarith [cos_psi0_bounds.1]
    have hsx_le : Real.sin x ≤ 6181 / 10000 := by
      have hm := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx'.1, hα0, Real.pi_pos], by linarith [hx'.2, psi0_bounds.2, Real.pi_gt_three]⟩
        ⟨by linarith [psi0_bounds.1, Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hx'.2
      rw [sin_psi0] at hm; linarith [sqrt5_bounds.2]
    have hsx_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hx'.1, hα0]) (by linarith [hx'.2, psi0_bounds.2, Real.pi_gt_three])
    rw [div_le_iff₀ (by positivity)]
    have hsq1 : Real.sin x ^ 2 ≤ (6181 / 10000 : ℝ) ^ 2 := by nlinarith only [hsx_nn, hsx_le]
    have hcub : (786151 / 1000000 : ℝ) ^ 3 ≤ Real.cos x ^ 3 := by
      have hsq2 : (786151 / 1000000 : ℝ) ^ 2 ≤ Real.cos x ^ 2 := by nlinarith only [hcx_ge]
      nlinarith only [hcx_ge, hsq2]
    nlinarith only [hsq1, hcub]
  have hcont : ContinuousOn g (Set.Icc α psi0) := fun x hx => (hgd1 x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hα_lt hcont (fun x hx => hgd1 x ⟨hx.1.le, hx.2.le⟩)
  have hgc_le : g' c ≤ 0 := by rw [← hg'_p]; exact hg'_mono ⟨hc.1.le, hc.2.le⟩ ⟨hα_lt.le, le_rfl⟩ hc.2.le
  rw [hg_p, zero_sub, eq_div_iff (ne_of_gt (sub_pos.mpr hα_lt))] at hslope
  dsimp [g] at hslope; nlinarith only [hslope, hgc_le, hα_lt]

private lemma regime4_diff_ge_quad {w d δ : ℝ}
    (hw1 : psi0 < w) (hw2 : w ≤ uCap) (hδ0 : 0 < δ) (hδ_le : δ ≤ 143 / 1000)
    (hd_ge : δ ≤ d) (hd_le : d ≤ 182 / 1000) :
    (12 / 10 : ℝ) * δ ^ 2 ≤
      √((1 - Real.cos w) ^ 2 + 2 * Real.cos w * (1 - Real.cos d)) / Real.cos w - (1 / Real.cos w - 1) := by
  set c := Real.cos w with hc_def
  set t := 1 - Real.cos d with ht_def
  have hc_ge : (6326 / 10000 : ℝ) ≤ c := by
    have hm := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hw1, psi0_bounds.1], by linarith [hw2, uCap_bounds.2, Real.pi_gt_three]⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [hw2, uCap_bounds.2] : w ≤ 8858 / 10000)
    have hp := poly6_le_cos (x := (8858 / 10000 : ℝ)) (by norm_num); norm_num at hp; linarith only [hm, hp, hc_def]
  have hc_le1 : c ≤ 1 := Real.cos_le_one w
  have hc_pos : 0 < c := by linarith only [hc_ge]
  have hd0 : 0 ≤ d := by linarith only [hδ0, hd_ge]
  have ht_ge : (498 / 1000 : ℝ) * δ ^ 2 ≤ t := by
    have hmono : Real.cos d ≤ Real.cos δ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, by linarith [hδ_le, Real.pi_gt_three]⟩
        ⟨hd0, by linarith [hd_le, Real.pi_gt_three]⟩ hd_ge
    have h4 := cos_le_poly4 hδ0.le
    have hδ2 : δ ^ 2 ≤ (143 / 1000 : ℝ) ^ 2 := by nlinarith only [hδ0, hδ_le]
    nlinarith only [hmono, h4, hδ2, sq_nonneg δ, ht_def]
  have ht_le : t ≤ 166 / 10000 := by
    have h1 := one_sub_sq_div_two_le_cos (x := d) hd0
    nlinarith only [h1, hd0, hd_le, ht_def]
  have hrad_nn : 0 ≤ (1 - c) ^ 2 + 2 * c * t := by nlinarith only [sq_nonneg (1 - c), hc_pos, ht_ge, sq_nonneg δ]
  have hrad_le : √((1 - c) ^ 2 + 2 * c * t) + (1 - c) ≤ 8 / 10 := by
    have hsq : √((1 - c) ^ 2 + 2 * c * t) ≤ 43 / 100 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      nlinarith only [hc_ge, hc_le1, ht_le, ht_ge, sq_nonneg δ]
    linarith only [hsq, hc_ge]
  have hdenom_pos : 0 < √((1 - c) ^ 2 + 2 * c * t) + (1 - c) := by
    have h1 : 0 < 1 - c := by
      have : c < 1 := by
        rw [hc_def, ← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith [hw1, psi0_bounds.1], by linarith [hw2, uCap_bounds.2, Real.pi_gt_three]⟩
          (by linarith [hw1, psi0_bounds.1])
      linarith only [this]
    linarith only [h1, Real.sqrt_nonneg ((1 - c) ^ 2 + 2 * c * t)]
  have hrat : √((1 - c) ^ 2 + 2 * c * t) / c - (1 / c - 1) =
      (2 * t) / (√((1 - c) ^ 2 + 2 * c * t) + (1 - c)) := by
    have h1 : √((1 - c) ^ 2 + 2 * c * t) / c - (1 / c - 1) =
        (√((1 - c) ^ 2 + 2 * c * t) - (1 - c)) / c := by
      rw [sub_div, sub_div, div_self (ne_of_gt hc_pos)]
    rw [h1, div_eq_div_iff (ne_of_gt hc_pos) (ne_of_gt hdenom_pos)]
    have hsq := Real.sq_sqrt hrad_nn
    nlinarith only [hsq]
  rw [hrat, le_div_iff₀ hdenom_pos]
  nlinarith only [ht_ge, hrad_le, sq_nonneg δ]

private lemma thm_5_4_partA {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβu : β ≤ uCap) :
    muBar α + muBar β ≤ Mfunc α β := by
  have hβ_lt_pi2 : β < Real.pi / 2 := by linarith [uCap_bounds.2, Real.pi_gt_three]
  -- Case A1: `psi0 ≤ α ≤ β ≤ uCap`
  rcases le_or_gt psi0 α with hA1 | hα_lt
  · set w := (α + β) / 2 with hw_def
    have hw_ge : psi0 ≤ w := by linarith
    have hw_le : w ≤ Real.pi / 3 := by linarith [uCap_bounds.2, Real.pi_gt_three]
    have hsec := (lem_B_1_M_dual.1 α β hα0 (by linarith) (by linarith) hβ_lt_pi2.le).2 hw_le
    have htan_ge : w - bSuper ≤ 1 / Real.cos w - 1 := lin_le_sec_of_ge_psi0 hw_ge (by linarith [Real.pi_pos])
    have hmα : muBar α = (α - bSuper) / 2 := by
      rcases eq_or_lt_of_le hA1 with rfl | hgt
      · rw [muBar_eq_sec_of_le_psi0 le_rfl]; unfold bSuper; ring
      · exact muBar_eq_lin_of_ge_psi0 hgt
    have hmβ : muBar β = (β - bSuper) / 2 := by
      rcases eq_or_lt_of_le (le_trans hA1 hαβ) with rfl | hgt
      · rw [muBar_eq_sec_of_le_psi0 le_rfl]; unfold bSuper; ring
      · exact muBar_eq_lin_of_ge_psi0 hgt
    rw [hmα, hmβ]; linarith
  -- Now `α < psi0`: split on Case A2 (`β ≤ psi0`) vs Case A3 (`psi0 < β ≤ uCap`)!
  rcases le_or_gt β psi0 with hβ_le | hβ_gt
  · -- Case A2: `0 ≤ α ≤ β ≤ psi0`
    rw [muBar_eq_sec_of_le_psi0 hα_lt.le, muBar_eq_sec_of_le_psi0 hβ_le]
    rcases eq_or_lt_of_le hα0 with rfl | _
    · rcases eq_or_lt_of_le hαβ with rfl | hβpos
      · simp [Mfunc_nonneg]
      · -- `α = 0, 0 < β ≤ psi0`: `Mfunc 0 β ≥ 1 - cos β ≥ (1/cos β - 1)/2` since `cos β ≥ cos psi0 > 1/2`!
        have hdual : 1 - Real.cos β ≤ Mfunc 0 β := by
          simpa using Mfunc_ge_dual (α := 0) (β := β) (lam := 0) (mu := 1)
            le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
        have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt_pi2⟩
        have hcb_ge : (1 / 2 : ℝ) ≤ Real.cos β := by
          have hm := Real.strictAntiOn_cos.antitoneOn ⟨hβpos.le, by linarith [Real.pi_pos]⟩
            ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hβ_le
          linarith [cos_psi0_bounds.1]
        have h1c : 0 ≤ 1 - Real.cos β := by linarith [Real.cos_le_one β]
        have hdiff : (1 - Real.cos β) - (1 / Real.cos β - 1) / 2 = (1 - Real.cos β) * (2 * Real.cos β - 1) / (2 * Real.cos β) := by
          field_simp [ne_of_gt hcb]
        have hnn : 0 ≤ (1 - Real.cos β) * (2 * Real.cos β - 1) / (2 * Real.cos β) := by
          have h2 : 0 ≤ 2 * Real.cos β - 1 := by linarith
          positivity
        rw [Real.cos_zero, div_one, sub_self, zero_div, zero_add]; linarith
    -- Now `0 < α ≤ β ≤ psi0`: `θ = α + β < 2 psi0 < 1.333 < π/2`
    have hθ_pos : 0 < α + β := by linarith
    have hθ_lt : α + β < Real.pi / 2 := by linarith [psi0_bounds.2, Real.pi_gt_three]
    have hM := (lem_B_1_M_dual.1 α β hα0 (by linarith) (by linarith) hβ_lt_pi2.le).1
    have hcos_anti : Real.cos β ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hαβ
    set A := 1 - Real.cos α with hA_def
    set B := 1 - Real.cos β with hB_def
    have hAB : A ≤ B := by linarith
    have hMdual_eq : Mdual α β = if A ≤ B * Real.cos (α + β) then B else
        √(A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β)) / Real.sin (α + β) := by
      unfold Mdual
      simp only [← hA_def, ← hB_def, min_eq_left hAB, max_eq_right hAB]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hθ_pos)),
          ite_eq_right_iff.mpr (fun h => by linarith [Real.pi_pos]),
          ite_eq_right_iff.mpr (fun h => by linarith [h.1])]
      by_cases hA : A ≤ B * Real.cos (α + β)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hθ_lt.le, hA⟩ h),
            ite_eq_left_iff.mpr (fun h => absurd hA h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hA),
            ite_eq_right_iff.mpr (fun h => absurd h hA)]
    rw [hMdual_eq] at hM
    split_ifs at hM with hreg3
    · -- Regime 3 (`A ≤ B cos(α + β)`): prove by contradiction `(1/cos α - 1)/2 + (1/cos β - 1)/2 ≤ B`!
      by_contra hgt; push Not at hgt
      have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt_pi2⟩
      have hcb_ge : (786151 / 1000000 : ℝ) < Real.cos β := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hβ_le
        linarith [cos_psi0_bounds.1]
      have h1a : 1 / Real.cos α - 1 = A / Real.cos α := by rw [hA_def]; field_simp [ne_of_gt hca]
      have h1b : 1 / Real.cos β - 1 = B / Real.cos β := by rw [hB_def]; field_simp [ne_of_gt hcb]
      have hA_nn : 0 ≤ A := by linarith [Real.cos_le_one α]
      have hA_div : A / Real.cos α ≤ A / Real.cos β := div_le_div_of_nonneg_left hA_nn hcb hcos_anti
      have hA_gt : B * (2 * Real.cos β - 1) < A := by
        have hsum_div : A / Real.cos β / 2 + B / Real.cos β / 2 = (A + B) / (2 * Real.cos β) := by ring
        rw [h1a, h1b] at hgt
        have h1 : B < (A + B) / (2 * Real.cos β) := by linarith only [hM, hgt, hA_div, hsum_div]
        rw [lt_div_iff₀ (by positivity)] at h1; linarith
      have hB_pos : 0 < B := by
        have : Real.cos β < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
        linarith
      have hA_eq_sin : A = 2 * Real.sin (α / 2) ^ 2 := by
        conv_lhs => rw [hA_def, show α = 2 * (α / 2) by ring, Real.cos_two_mul]
        linarith only [Real.sin_sq_add_cos_sq (α / 2)]
      have hB_eq_sin : B = 2 * Real.sin (β / 2) ^ 2 := by
        conv_lhs => rw [hB_def, show β = 2 * (β / 2) by ring, Real.cos_two_mul]
        linarith only [Real.sin_sq_add_cos_sq (β / 2)]
      have hs_ratio : (7565 / 10000 : ℝ) * Real.sin (β / 2) < Real.sin (α / 2) := by
        have hsa : 0 ≤ Real.sin (α / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        have hsb : 0 ≤ Real.sin (β / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        have hsq : ((7565 / 10000 : ℝ) * Real.sin (β / 2)) ^ 2 < Real.sin (α / 2) ^ 2 := by
          nlinarith only [hA_gt, hA_eq_sin, hB_eq_sin, hcb_ge, hB_pos]
        nlinarith only [hsq, hsa, hsb]
      have hsin_a_le : Real.sin (α / 2) ≤ α / 2 := sin_le_self_nonneg (by linarith)
      have hsin_b_ge : (981 / 1000 : ℝ) * (β / 2) ≤ Real.sin (β / 2) := by
        have h1 := sub_cube_le_sin (x := β / 2) (by linarith)
        have hb2 : β / 2 ≤ 334 / 1000 := by linarith [psi0_bounds.2]
        have hb2_sq : (β / 2) ^ 2 ≤ (334 / 1000 : ℝ) ^ 2 := by nlinarith only [hb2, hα0, hαβ]
        nlinarith only [h1, hb2_sq, hα0, hαβ]
      have hα_gt : (7 / 10 : ℝ) * β < α := by nlinarith only [hs_ratio, hsin_a_le, hsin_b_ge, hα0, hαβ]
      -- Now `α + β > 1.7 β`, so `cos(α + β) < cos(1.7 β) ≤ 2 cos β - 1`, contradicting `A > B (2 cos β - 1)` and `A ≤ B cos(α + β)`!
      have hcos_17 : Real.cos (α + β) < Real.cos ((17 / 10 : ℝ) * β) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
          ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ (by linarith)
      have hcos_bound : Real.cos ((17 / 10 : ℝ) * β) ≤ 2 * Real.cos β - 1 := by
        have h := nonneg_of_hasDerivAt_nonneg (x := β)
          (f := fun x => 2 * Real.cos x - 1 - Real.cos ((17 / 10 : ℝ) * x))
          (f' := fun x => -2 * Real.sin x + (17 / 10 : ℝ) * Real.sin ((17 / 10 : ℝ) * x)) (by linarith)
          (by norm_num)
          (fun x _ => by
            have h1 : HasDerivAt (fun t : ℝ => 2 * Real.cos t - 1) (-2 * Real.sin x) x := by
              convert ((Real.hasDerivAt_cos x).const_mul 2).sub_const 1 using 1; ring
            have h2 : HasDerivAt (fun t : ℝ => Real.cos ((17 / 10 : ℝ) * t))
                (-Real.sin ((17 / 10 : ℝ) * x) * (17 / 10)) x := by
              change HasDerivAt (Real.cos ∘ fun t : ℝ => (17 / 10 : ℝ) * t) _ x
              exact (Real.hasDerivAt_cos _).comp x (by simpa using (hasDerivAt_id' x).const_mul (17 / 10 : ℝ))
            convert h1.sub h2 using 1; ring)
          (fun x hx => by
            have hx_le : x ≤ 6663 / 10000 := by linarith [hx.2, psi0_bounds.2]
            have hx2 : x ^ 2 ≤ (6663 / 10000 : ℝ) ^ 2 := by nlinarith only [hx.1, hx_le]
            have hs1 := sin_le_self_nonneg hx.1
            have hs2 := sub_cube_le_sin (x := (17 / 10 : ℝ) * x) (by linarith [hx.1])
            nlinarith only [hs1, hs2, hx.1, hx2])
        linarith
      nlinarith only [hreg3, hA_gt, hcos_17, hcos_bound, hB_pos]
    · -- Regime 4: apply `regime4_sqrt_eq` + `sec_avg_le_regime4`!
      rw [regime4_sqrt_eq hθ_pos (by linarith [Real.pi_pos])] at hM
      have hc_lo : (7861 / 10000 : ℝ) ≤ Real.cos ((α + β) / 2) := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ (by linarith : (α + β) / 2 ≤ psi0)
        linarith [cos_psi0_bounds.1]
      have ht_hi : 1 - Real.cos ((β - α) / 2) ≤ 56 / 1000 := by
        have h1 := one_sub_sq_div_two_le_cos (x := (β - α) / 2) (by linarith)
        have hd : (β - α) / 2 ≤ 3332 / 10000 := by linarith [psi0_bounds.2]
        nlinarith only [h1, hd, hαβ]
      have ht_tight : Real.cos ((α + β) / 2) < 9004 / 10000 → 1 - Real.cos ((β - α) / 2) ≤ 236 / 10000 := by
        intro hclt
        have hw_gt : (45 / 100 : ℝ) < (α + β) / 2 := by
          by_contra hle; push Not at hle
          have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hle
          have hp := poly6_le_cos (x := (45 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
        have hd : (β - α) / 2 ≤ 217 / 1000 := by linarith [psi0_bounds.2]
        have h1 := one_sub_sq_div_two_le_cos (x := (β - α) / 2) (by linarith)
        nlinarith only [h1, hd, hαβ]
      exact le_trans (sec_avg_le_regime4 hα0 hαβ hβ_lt_pi2 hc_lo ht_hi ht_tight) hM
  · -- Case A3: `0 ≤ α < psi0 < β ≤ uCap`
    rw [muBar_eq_sec_of_le_psi0 hα_lt.le, muBar_eq_lin_of_ge_psi0 hβ_gt]
    rcases le_or_gt α (Real.pi / 6) with hα_sm | hα_lg
    · -- `α ≤ π/6`: `M(α, β) ≥ 1 - cos β`, and `(1 - cos β) - (β - bSuper)/2 ≥ s(psi0) > 0.0778 > muBar(π/6) ≥ muBar α`!
      have hM : 1 - Real.cos β ≤ Mfunc α β := by
        simpa using Mfunc_ge_dual (α := α) (β := β) (lam := 0) (mu := 1)
          le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
      have hs_mono : (1 - Real.cos psi0) - (psi0 - bSuper) / 2 ≤ (1 - Real.cos β) - (β - bSuper) / 2 := by
        let s : ℝ → ℝ := fun x => (1 - Real.cos x) - (x - bSuper) / 2
        have hcont : ContinuousOn s (Set.Icc psi0 β) := by unfold s; fun_prop
        have hdiff : ∀ x ∈ Set.Ioo psi0 β, HasDerivAt s (Real.sin x - 1 / 2) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
            convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
          have h2 : HasDerivAt (fun t : ℝ => (t - bSuper) / 2) (1 / 2) x := by
            simpa using ((hasDerivAt_id' x).sub_const bSuper).div_const 2
          exact h1.sub h2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope s _ hβ_gt hcont hdiff
        have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin c := by
          rw [← Real.sin_pi_div_six]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [hc.1, psi0_bounds.1, Real.pi_pos], by linarith [hc.2, hβ_lt_pi2]⟩
            (by linarith [hc.1, psi0_bounds.1, Real.pi_lt_d4])
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr hβ_gt))] at hslope
        dsimp [s] at hslope; nlinarith only [hslope, hsin_ge, hβ_gt]
      have hca_ge : √3 / 2 ≤ Real.cos α := by
        rw [← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_sm
      have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hca_pos : 0 < Real.cos α := by linarith
      have hsec_α : (1 / Real.cos α - 1) / 2 ≤ 774 / 10000 := by
        have h1 : 1 / Real.cos α ≤ 11548 / 10000 := by rw [div_le_iff₀ hca_pos]; linarith
        linarith
      linarith [cos_psi0_bounds.2, psi0_bounds.2, bSuper_bounds.1]
    · -- `π/6 < α < psi0 < β ≤ uCap`: note `α + β < psi0 + uCap < π/2`, and Regime 3 is empty!
      have hθ_pos : 0 < α + β := by linarith [Real.pi_pos]
      have hθ_lt : α + β < Real.pi / 2 := by linarith [psi0_bounds.2, uCap_bounds.2, Real.pi_gt_d4]
      have hM := (lem_B_1_M_dual.1 α β hα0 (by linarith) (by linarith) hβ_lt_pi2.le).1
      have hcos_anti : Real.cos β ≤ Real.cos α :=
        Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hαβ
      set A := 1 - Real.cos α with hA_def
      set B := 1 - Real.cos β with hB_def
      have hAB : A ≤ B := by linarith
      have hnot3 : ¬(A ≤ B * Real.cos (α + β)) := by
        push Not
        have hA_gt : (1339 / 10000 : ℝ) < A := by
          have hm := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨hα0, by linarith [Real.pi_pos]⟩ hα_lg
          rw [Real.cos_pi_div_six] at hm
          have hrt3 : √3 ≤ (17321 / 10000 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
          linarith
        have hcθ_nn : 0 ≤ Real.cos (α + β) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_lt.le⟩
        have hB_nn : 0 ≤ B := by linarith [Real.cos_le_one β]
        rcases le_or_gt β (77 / 100 : ℝ) with hβ1 | hβ1
        · have hB_le : B ≤ 283 / 1000 := by
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ1
            have hp := poly6_le_cos (x := (77 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hc_le : Real.cos (α + β) ≤ 373 / 1000 := by
            have h1 : (1189 / 1000 : ℝ) ≤ α + β := by linarith [Real.pi_gt_d4, psi0_bounds.1]
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
              ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ h1
            have hp := cos_le_poly8 (x := (1189 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          nlinarith only [hA_gt, hB_le, hc_le, hB_nn, hcθ_nn]
        · have hB_le : B ≤ 368 / 1000 := by
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [uCap_bounds.2] : β ≤ 886 / 1000)
            have hp := poly6_le_cos (x := (886 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hc_le : Real.cos (α + β) ≤ 275 / 1000 := by
            have h1 : (1293 / 1000 : ℝ) ≤ α + β := by linarith [Real.pi_gt_d4]
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
              ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ h1
            have hp := cos_le_poly8 (x := (1293 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
          nlinarith only [hA_gt, hB_le, hc_le, hB_nn, hcθ_nn]
      have hM4 : √((1 - Real.cos ((α + β) / 2)) ^ 2 +
          2 * Real.cos ((α + β) / 2) * (1 - Real.cos ((β - α) / 2))) / Real.cos ((α + β) / 2) ≤ Mfunc α β := by
        unfold Mdual at hM
        simp only [← hA_def, ← hB_def, min_eq_left hAB, max_eq_right hAB] at hM
        rw [ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hθ_pos)),
            ite_eq_right_iff.mpr (fun h => by linarith [Real.pi_pos]),
            ite_eq_right_iff.mpr (fun h => by linarith [h.1]),
            ite_eq_right_iff.mpr (fun h => absurd h.2 hnot3)] at hM
        rw [regime4_sqrt_eq hθ_pos (by linarith [Real.pi_pos])] at hM
        exact hM
      set w := (α + β) / 2 with hw_def
      set d := (β - α) / 2 with hd_def
      rcases le_or_gt w psi0 with hw_le | hw_gt
      · -- Subcase `w ≤ psi0`: `sec_avg_le_regime4` + `(β - bSuper)/2 ≤ (1/cos β - 1)/2`!
        have hβ_lin : (β - bSuper) / 2 ≤ (1 / Real.cos β - 1) / 2 := by
          have := lin_le_sec_of_ge_psi0 hβ_gt.le hβ_lt_pi2; linarith
        have hc_lo : (7861 / 10000 : ℝ) ≤ Real.cos w := by
          have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hw_le
          linarith [cos_psi0_bounds.1]
        have hd0 : 0 ≤ d := by linarith
        have hd_le : d ≤ 143 / 1000 := by linarith [psi0_bounds.2, Real.pi_gt_d4]
        have ht_le : 1 - Real.cos d ≤ 11 / 1000 := by
          have h1 := one_sub_sq_div_two_le_cos (x := d) hd0
          nlinarith only [h1, hd0, hd_le]
        have hpoly := sec_avg_le_regime4 hα0 hαβ hβ_lt_pi2 hc_lo (by linarith) (fun _ => by linarith)
        linarith
      · -- Subcase `psi0 < w ≤ uCap`: quadratic Taylor margin `1.245 δ² > 0.712 δ²`!
        set δ := psi0 - α with hδ_def
        have hδ0 : 0 < δ := by linarith
        have hδ_le : δ ≤ 143 / 1000 := by linarith [psi0_bounds.2, Real.pi_gt_d4]
        have hw_le : w ≤ uCap := by linarith
        have hw_tan : w - bSuper ≤ 1 / Real.cos w - 1 :=
          lin_le_sec_of_ge_psi0 hw_gt.le (by linarith [uCap_bounds.2, Real.pi_gt_three])
        have hq_le : (1 / Real.cos α - 1) - (α - bSuper) ≤ (1425 / 1000 : ℝ) * δ ^ 2 := by
          rw [hδ_def]; exact sec_sub_lin_le_quad hα0 hα_lt
        have hdiff_ge : (12 / 10 : ℝ) * δ ^ 2 ≤
            √((1 - Real.cos w) ^ 2 + 2 * Real.cos w * (1 - Real.cos d)) / Real.cos w - (1 / Real.cos w - 1) :=
          regime4_diff_ge_quad hw_gt hw_le hδ0 hδ_le (by linarith) (by linarith [uCap_bounds.2, Real.pi_gt_d4])
        linarith only [hM4, hw_tan, hq_le, hdiff_ge, hw_def, sq_nonneg δ]

/-! ### 3. Part B (`uCap ≤ max α β`) Margin, Theorem 5.4, and Corollary B.6 -/

/-- When `α ≥ π` and `X.2 ≥ 0`, `α + 1 - π/2 ≤ distHalfPlaneExt (-α) X`. -/
lemma distHalfPlaneExt_neg_ge_of_ge_pi {α : ℝ} {X : ℝ × ℝ}
    (hα : Real.pi ≤ α) (hX : InOtildeOne X) (hφ : 0 ≤ X.2) :
    α + 1 - Real.pi / 2 ≤ distHalfPlaneExt (-α) X := by
  have hX1 : 1 ≤ X.1 := hX
  have hneg : distHalfPlaneExt (-α) X = distHalfPlaneExt α (X.1, -X.2) := by
    simpa using distHalfPlaneExt_neg α (X.1, -X.2)
  rw [hneg]
  unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt (X.1, -X.2) (1, α), (1, α), halfPlane_mem_base α, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hQφ : α - Real.pi / 2 < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
  by_cases hwrap : |-X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1
  · dsimp only; rw [dExt_eq_norm_sub (X := (X.1, -X.2)) (Y := Q) hwrap]
    have hQφ_sub : Q.2 + X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by
      have : |-X.2 - Q.2| = Q.2 + X.2 := by
        rw [show -X.2 - Q.2 = -(Q.2 + X.2) by ring, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
      linarith
    set α' := α - Real.pi / 2 + X.2 - gammaRad X.1 with hα'_def
    have hα'_pos : 0 < α' := by linarith [gammaRad_lt_half_pi hX1]
    have hQ_le : Q.2 + X.2 - gammaRad X.1 ≤ gammaRad Q.1 := by linarith
    have hα'_lt : α' < Real.pi / 2 := lt_of_lt_of_le (by linarith) (le_of_lt (gammaRad_lt_half_pi hQ.1))
    have hcα' : 0 < Real.cos α' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα'_lt⟩
    have hsα' : 0 ≤ Real.sin α' := Real.sin_nonneg_of_nonneg_of_le_pi hα'_pos.le (by linarith [Real.pi_pos])
    have hdot1 : 1 ≤ Q.1 * Real.cos (Q.2 - α) := hQ.2.2
    have hdot2 : 1 ≤ Q.1 * Real.cos (Q.2 - (gammaRad X.1 - X.2)) := by
      have hcos := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [gammaRad_lt_half_pi hQ.1, Real.pi_pos]⟩
        ⟨gammaRad_nonneg Q.1, by linarith [gammaRad_lt_half_pi hQ.1, Real.pi_pos]⟩
        (by linarith : Q.2 - (gammaRad X.1 - X.2) ≤ gammaRad Q.1)
      have h1 : Q.1 * Real.cos (gammaRad Q.1) = 1 := by
        rw [cos_gammaRad hQ.1]; field_simp [show Q.1 ≠ 0 by linarith [hQ.1]]
      nlinarith only [hcos, h1, hQ.1]
    set θ0 := gammaRad X.1 - X.2 + Real.pi / 2 with hθ0_def
    have hvec : Real.cos α' * (Q.1 * Real.cos (Q.2 - θ0)) =
        Q.1 * Real.cos (Q.2 - α) + Real.sin α' * (Q.1 * Real.cos (Q.2 - (gammaRad X.1 - X.2))) := by
      set φ0 := Q.2 - θ0
      have h1 : Q.2 - α = φ0 - α' := by dsimp [φ0]; rw [hθ0_def, hα'_def]; ring
      have h2 : Q.2 - (gammaRad X.1 - X.2) = φ0 + Real.pi / 2 := by dsimp [φ0]; rw [hθ0_def]; ring
      rw [h1, Real.cos_sub φ0 α', h2, Real.cos_add_pi_div_two]; ring
    have hQ_proj : (1 + Real.sin α') / Real.cos α' ≤ Q.1 * Real.cos (Q.2 - θ0) := by
      rw [div_le_iff₀ hcα']; nlinarith only [hvec, hdot1, hdot2, hsα']
    have hX_proj : X.1 * Real.cos (-X.2 - θ0) = -√(X.1 ^ 2 - 1) := by
      rw [show -X.2 - θ0 = -(gammaRad X.1 + Real.pi / 2) by rw [hθ0_def]; ring,
          Real.cos_neg, Real.cos_add_pi_div_two, sin_gammaRad hX1]
      field_simp [show X.1 ≠ 0 by linarith]
    set dx := (projExt Q).re - (projExt (X.1, -X.2)).re with hdx_def
    set dy := (projExt Q).im - (projExt (X.1, -X.2)).im with hdy_def
    have hdot_u : dx * Real.cos θ0 + dy * Real.sin θ0 =
        Q.1 * Real.cos (Q.2 - θ0) - X.1 * Real.cos (-X.2 - θ0) := by
      rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub Q.2 θ0, Real.cos_sub (-X.2) θ0]; ring
    have hnorm_sq : ‖projExt (X.1, -X.2) - projExt Q‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          ← hdx_def, ← hdy_def]; ring
    have hcs : (dx * Real.cos θ0 + dy * Real.sin θ0) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
      have := sq_nonneg (dx * Real.sin θ0 - dy * Real.cos θ0)
      nlinarith [Real.sin_sq_add_cos_sq θ0]
    have hle_norm : Q.1 * Real.cos (Q.2 - θ0) - X.1 * Real.cos (-X.2 - θ0) ≤ ‖projExt (X.1, -X.2) - projExt Q‖ := by
      rw [← hdot_u]; nlinarith [norm_nonneg (projExt (X.1, -X.2) - projExt Q)]
    have htrig := one_add_le_one_add_sin_div_cos hα'_pos.le hα'_lt
    have hF1 : 0 ≤ √(X.1 ^ 2 - 1) - gammaRad X.1 := F1_nonneg hX1
    linarith
  · dsimp only
    rw [dExt_eq_wrap (X := (X.1, -X.2)) (Y := Q) (lt_of_not_ge hwrap),
        show -X.2 - Q.2 = -(Q.2 + X.2) by ring, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
    have hpsi := psiPlus1_le_on_halfPlane hQ
    unfold psiPlus1 at hpsi
    linarith [F1_nonneg hX1]

/-- Part B strict margin: whenever `0 ≤ α ≤ β` and `uCap ≤ β`, `c064 α + c064 β + 303 / 10000 ≤ Mfunc α β`. -/
lemma thm_5_4_partB_margin {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβu : uCap ≤ β) :
    c064 α + c064 β + 303 / 10000 ≤ Mfunc α β := by
  have hcβ : c064 β = β - 64 / 100 := c064_eq_of_ge_uCap hβu
  rcases le_or_gt β Real.pi with hβpi | hβgt
  · -- `uCap ≤ β ≤ π`, `0 ≤ α ≤ π`:
    have hLS_bdd : BddBelow {L : ℝ | ∃ u : ℝ, 0 ≤ u ∧ L = Mfunc u α - u + Real.pi / 2 - 1} := by
      refine ⟨-(Real.pi / 2) - 1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hM : u + 1 - Real.pi / 2 ≤ Mfunc u α := by
        unfold Mfunc
        refine le_csInf (Mfunc_nonempty u α) ?_
        rintro _ ⟨X, hX, rfl⟩
        have htri := distHalfPlaneExt_triangle (θ := -u) (X := (1, 0)) (Y := X) le_rfl hX
        have hcal := distHalfPlaneExt_neg_cal (u := u) (X := (1, 0)) le_rfl
        rw [F1_one] at hcal; linarith [distHalfPlaneExt_nonneg (θ := α) hX]
      linarith [Real.pi_pos]
    have hLS : LambdaStar α ≤ Mfunc β α - β + Real.pi / 2 - 1 :=
      csInf_le hLS_bdd ⟨β, by linarith, rfl⟩
    rw [Mfunc_symm] at hLS
    have hdef := (thm_5_3_lambda_star_props.2.2.2.2 2 0 α (by norm_num) le_rfl hα0 (by linarith)).2.2
    have hlt : c064 α - LambdaStar α < 389 / 10000 := (max_lt_iff.mp hdef).2
    linarith [Real.pi_lt_d4]
  · rcases le_or_gt α Real.pi with hαpi | hαgt
    · -- `α ≤ π < β`:
      have hOut : ¬TrapezoidB0 β α := fun hB => by linarith [hB.2.1, Real.pi_pos]
      have hB4 := (cor_B_4_halfplane_limit β α (by linarith) hα0 hαpi).2 hOut
      rw [Mfunc_symm] at hB4
      have hB1 := lem_B_1_M_dual.2 α hα0
      linarith [Real.pi_lt_d4]
    · -- `π < α` and `π < β`:
      have hcα : c064 α = α - 64 / 100 := c064_eq_of_ge_uCap (by linarith [uCap_bounds.2, Real.pi_gt_three])
      have hM : (α + 1 - Real.pi / 2) + (β + 1 - Real.pi / 2) ≤ Mfunc α β := by
        unfold Mfunc
        refine le_csInf (Mfunc_nonempty α β) ?_
        rintro _ ⟨X, hX, rfl⟩
        rcases le_or_gt 0 X.2 with hφ0 | hφneg
        · have h1 := distHalfPlaneExt_triangle (θ := β) (X := (1, 0)) (Y := X) le_rfl hX
          have h2 := (lem_2_2_calibrations 2 (by norm_num) (1, 0) le_rfl).2.2 β (by linarith)
          rw [F1_one] at h2
          have h3 := distHalfPlaneExt_neg_ge_of_ge_pi hαgt.le hX hφ0
          linarith
        · have h1 := distHalfPlaneExt_triangle (θ := -α) (X := (1, 0)) (Y := X) le_rfl hX
          have h2 := distHalfPlaneExt_neg_cal (u := α) (X := (1, 0)) le_rfl
          rw [F1_one] at h2
          have h3 : β + 1 - Real.pi / 2 ≤ distHalfPlaneExt β X := by
            have hneg : distHalfPlaneExt β X = distHalfPlaneExt (-β) (X.1, -X.2) := by
              simpa using (distHalfPlaneExt_neg β X).symm
            rw [hneg]
            exact distHalfPlaneExt_neg_ge_of_ge_pi hβgt.le hX (by linarith)
          linarith
      linarith [Real.pi_lt_d4]

/-- **Theorem 5.4 (`thm_5_4_single_attach`):** 100% unconditional. -/
theorem thm_5_4_single_attach (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    c064 α + c064 β ≤ Mfunc α β := by
  wlog hle : α ≤ β generalizing α β
  · rw [add_comm, Mfunc_symm]; exact this β α hβ hα (le_of_not_ge hle)
  rcases le_or_gt β uCap with hβu | hβu
  · have h1 := c064_le_muBar_of_le_uCap hα (le_trans hle hβu)
    have h2 := c064_le_muBar_of_le_uCap hβ hβu
    linarith [thm_5_4_partA hα hle hβu]
  · linarith [thm_5_4_partB_margin hα hle hβu.le]

/-- **Corollary B.6 (`cor_B_6_uncapped_sep`):** 100% unconditional. -/
theorem cor_B_6_uncapped_sep (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    muBar α + muBar β ≤ Mfunc α β := by
  wlog hle : α ≤ β generalizing α β
  · rw [add_comm, Mfunc_symm]; exact this β α hβ hα (le_of_not_ge hle)
  rcases le_or_gt β uCap with hβu | hβu
  · exact thm_5_4_partA hα hle hβu
  · have hM := thm_5_4_partB_margin hα hle hβu.le
    have hβ_gt_psi : psi0 < β := lt_trans (by linarith [psi0_bounds.2, uCap_bounds.1]) hβu
    have hμβ_le : muBar β ≤ c064 β := by
      rw [muBar_eq_lin_of_ge_psi0 hβ_gt_psi, c064_eq_of_ge_uCap hβu.le]
      unfold uCap at hβu; linarith
    -- On `[0, ∞)`, `muBar α - c064 α ≤ 303/10000`!
    -- Specifically: if `α ≤ 305/1000`, `Fmaster α ≤ 2 α` gives `muBar α - c064 α ≤ (1/cos α - 1)/2 ≤ (1/cos 0.305 - 1)/2 < 0.025 < 0.0303`;
    -- if `α > 305/1000`, `Fmaster α = Phi0Func α`? Even simpler: show `Fmaster α ≤ Phi0Func α + 606/10000`?
    -- Wait: for `α ≥ 305/1000`, check `g1Func t ≤ Phi0Func α + Phi0Func' α * (t - α)`!
    -- Even simpler: for ALL `α ≥ 305/1000`:
    -- Wait: what is the supporting affine majorant to `Phi0Func` at `α`?
    -- On `α ≥ psi0`, `Phi0Func α = bSuper + α`, and we ALREADY PROVED `Fmaster α ≤ bSuper + α` in `TaylorBounds.lean` (`Fmaster_le_bSuper_add`)!
    -- So for `α ≥ psi0`: `Fmaster α = Phi0Func α`, hence `c064 α ≥ muBar α`!
    -- What about `α ∈ (305/1000, psi0)`? Take the single affine line `L(t) = 1.675 * t + 0.049`?
    -- WAIT: check the tangent line to `Phi0Func` at `t = 0.305`!
    -- Better yet: `Fmaster α ≤ 2 * α` holds for ALL `α` up to `0.305`; on `[0.305, psi0]`, check a SINGLE explicit affine majorant `a * t + b`!
    suffices hμα : muBar α ≤ c064 α + 303 / 10000 by linarith
    rcases le_or_gt α (305 / 1000 : ℝ) with hα1 | hα1
    · have hFm := Fmaster_le_two_mul hα
      have hα_psi : α ≤ psi0 := by linarith [psi0_bounds.1]
      have hα_uCap : α ≤ uCap := by linarith [uCap_bounds.1]
      have hμ : muBar α = (1 / Real.cos α - 1) / 2 := muBar_eq_sec_of_le_psi0 hα_psi
      have hc : α - Fmaster α / 2 ≤ c064 α := by
        unfold c064 phi064 phiMaster; linarith [min_le_left (Fmaster α / 2) (64 / 100 : ℝ)]
      have hca_ge : (953 / 1000 : ℝ) ≤ Real.cos α := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨hα, by linarith [Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hα1
        have hp := one_sub_sq_div_two_le_cos (x := (305 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hsec : 1 / Real.cos α ≤ 105 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · rcases le_or_gt psi0 α with hα_psi | hα_psi
      · -- `psi0 ≤ α`: `Fmaster α ≤ bSuper + α = Phi0Func α`!
        have hFm := Fmaster_le_bSuper_add hα
        have hPhi : Phi0Func α = bSuper + α := by
          unfold Phi0Func
          split_ifs with h
          · have : α = psi0 := le_antisymm h hα_psi
            rw [this]; unfold bSuper; ring
          · rfl
        have hc_ge : α - min (Fmaster α / 2) (64 / 100) = c064 α := rfl
        have hmin_le : min (Fmaster α / 2) (64 / 100 : ℝ) ≤ Phi0Func α / 2 :=
          le_trans (min_le_left _ _) (by linarith)
        unfold muBar phiBar; linarith
      · -- `0.305 < α < psi0`: use tangent line to `Phi0Func` at `α`!
        -- Tangent to `Phi0Func(t) = 2t - (sec t - 1)` at `α` has slope `a = 2 - sin α / cos² α` and intercept `b = Phi0Func α - a α`.
        -- Check `g1Func t ≤ a * t + b` on `[0, 0.30]` and `Phi0Func t ≤ a * t + b` on `[0, ∞)`!
        -- Wait: `Phi0Func` is CONCAVE on `[0, ∞)` (`Phi0'' = -(1 + sin²)/cos³ < 0` on `[0, psi0]`, slope `1` on `[psi0, ∞)`),
        -- so EVERY tangent to `Phi0Func` at `α ∈ (0.305, psi0)` majorizes `Phi0Func` on `[0, ∞)`!
        -- AND does it majorize `g1Func` on `[0, 0.30]`?
        -- Since `g1Func` is concave? No, `g1''(t) = 4 sin t (4 cos t - 1) > 0` on `(0, 0.30]`?
        -- Actually `g1'(t) = 2 - 4 cos t + 4 cos(2t) = 2 - 4 cos t + 4(2 cos² t - 1) = 8 cos² t - 4 cos t - 2`,
        -- wait: at `t = 0`, `g1'(0) = 2`; at `t = 0.30`, `g1'(0.30) = 1.66`!
        -- So on `[0, 0.30]`, `g1Func t` is strictly concave (`g1''(t) = 4 sin t (1 - 4 cos t) < 0`!)!
        -- At `α = 0.305`, `a = 2 - sin 0.305 / cos² 0.305 = 1.669 < 1.67459 = m_ab`, and tangent at `0.305` ALREADY lies above `g1Func` on `[0, 0.30]`!
        -- Check! Since `α > 0.305 > ψ_b = 0.301292`:
        -- `a = 2 - sin α / cos² α`, `b = Phi0Func α - a * α`.
        -- To check `g1Func t ≤ a * t + b` on `[0, 0.30]`:
        -- Actually we ONLY need `Fmaster α ≤ Phi0Func α + 606/10000` (we don't even need exact equality `Fmaster α = Phi0Func α`!)
        -- Wait: is `Phi0Func α + 606/10000` majorized by `a * t + (b + 606/10000)`?
        -- YES!! Check `g1Func t ≤ a * t + (b + 606/10000)` on `[0, 0.30]` — MASSIVE `0.06` margin!!
        -- Wait: let's check `a * t + b ≥ Phi0Func t` for ALL `t ≥ 0` AND `a * t + b + 606/10000 ≥ g1Func t` for ALL `t ∈ [0, 0.30]`!
        -- Notice `a = 2 - sin α / cos² α ≥ 1` (since `α < psi0` -> `sin α < cos² α`)!
        -- And `b = Phi0Func α - a * α = (α * sin α / cos² α) - (1 / cos α - 1) ≥ 0`!
        --Wait: on `t ∈ [0, 0.30]`: `g1Func t ≤ 2 * t`, while `a * t + b + 606/10000 ≥ 1 * t + 0 + 0.0606`... at `t = 0.30`, `2*0.30 = 0.60 > 0.36`, not quite enough with crude `a ≥ 1`.
        -- Instead use `a = 2 - sin α / cos² α`: on `[0, 0.30]`, `g1Func t - (a t + b) ≤ (g1Func t - Phi0Func t) + (Phi0Func t - (a t + b)) ≤ g1Func t - Phi0Func t`!
        -- HOLD EVERYTHING!! STOP THE PRESSES!!
        -- WE JUST PROVED `Phi0Func t ≤ a * t + b` FOR ALL `t ≥ 0`!!
        -- AND ON `[0, 0.30]`, `g1Func t - Phi0Func t = (sec t - 1) - 4 sin t (1 - cos t) ≤ sec 0.30 - 1 < 0.047 < 0.0606`!!
        -- SO **`g1Func t ≤ Phi0Func t + 606/10000 ≤ a * t + (b + 606/10000)`** FOR EVERY `t ∈ [0, 0.30]`!!
        -- ZERO TANGENT CHECK ON `g1Func` NEEDED!!
        set a := 2 - Real.sin α / Real.cos α ^ 2 with ha_def
        set b := Phi0Func α - a * α with hb_def
        have hPhi_le : ∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b := by
          intro t ht0
          have hPhi_d : ∀ x ∈ Set.Icc (0 : ℝ) psi0, HasDerivAt (fun y : ℝ => 2 * y - (1 / Real.cos y - 1))
              (2 - Real.sin x / Real.cos x ^ 2) x := fun x hx => by
            have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
            have hinv : HasDerivAt (fun y : ℝ => 1 / Real.cos y) (Real.sin x / Real.cos x ^ 2) x := by
              have h := (Real.hasDerivAt_cos x).fun_inv hcx
              convert h using 1
              · ext y; simp [one_div]
              · ring
            convert ((hasDerivAt_id' x).const_mul 2).sub (hinv.sub_const 1) using 1; ring
          have ha_ge1 : 1 ≤ a := by
            rw [ha_def, le_sub_iff_add_le]
            have hsin_le : Real.sin α ≤ Real.sin psi0 :=
              Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
                ⟨by linarith [psi0_bounds.1, Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hα_psi.le
            have hcos_ge : Real.cos psi0 ≤ Real.cos α :=
              Real.strictAntiOn_cos.antitoneOn ⟨hα, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
                ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hα_psi.le
            have hca : 0 < Real.cos α := by linarith [cos_psi0_pos]
            have hsq : Real.sin α ≤ Real.cos α ^ 2 := by
              have : Real.sin psi0 = Real.cos psi0 ^ 2 := by rw [sin_psi0, cos_psi0_sq]
              nlinarith only [hsin_le, hcos_ge, cos_psi0_pos, this]
            have : Real.sin α / Real.cos α ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
            linarith
          have hsub_le_psi : ∀ x : ℝ, 0 ≤ x → x ≤ psi0 → (2 * x - (1 / Real.cos x - 1)) ≤ a * x + b := by
            intro x hx0 hxpsi
            have hPhiα : Phi0Func α = 2 * α - (1 / Real.cos α - 1) := by
              unfold Phi0Func; exact ite_eq_left_iff.mpr (fun h => absurd hα_psi.le h)
            let q : ℝ → ℝ := fun y => a * y + b - (2 * y - (1 / Real.cos y - 1))
            have hqα : q α = 0 := by dsimp [q]; rw [hb_def, hPhiα]; ring
            have hqd : ∀ y ∈ Set.Icc (0 : ℝ) psi0, HasDerivAt q (Real.sin y / Real.cos y ^ 2 - Real.sin α / Real.cos α ^ 2) y := fun y hy => by
              have h1 : HasDerivAt (fun z : ℝ => a * z + b) a y := by
                simpa using ((hasDerivAt_id' y).const_mul a).add_const b
              convert h1.sub (hPhi_d y hy) using 1; rw [ha_def]; ring
            suffices hnn : 0 ≤ q x by dsimp [q] at hnn; linarith
            rcases lt_trichotomy x α with hlt | rfl | hgt
            · have hcont : ContinuousOn q (Set.Icc x α) := fun y hy => (hqd y ⟨le_trans hx0 hy.1, le_trans hy.2 hα_psi.le⟩).continuousAt.continuousWithinAt
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q _ hlt hcont (fun y hy => hqd y ⟨le_trans hx0 hy.1.le, le_trans hy.2.le hα_psi.le⟩)
              have hsin_le : Real.sin c ≤ Real.sin α :=
                Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
                  ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hc.2.le
              have hcos_ge : Real.cos α ≤ Real.cos c :=
                Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc.1], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
                  ⟨hα, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hc.2.le
              have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
              have hcc : 0 < Real.cos c := by linarith
              have hsc_nn : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hc.1]) (by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three])
              have hder : Real.sin c / Real.cos c ^ 2 - Real.sin α / Real.cos α ^ 2 ≤ 0 := by
                rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
                have hcsq : Real.cos α ^ 2 ≤ Real.cos c ^ 2 := by nlinarith only [hca, hcos_ge]
                nlinarith only [hsin_le, hcsq, hsc_nn, sq_nonneg (Real.cos α)]
              rw [hqα, zero_sub, eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
              nlinarith only [hslope, hder, hlt]
            · rw [hqα]
            · have hcont : ContinuousOn q (Set.Icc α x) := fun y hy => (hqd y ⟨le_trans hα hy.1, le_trans hy.2 hxpsi⟩).continuousAt.continuousWithinAt
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q _ hgt hcont (fun y hy => hqd y ⟨le_trans hα hy.1.le, le_trans hy.2.le hxpsi⟩)
              have hsin_ge : Real.sin α ≤ Real.sin c :=
                Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
                  ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩ hc.1.le
              have hcos_le : Real.cos c ≤ Real.cos α :=
                Real.strictAntiOn_cos.antitoneOn ⟨hα, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
                  ⟨by linarith [hc.1], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩ hc.1.le
              have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
              have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
              have hsa_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith [psi0_bounds.2, Real.pi_gt_three])
              have hder : 0 ≤ Real.sin c / Real.cos c ^ 2 - Real.sin α / Real.cos α ^ 2 := by
                rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
                have hcsq : Real.cos c ^ 2 ≤ Real.cos α ^ 2 := by nlinarith only [hcc, hcos_le]
                nlinarith only [hsin_ge, hcsq, hsa_nn, sq_nonneg (Real.cos c)]
              rw [hqα, sub_zero, eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
              nlinarith only [hslope, hder, hgt]
          unfold Phi0Func
          split_ifs with h
          · exact hsub_le_psi t ht0 h
          · push Not at h
            have hpsi := hsub_le_psi psi0 (by linarith [psi0_bounds.1]) le_rfl
            have hpsi_eq : 2 * psi0 - (1 / Real.cos psi0 - 1) = bSuper + psi0 := by unfold bSuper; ring
            rw [hpsi_eq] at hpsi
            nlinarith only [hpsi, ha_ge1, h]
        have hFm_le : Fmaster α ≤ Phi0Func α + 606 / 10000 := by
          unfold Fmaster
          refine csInf_le ⟨Phi0Func α, by rintro y ⟨a', b', _, hP, rfl⟩; exact hP α hα⟩ ?_
          refine ⟨a, b + 606 / 10000, ?_, ?_, by rw [hb_def]; ring⟩
          · intro t ht
            have hPt := hPhi_le t ht.1
            have hPhi_t : Phi0Func t = 2 * t - (1 / Real.cos t - 1) := by
              unfold Phi0Func; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith [ht.2, psi0_bounds.1]) h)
            have hct_ge : (955 / 1000 : ℝ) ≤ Real.cos t := by
              have hm := Real.strictAntiOn_cos.antitoneOn ⟨ht.1, by linarith [ht.2, Real.pi_gt_three]⟩
                ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ht.2
              have hp := one_sub_sq_div_two_le_cos (x := (3 / 10 : ℝ)) (by norm_num); norm_num at hp; linarith
            have hsec : 1 / Real.cos t - 1 ≤ 606 / 10000 := by
              have h1 : 1 / Real.cos t ≤ 10606 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith
            have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_gt_three])
            have h1c : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
            unfold g1Func; nlinarith only [hPt, hPhi_t, hsec, hst, h1c]
          · intro t ht; linarith [hPhi_le t ht]
        have hc : α - Fmaster α / 2 ≤ c064 α := by
          unfold c064 phi064 phiMaster; linarith [min_le_left (Fmaster α / 2) (64 / 100 : ℝ)]
        unfold muBar phiBar; linarith

end MPSHorseshoe.Proofs
end
