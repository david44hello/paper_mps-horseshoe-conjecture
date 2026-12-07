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
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit
public import MPSHorseshoe.Proofs.Lane2.SteinerCherry
public import MPSHorseshoe.Proofs.Lane2.MasterSteinerEngine
public import MPSHorseshoe.Proofs.Lane2.SteinerSurplusBounds

/-!
# Quantitative Circle-Steiner Surplus (Theorem 8.1 / Appendix C)

100%-unconditional proof of `thm_8_1_steiner_surplus_proof`:
for every `κ ≥ 3`, every `S : CircleTerminals κ`, every planar embedded straight-line tree
`T : CircleSteinerTree S` satisfying `T.IsFull` and `T.IsPlanar` (covering both full
length-minimizing Euclidean Steiner trees and stationary `120°` trivalent configurations),
and every maximum-gap index `iMax`,
`(780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax`.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Section 1: Base Case `k = 3` (Exact Complex Fermat–Torricelli Bound) -/

private lemma full_k3_angle_lt_120 {ψ₁ ψ₂ : ℝ} (hψ1_pos : 0 < ψ₁) (hψ2_pos : 0 < ψ₂)
    (_h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi)
    {zS q0 q1 q2 : ℂ} (hq0 : q0 = unitPt (-ψ₁)) (hq1 : q1 = unitPt ψ₁) (hq2 : q2 = unitPt (ψ₁ + 2 * ψ₂))
    (hr0 : 0 < dist zS q0) (hr1 : 0 < dist zS q1) (hr2 : 0 < dist zS q2)
    (hBal3 : (1 / dist q0 zS) • (q0 - zS) + (1 / dist q1 zS) • (q1 - zS) + (1 / dist q2 zS) • (q2 - zS) = 0) :
    Real.pi / 3 < ψ₁ + ψ₂ := by
  let r0 := dist q0 zS; let r1 := dist q1 zS; let r2 := dist q2 zS
  have hr0' : 0 < r0 := by dsimp only [r0]; rw [dist_comm]; exact hr0
  have hr1' : 0 < r1 := by dsimp only [r1]; rw [dist_comm]; exact hr1
  have hr2' : 0 < r2 := by dsimp only [r2]; rw [dist_comm]; exact hr2
  let u0 : ℂ := (1 / r0) • (q0 - zS)
  let u1 : ℂ := (1 / r1) • (q1 - zS)
  let u2 : ℂ := (1 / r2) • (q2 - zS)
  have hu0 : ‖u0‖ = 1 := by dsimp only [u0, r0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hr0'), ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hr0')]
  have hu1 : ‖u1‖ = 1 := by dsimp only [u1, r1]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hr1'), ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hr1')]
  have hu2 : ‖u2‖ = 1 := by dsimp only [u2, r2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hr2'), ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hr2')]
  have hDot : ∀ x y z : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → x + y + z = 0 →
      x.re * y.re + x.im * y.im = -(1 / 2 : ℝ) := by
    intro x y z hx hy hz hsum
    have h1 : ‖x + y‖ ^ 2 = 1 := by
      have : x + y = -z := by linear_combination hsum
      rw [this, norm_neg, hz, one_pow]
    have hx2 : x.re ^ 2 + x.im ^ 2 = 1 := by have := congrArg (· ^ 2) hx; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hy2 : y.re ^ 2 + y.im ^ 2 = 1 := by have := congrArg (· ^ 2) hy; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at h1
    linarith
  have hd01 : u0.re * u1.re + u0.im * u1.im = -(1 / 2 : ℝ) := hDot u0 u1 u2 hu0 hu1 hu2 hBal3
  have hd12 : u1.re * u2.re + u1.im * u2.im = -(1 / 2 : ℝ) := hDot u1 u2 u0 hu1 hu2 hu0 (by linear_combination hBal3)
  have hd02 : u0.re * u2.re + u0.im * u2.im = -(1 / 2 : ℝ) := hDot u0 u2 u1 hu0 hu2 hu1 (by linear_combination hBal3)
  have hq0sub : q0 - q1 = (r0 : ℂ) * u0 - (r1 : ℂ) * u1 := by
    have ha : q0 - zS = (r0 : ℂ) * u0 := by dsimp only [u0]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hr0'), Complex.ofReal_one, one_mul]
    have hb : q1 - zS = (r1 : ℂ) * u1 := by dsimp only [u1]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hr1'), Complex.ofReal_one, one_mul]
    linear_combination ha - hb
  have hq2sub : q2 - q1 = (r2 : ℂ) * u2 - (r1 : ℂ) * u1 := by
    have ha : q2 - zS = (r2 : ℂ) * u2 := by dsimp only [u2]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hr2'), Complex.ofReal_one, one_mul]
    have hb : q1 - zS = (r1 : ℂ) * u1 := by dsimp only [u1]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hr1'), Complex.ofReal_one, one_mul]
    linear_combination ha - hb
  have hu0sq : u0.re ^ 2 + u0.im ^ 2 = 1 := by have := congrArg (· ^ 2) hu0; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have hu1sq : u1.re ^ 2 + u1.im ^ 2 = 1 := by have := congrArg (· ^ 2) hu1; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have hu2sq : u2.re ^ 2 + u2.im ^ 2 = 1 := by have := congrArg (· ^ 2) hu2; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have hN01 : ‖q0 - q1‖ ^ 2 = r0 ^ 2 + r0 * r1 + r1 ^ 2 := by
    rw [hq0sub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination r0 ^ 2 * hu0sq + r1 ^ 2 * hu1sq - 2 * r0 * r1 * hd01
  have hN21 : ‖q2 - q1‖ ^ 2 = r2 ^ 2 + r2 * r1 + r1 ^ 2 := by
    rw [hq2sub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination r2 ^ 2 * hu2sq + r1 ^ 2 * hu1sq - 2 * r2 * r1 * hd12
  have hDotQ : (q0 - q1).re * (q2 - q1).re + (q0 - q1).im * (q2 - q1).im =
      r1 ^ 2 + (1 / 2 : ℝ) * r1 * (r0 + r2) - (1 / 2 : ℝ) * r0 * r2 := by
    rw [hq0sub, hq2sub]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination r1 ^ 2 * hu1sq + r0 * r2 * hd02 - r0 * r1 * hd01 - r1 * r2 * hd12
  have hStrict : -(1 / 2 : ℝ) * (‖q0 - q1‖ * ‖q2 - q1‖) <
      (q0 - q1).re * (q2 - q1).re + (q0 - q1).im * (q2 - q1).im := by
    have h1 : r0 < ‖q0 - q1‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
    have h2 : r2 < ‖q2 - q1‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
    have hprod : r0 * r2 < ‖q0 - q1‖ * ‖q2 - q1‖ := mul_lt_mul'' h1 h2 (le_of_lt hr0') (le_of_lt hr2')
    nlinarith
  have hsin1 : 0 < Real.sin ψ₁ := Real.sin_pos_of_pos_of_lt_pi hψ1_pos (by linarith)
  have hsin2 : 0 < Real.sin ψ₂ := Real.sin_pos_of_pos_of_lt_pi hψ2_pos (by linarith)
  have hNorm01 : ‖q0 - q1‖ = 2 * Real.sin ψ₁ := by
    rw [hq0, hq1, ← Complex.dist_eq, dist_unitPt_eq, show (-ψ₁ - ψ₁) / 2 = -ψ₁ by ring, Real.sin_neg, abs_neg, abs_of_pos hsin1]
  have hNorm21 : ‖q2 - q1‖ = 2 * Real.sin ψ₂ := by
    rw [hq2, hq1, ← Complex.dist_eq, dist_unitPt_eq, show (ψ₁ + 2 * ψ₂ - ψ₁) / 2 = ψ₂ by ring, abs_of_pos hsin2]
  have hDotTrig : (q0 - q1).re * (q2 - q1).re + (q0 - q1).im * (q2 - q1).im =
      -(4 * Real.sin ψ₁ * Real.sin ψ₂ * Real.cos (ψ₁ + ψ₂)) := by
    rw [hq0, hq1, hq2]
    simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.sub_re, Complex.sub_im]
    have h1 : Real.cos (ψ₁ + 2 * ψ₂) - Real.cos ψ₁ = -2 * Real.sin (ψ₁ + ψ₂) * Real.sin ψ₂ := by
      have := Real.cos_sub_cos (ψ₁ + 2 * ψ₂) ψ₁
      rw [show (ψ₁ + 2 * ψ₂ + ψ₁) / 2 = ψ₁ + ψ₂ by ring, show (ψ₁ + 2 * ψ₂ - ψ₁) / 2 = ψ₂ by ring] at this
      linarith
    have h2 : Real.sin (ψ₁ + 2 * ψ₂) - Real.sin ψ₁ = 2 * Real.cos (ψ₁ + ψ₂) * Real.sin ψ₂ := by
      have := Real.sin_sub_sin (ψ₁ + 2 * ψ₂) ψ₁
      rw [show (ψ₁ + 2 * ψ₂ - ψ₁) / 2 = ψ₂ by ring, show (ψ₁ + 2 * ψ₂ + ψ₁) / 2 = ψ₁ + ψ₂ by ring] at this
      linarith
    rw [h1, h2]; ring
  rw [hNorm01, hNorm21, hDotTrig] at hStrict
  have hcosLt : Real.cos (ψ₁ + ψ₂) < 1 / 2 := by
    have h4p : 0 < 4 * Real.sin ψ₁ * Real.sin ψ₂ := by positivity
    have hEqL : -(1 / 2 : ℝ) * (2 * Real.sin ψ₁ * (2 * Real.sin ψ₂)) = -(4 * Real.sin ψ₁ * Real.sin ψ₂ * (1 / 2)) := by ring
    rw [hEqL] at hStrict
    exact lt_of_mul_lt_mul_left (by linarith : 4 * Real.sin ψ₁ * Real.sin ψ₂ * Real.cos (ψ₁ + ψ₂) < 4 * Real.sin ψ₁ * Real.sin ψ₂ * (1 / 2)) (le_of_lt h4p)
  by_contra hle; push Not at hle
  have hge := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hle
  rw [Real.cos_pi_div_three] at hge; linarith

private lemma full_k3_circle_exit {ψ₁ ψ₂ L : ℝ} (hψ1_pos : 0 < ψ₁) (hψ2_pos : 0 < ψ₂)
    (h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi) (hSumGt : Real.pi / 3 < ψ₁ + ψ₂)
    (hDistLe : dist (rhoTri ψ₁ : ℂ) (unitPt (ψ₁ + 2 * ψ₂)) ≤ L) :
    ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < ψ₁ ∧
      melzakG ψ₁ ϑ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - ϑ) / 2) ≤ L - Fmaster ψ₁ - Fmaster ψ₂ := by
  set r : ℝ := rhoTri ψ₁
  have hψ1_pi3 : ψ₁ ≤ Real.pi / 3 := by linarith
  have hr : 1 < r := rhoTri_gt_one hψ1_pos (by linarith [Real.pi_pos])
  set α3 : ℝ := ψ₁ + 2 * ψ₂
  set q2 : ℂ := unitPt α3
  have hα3_lo : Real.pi / 2 < α3 := by dsimp only [α3]; linarith
  have hα3_hi : α3 ≤ Real.pi := by dsimp only [α3]; linarith
  set c : ℝ := Real.cos α3
  have hc_neg : c < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hα3_lo (by linarith [Real.pi_pos])
  have hden : 0 < r ^ 2 + 1 - 2 * r * c := by nlinarith
  set t₀ : ℝ := (r ^ 2 - 1) / (r ^ 2 + 1 - 2 * r * c)
  have ht0_pos : 0 < t₀ := div_pos (by nlinarith) hden
  have ht0_lt1 : t₀ < 1 := (div_lt_one hden).2 (by nlinarith)
  set p : ℂ := (1 - t₀) • (r : ℂ) + t₀ • q2
  have hpNormSq : p.re ^ 2 + p.im ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq α3
    have hpRe : p.re = (1 - t₀) * r + t₀ * c := by dsimp only [p, c, q2]; simp [unitPt]
    have hpIm : p.im = t₀ * Real.sin α3 := by dsimp only [p, q2]; simp [unitPt]
    rw [hpRe, hpIm]
    have h1 : ((1 - t₀) * r + t₀ * c) ^ 2 + (t₀ * Real.sin α3) ^ 2 - 1 =
        (1 - t₀) * ((r ^ 2 - 1) - t₀ * (r ^ 2 + 1 - 2 * r * c)) := by
      have hs : Real.sin α3 ^ 2 = 1 - c ^ 2 := by dsimp only [c]; linarith
      rw [mul_pow, hs]; ring
    have h2 : (r ^ 2 - 1) - t₀ * (r ^ 2 + 1 - 2 * r * c) = 0 := by
      dsimp only [t₀]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
    rw [h2, mul_zero] at h1; linarith
  have hpIm_nn : 0 ≤ p.im := by
    have : p.im = t₀ * Real.sin α3 := by dsimp only [p, q2]; simp [unitPt]
    rw [this]; exact mul_nonneg (le_of_lt ht0_pos) (Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα3_hi⟩)
  set ϑ : ℝ := Real.arccos p.re
  have hϑ0 : 0 ≤ ϑ := Real.arccos_nonneg _
  have hϑpi : ϑ ≤ Real.pi := Real.arccos_le_pi _
  have hpUnit : p = unitPt ϑ := by
    have hre1 : -1 ≤ p.re ∧ p.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    apply Complex.ext
    · simp only [unitPt, ϑ, Real.cos_arccos hre1.1 hre1.2]
    · simp only [unitPt, ϑ, Real.sin_arccos]
      have hsq : 1 - p.re ^ 2 = p.im ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq hpIm_nn]
  have hϑ_lt : ϑ < ψ₁ := by
    have hReGt : Real.cos ψ₁ < p.re := by
      have hpRe : p.re = (1 - t₀) * r + t₀ * c := by dsimp only [p, c, q2]; simp [unitPt]
      rw [hpRe]
      suffices hMul : 0 < ((1 - t₀) * r + t₀ * c - Real.cos ψ₁) * (r ^ 2 + 1 - 2 * r * c) by
        by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (le_of_lt hden)]
      have hLHS : ((1 - t₀) * r + t₀ * c - Real.cos ψ₁) * (r ^ 2 + 1 - 2 * r * c) =
          (2 * r - Real.cos ψ₁ * (r ^ 2 + 1)) - c * (r ^ 2 + 1 - 2 * r * Real.cos ψ₁) := by
        have h1 : t₀ * (r ^ 2 + 1 - 2 * r * c) = r ^ 2 - 1 := div_mul_cancel₀ _ (ne_of_gt hden)
        nlinarith
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcs := Real.cos_sq_add_sin_sq ψ₁
      have hRsq : r ^ 2 + 1 - 2 * r * Real.cos ψ₁ = 4 * Real.sin ψ₁ ^ 2 := by dsimp only [r]; unfold rhoTri; nlinarith
      have hTerm : 2 * r - Real.cos ψ₁ * (r ^ 2 + 1) = 2 * Real.sin ψ₁ ^ 2 * (Real.sqrt 3 * Real.sin ψ₁ - Real.cos ψ₁) := by
        dsimp only [r]; unfold rhoTri
        linear_combination (-Real.cos ψ₁ * Real.sin ψ₁ ^ 2) * h3 - (Real.cos ψ₁ + 2 * Real.sqrt 3 * Real.sin ψ₁) * hcs
      have hCos2pi3 : Real.sqrt 3 * Real.sin ψ₁ - Real.cos ψ₁ = 2 * Real.cos (2 * Real.pi / 3 - ψ₁) := by
        rw [Real.cos_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
            Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      have hCosGt : c < Real.cos (2 * Real.pi / 3 - ψ₁) := by
        dsimp only [c]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hα3_hi (by dsimp only [α3]; linarith)
      have hsinPos : 0 < Real.sin ψ₁ := Real.sin_pos_of_pos_of_lt_pi hψ1_pos (by linarith)
      rw [hLHS, hRsq, hTerm, hCos2pi3]
      nlinarith [sq_pos_of_pos hsinPos]
    have hcosEq : Real.cos ϑ = p.re := by have := congrArg Complex.re hpUnit; simpa [unitPt] using this.symm
    by_contra hge; push Not at hge
    have := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hψ1_pos) hϑpi hge
    linarith
  have hSplitDist : dist (r : ℂ) q2 = dist p (r : ℂ) + dist p q2 := by
    rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq]
    have h1 : p - (r : ℂ) = t₀ • (q2 - (r : ℂ)) := by dsimp only [p]; simp only [Complex.real_smul]; push_cast; ring
    have h2 : p - q2 = (1 - t₀) • ((r : ℂ) - q2) := by dsimp only [p]; simp only [Complex.real_smul]; push_cast; ring
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0_pos,
        abs_of_pos (by linarith), norm_sub_rev q2 (r : ℂ)]; ring
  have hDistPq2 : dist p q2 = 2 * Real.sin (ψ₂ + (ψ₁ - ϑ) / 2) := by
    rw [hpUnit, dist_unitPt_eq]
    have hEq : (ϑ - (ψ₁ + 2 * ψ₂)) / 2 = -(ψ₂ + (ψ₁ - ϑ) / 2) := by ring
    rw [hEq, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
  have hDiffF : (ψ₁ - ϑ) / 2 ≤ Fmaster (ψ₂ + (ψ₁ - ϑ) / 2) - Fmaster ψ₂ := by
    have := Fmaster_diff_ge (le_of_lt hψ2_pos) (by linarith : ψ₂ ≤ ψ₂ + (ψ₁ - ϑ) / 2)
    linarith
  refine ⟨ϑ, hϑ0, hϑ_lt, ?_⟩
  unfold h2Func
  rw [melzakG_eq_norm, ← hpUnit]
  linarith

/-- Any genuine 3-terminal full Steiner tree has `ψ₁ + ψ₂ > π / 3` (all triangle angles `< 120°`)
    and `dist (rhoTri ψ₁ : ℂ) (unitPt (ψ₁ + 2 ψ₂)) ≤ T.length`, yielding an exit angle `ϑ ∈ [0, ψ₁)`
    with `melzakG ψ₁ ϑ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - ϑ) / 2) ≤ T.length - Fmaster ψ₁ - Fmaster ψ₂`. -/
lemma full_k3_exit_bound (S : CircleTerminals 3) (T : CircleSteinerTree S) (hFull : T.IsFull)
    (iMax : Fin 3) (hiMax : IsMaxGapIdx S iMax) :
    ∃ (ψ₁ ψ₂ ϑ : ℝ),
      0 < ψ₁ ∧ ψ₁ ≤ ψ₂ ∧ ψ₁ + 2 * ψ₂ ≤ Real.pi ∧ Real.pi / 3 < ψ₁ + ψ₂ ∧
      0 ≤ ϑ ∧ ϑ < ψ₁ ∧
      (∀ j : Fin 3, j ≠ iMax → halfGap S j ≤ ψ₂) ∧
      (∃ j : Fin 3, j ≠ iMax ∧ halfGap S j = ψ₂) ∧
      melzakG ψ₁ ϑ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - ϑ) / 2) ≤
        T.length - gapSumOmit Fmaster S iMax := by
  classical
  -- Order the 3 gaps of `S`: pick `i₁` minimizing `halfGap S` among `univ.erase iMax`, and `i₂` the other!
  have hEraseCard : ((Finset.univ : Finset (Fin 3)).erase iMax).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, b, habNe, hPair⟩ := Finset.card_eq_two.1 hEraseCard
  have haNeM : a ≠ iMax := (Finset.mem_erase.1 (by rw [hPair]; simp)).1
  have hbNeM : b ≠ iMax := (Finset.mem_erase.1 (by rw [hPair]; simp)).1
  let i₁ : Fin 3 := if halfGap S a ≤ halfGap S b then a else b
  let i₂ : Fin 3 := if halfGap S a ≤ halfGap S b then b else a
  have hi12Ne : i₁ ≠ i₂ := by dsimp only [i₁, i₂]; split_ifs <;> [exact habNe; exact habNe.symm]
  have hi1NeM : i₁ ≠ iMax := by dsimp only [i₁]; split_ifs <;> assumption
  have hi2NeM : i₂ ≠ iMax := by dsimp only [i₂]; split_ifs <;> assumption
  have hEraseEq : (Finset.univ : Finset (Fin 3)).erase iMax = {i₁, i₂} := by
    rw [hPair]; dsimp only [i₁, i₂]; split_ifs
    · rfl
    · rw [Finset.pair_comm]
  set ψ₁ : ℝ := halfGap S i₁
  set ψ₂ : ℝ := halfGap S i₂
  set ψ₃ : ℝ := halfGap S iMax
  have hψ1_pos : 0 < ψ₁ := halfGap_pos S i₁
  have hψ2_pos : 0 < ψ₂ := halfGap_pos S i₂
  have hψ3_pos : 0 < ψ₃ := halfGap_pos S iMax
  have h12 : ψ₁ ≤ ψ₂ := by
    dsimp only [ψ₁, ψ₂, i₁, i₂]; split_ifs with h
    · exact h
    · exact le_of_not_ge h
  have h23 : ψ₂ ≤ ψ₃ := hiMax i₂
  have hSumPi : ψ₁ + ψ₂ + ψ₃ = Real.pi := by
    have h := sum_halfGap_eq_pi S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iMax), hEraseEq,
        Finset.sum_pair hi12Ne] at h
    linarith
  have hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi := by linarith
  have hGapSumEq : gapSumOmit Fmaster S iMax = Fmaster ψ₁ + Fmaster ψ₂ := by
    unfold gapSumOmit; rw [hEraseEq, Finset.sum_pair hi12Ne]
  -- Shift `T` so gap `i₁` is gap `0` (`S' := shiftTerminals S i₁`, `T' := shiftTree T i₁`):
  let S' := shiftTerminals S i₁
  let T' := shiftTree T i₁
  have hFull' : T'.IsFull := shiftTree_isFull T i₁ hFull
  have hLen' : T'.length = T.length := shiftTree_length T i₁
  have hG0 : halfGap S' ⟨0, by omega⟩ = ψ₁ := by
    rw [halfGap_shiftTerminals]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₁.isLt])
  have hG12_sum : halfGap S' ⟨1, by omega⟩ + halfGap S' ⟨2, by omega⟩ = ψ₂ + ψ₃ := by
    have h := sum_halfGap_eq_pi S'
    rw [Fin.sum_univ_three] at h
    change halfGap S' ⟨0, by omega⟩ + halfGap S' ⟨1, by omega⟩ + halfGap S' ⟨2, by omega⟩ = Real.pi at h
    linarith
  have hG12_set : (halfGap S' ⟨1, by omega⟩ = ψ₂ ∧ halfGap S' ⟨2, by omega⟩ = ψ₃) ∨
      (halfGap S' ⟨1, by omega⟩ = ψ₃ ∧ halfGap S' ⟨2, by omega⟩ = ψ₂) := by
    have h1 := halfGap_shiftTerminals S i₁ ⟨1, by omega⟩
    have h2 := halfGap_shiftTerminals S i₁ ⟨2, by omega⟩
    let k1 : Fin 3 := ⟨(1 + i₁.val) % 3, Nat.mod_lt _ (by omega)⟩
    let k2 : Fin 3 := ⟨(2 + i₁.val) % 3, Nat.mod_lt _ (by omega)⟩
    have hk1Ne : k1 ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [k1] at this; have := i₁.isLt; omega
    have hk2Ne : k2 ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [k2] at this; have := i₁.isLt; omega
    have hk12Ne : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; simp [k1, k2] at this; have := i₁.isLt; omega
    have hAll : ∀ x : Fin 3, x = i₁ ∨ x = i₂ ∨ x = iMax := fun x => by
      by_cases hx : x = iMax
      · exact Or.inr (Or.inr hx)
      · have : x ∈ ({i₁, i₂} : Finset (Fin 3)) := by rw [← hEraseEq]; exact Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    have h1' : halfGap S' ⟨1, by omega⟩ = halfGap S k1 := h1
    have h2' : halfGap S' ⟨2, by omega⟩ = halfGap S k2 := h2
    rcases hAll k1 with h | h | h
    · exact absurd h hk1Ne
    · left; refine ⟨by rw [h1', h], ?_⟩
      rcases hAll k2 with h' | h' | h'
      · exact absurd h' hk2Ne
      · exact absurd (h.trans h'.symm) hk12Ne
      · rw [h2', h']
    · right; refine ⟨by rw [h1', h], ?_⟩
      rcases hAll k2 with h' | h' | h'
      · exact absurd h' hk2Ne
      · rw [h2', h']
      · exact absurd (h.trans h'.symm) hk12Ne
  -- Extract the unique Steiner vertex `s` of `T'` adjacent to all 3 terminals `0, 1, 2`!
  have hnS : T'.nSteiner = 1 := by have := nSteiner_eq_sub_two T' hFull'; omega
  obtain ⟨j0, hj0All⟩ := full_k3_all_cherries S' T' hFull'
  let s : Fin (3 + T'.nSteiner) := ⟨3 + j0.val, Nat.add_lt_add_left j0.isLt 3⟩
  let v0 : Fin (3 + T'.nSteiner) := ⟨0, by omega⟩
  let v1 : Fin (3 + T'.nSteiner) := ⟨1, by omega⟩
  let v2 : Fin (3 + T'.nSteiner) := ⟨2, by omega⟩
  have hs0 : T'.graph.Adj s v0 := (hj0All ⟨0, by omega⟩).1
  have hs1 : T'.graph.Adj s v1 := (hj0All ⟨1, by omega⟩).1
  have hs2 : T'.graph.Adj s v2 := (hj0All ⟨2, by omega⟩).1
  -- Compute exact length `T'.length = dist s v0 + dist s v1 + dist s v2`:
  have hTlenEq : T'.length =
      dist (T'.pos s) (T'.pos v0) + dist (T'.pos s) (T'.pos v1) + dist (T'.pos s) (T'.pos v2) := by
    have hVuniv : (Finset.univ : Finset (Fin (3 + T'.nSteiner))) = {v0, v1, v2, s} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx := x.isLt; have hj := j0.isLt
      have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 + j0.val := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    have hNoTT : ∀ i j : Fin 3, ¬T'.graph.Adj ⟨i.val, Nat.lt_add_right T'.nSteiner i.isLt⟩
        ⟨j.val, Nat.lt_add_right T'.nSteiner j.isLt⟩ := by
      intro i j hij
      have hdeg := hFull'.2.1 i
      have hCard1 : (T'.graph.neighborFinset ⟨i.val, Nat.lt_add_right T'.nSteiner i.isLt⟩).card = 1 := by
        rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hdeg
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
      have h1 : s ∈ T'.graph.neighborFinset ⟨i.val, Nat.lt_add_right T'.nSteiner i.isLt⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).2 (hj0All i).1.symm
      have h2 : (⟨j.val, Nat.lt_add_right T'.nSteiner j.isLt⟩ : Fin (3 + T'.nSteiner)) ∈
          T'.graph.neighborFinset ⟨i.val, Nat.lt_add_right T'.nSteiner i.isLt⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).2 hij
      rw [hu, Finset.mem_singleton] at h1 h2
      have := congrArg Fin.val (h2.trans h1.symm); simp [s] at this; have := j.isLt; omega
    have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    have h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
    have h0s : v0 ≠ s := T'.graph.ne_of_adj hs0.symm
    have h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
    have h1s : v1 ≠ s := T'.graph.ne_of_adj hs1.symm
    have h2s : v2 ≠ s := T'.graph.ne_of_adj hs2.symm
    have hN01 : ¬T'.graph.Adj v0 v1 := hNoTT ⟨0, by omega⟩ ⟨1, by omega⟩
    have hN02 : ¬T'.graph.Adj v0 v2 := hNoTT ⟨0, by omega⟩ ⟨2, by omega⟩
    have hN12 : ¬T'.graph.Adj v1 v2 := hNoTT ⟨1, by omega⟩ ⟨2, by omega⟩
    have hN10 : ¬T'.graph.Adj v1 v0 := fun h => hN01 h.symm
    have hN20 : ¬T'.graph.Adj v2 v0 := fun h => hN02 h.symm
    have hN21 : ¬T'.graph.Adj v2 v1 := fun h => hN12 h.symm
    have hSum4 : ∀ f : Fin (3 + T'.nSteiner) → ℝ, ∑ x : Fin (3 + T'.nSteiner), f x = f v0 + f v1 + f v2 + f s := by
      intro f
      rw [hVuniv, Finset.sum_insert (by simp [h01, h02, h0s]), Finset.sum_insert (by simp [h12, h1s]),
          Finset.sum_insert (by simp [h2s]), Finset.sum_singleton]; ring
    unfold CircleSteinerTree.length
    rw [hSum4]; simp only [hSum4, T'.graph.loopless.irrefl, hs0, hs1, hs2, hs0.symm, hs1.symm, hs2.symm,
      hN01, hN02, hN12, hN10, hN20, hN21, ↓reduceIte, dist_comm]
    ring
  -- Rotate (and conjugate if `halfGap S' 2 = ψ₂`) so `a0 = unitPt (-ψ₁)`, `a1 = unitPt ψ₁`, `a2 = unitPt (ψ₁ + 2 ψ₂)`:
  let μ : ℝ := (S'.angle ⟨0, by omega⟩ + S'.angle ⟨1, by omega⟩) / 2
  have hψ1_eq : ψ₁ = (S'.angle ⟨1, by omega⟩ - S'.angle ⟨0, by omega⟩) / 2 := by
    rw [← hG0]; unfold halfGap; simp
  -- Cleanly state the rotated points `(p0, p1, p2)` with `p0 = unitPt (-ψ₁)`, `p1 = unitPt ψ₁`, `p2 = unitPt (ψ₁ + 2 ψ₂)`:
  have hMapped : ∃ (zS : ℂ) (q0 q1 q2 : ℂ),
      q0 = unitPt (-ψ₁) ∧ q1 = unitPt ψ₁ ∧ q2 = unitPt (ψ₁ + 2 * ψ₂) ∧
      dist zS q0 + dist zS q1 + dist zS q2 = T.length ∧
      0 < dist zS q0 ∧ 0 < dist zS q1 ∧ 0 < dist zS q2 ∧
      (1 / dist q0 zS) • (q0 - zS) + (1 / dist q1 zS) • (q1 - zS) + (1 / dist q2 zS) • (q2 - zS) = 0 := by
    -- Extract the force balance at `s` in `T'`:
    have hBal := (hFull'.2.2 j0).2.2
    have hF3 : Finset.univ.filter (fun w => T'.graph.Adj s w) = {v0, v1, v2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hne : x ≠ s := (T'.graph.ne_of_adj hx).symm
        have hxLt := x.isLt; have hj := j0.isLt
        have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
          have : x.val ≠ 3 + j0.val := fun h => hne (Fin.ext h)
          omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      · rintro (rfl | rfl | rfl) <;> assumption
    have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    have h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
    have h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
    change (∑ w ∈ Finset.univ.filter (fun w => T'.graph.Adj s w),
      (1 / dist (T'.pos w) (T'.pos s)) • (T'.pos w - T'.pos s)) = 0 at hBal
    rw [hF3, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at hBal
    have hRotV0 : T'.pos v0 * unitPt (-μ) = unitPt (-ψ₁) := by
      rw [T'.pos_terminal ⟨0, by omega⟩, ← unitPt_add, show S'.angle ⟨0, by omega⟩ + -μ = -ψ₁ by dsimp only [μ]; linarith]
    have hRotV1 : T'.pos v1 * unitPt (-μ) = unitPt ψ₁ := by
      rw [T'.pos_terminal ⟨1, by omega⟩, ← unitPt_add, show S'.angle ⟨1, by omega⟩ + -μ = ψ₁ by dsimp only [μ]; linarith]
    have hRotDist : ∀ x y : ℂ, dist (x * unitPt (-μ)) (y * unitPt (-μ)) = dist x y := fun x y => by
      rw [Complex.dist_eq, Complex.dist_eq, ← sub_mul, norm_mul, norm_unitPt, mul_one]
    have hBalRot :
        (1 / dist (T'.pos v0 * unitPt (-μ)) (T'.pos s * unitPt (-μ))) • (T'.pos v0 * unitPt (-μ) - T'.pos s * unitPt (-μ)) +
        (1 / dist (T'.pos v1 * unitPt (-μ)) (T'.pos s * unitPt (-μ))) • (T'.pos v1 * unitPt (-μ) - T'.pos s * unitPt (-μ)) +
        (1 / dist (T'.pos v2 * unitPt (-μ)) (T'.pos s * unitPt (-μ))) • (T'.pos v2 * unitPt (-μ) - T'.pos s * unitPt (-μ)) = 0 := by
      have hm : ((1 / dist (T'.pos v0) (T'.pos s)) • (T'.pos v0 - T'.pos s) +
          ((1 / dist (T'.pos v1) (T'.pos s)) • (T'.pos v1 - T'.pos s) +
           (1 / dist (T'.pos v2) (T'.pos s)) • (T'.pos v2 - T'.pos s))) * unitPt (-μ) = 0 := by
        rw [hBal, zero_mul]
      simp only [hRotDist, add_mul, Complex.real_smul] at hm ⊢
      linear_combination hm
    rcases hG12_set with ⟨h1eq, _⟩ | ⟨_, h2eq⟩
    · have hRotV2 : T'.pos v2 * unitPt (-μ) = unitPt (ψ₁ + 2 * ψ₂) := by
        have hG1 : halfGap S' ⟨1, by omega⟩ = (S'.angle ⟨2, by omega⟩ - S'.angle ⟨1, by omega⟩) / 2 := by
          unfold halfGap; simp
        rw [T'.pos_terminal ⟨2, by omega⟩, ← unitPt_add,
          show S'.angle ⟨2, by omega⟩ + -μ = ψ₁ + 2 * ψ₂ by dsimp only [μ]; linarith]
      refine ⟨T'.pos s * unitPt (-μ), unitPt (-ψ₁), unitPt ψ₁, unitPt (ψ₁ + 2 * ψ₂), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hRotV0, ← hRotV1, ← hRotV2, hRotDist, hRotDist, hRotDist, ← hTlenEq, hLen']
      · rw [← hRotV0, hRotDist]; exact dist_pos.2 (hFull'.1 s v0 hs0)
      · rw [← hRotV1, hRotDist]; exact dist_pos.2 (hFull'.1 s v1 hs1)
      · rw [← hRotV2, hRotDist]; exact dist_pos.2 (hFull'.1 s v2 hs2)
      · rwa [hRotV0, hRotV1, hRotV2] at hBalRot
    · -- Conjugate `(z * unitPt (-μ))` and swap `v0 ↔ v1`!
      have hG2 : halfGap S' ⟨2, by omega⟩ = (S'.angle ⟨0, by omega⟩ + 2 * Real.pi - S'.angle ⟨2, by omega⟩) / 2 := by
        unfold halfGap; simp
      have hRotV2 : starRingEnd ℂ (T'.pos v2 * unitPt (-μ)) = unitPt (ψ₁ + 2 * ψ₂) := by
        rw [T'.pos_terminal ⟨2, by omega⟩, ← unitPt_add]
        have hAng : S'.angle ⟨2, by omega⟩ + -μ = 2 * Real.pi - (ψ₁ + 2 * ψ₂) := by dsimp only [μ]; linarith
        rw [hAng]; apply Complex.ext <;> simp [unitPt, Real.cos_sub, Real.sin_sub]
      have hConj0 : starRingEnd ℂ (T'.pos v0 * unitPt (-μ)) = unitPt ψ₁ := by
        rw [hRotV0]; apply Complex.ext <;> simp [unitPt]
      have hConj1 : starRingEnd ℂ (T'.pos v1 * unitPt (-μ)) = unitPt (-ψ₁) := by
        rw [hRotV1]; apply Complex.ext <;> simp [unitPt]
      have hConjDist : ∀ x y : ℂ, dist (starRingEnd ℂ x) (starRingEnd ℂ y) = dist x y := fun x y => by
        rw [Complex.dist_eq, Complex.dist_eq, ← map_sub, Complex.norm_conj]
      refine ⟨starRingEnd ℂ (T'.pos s * unitPt (-μ)), unitPt (-ψ₁), unitPt ψ₁, unitPt (ψ₁ + 2 * ψ₂), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hConj1, ← hConj0, ← hRotV2, hConjDist, hConjDist, hConjDist, hRotDist, hRotDist, hRotDist, ← hLen', hTlenEq]; ring
      · rw [← hConj1, hConjDist, hRotDist]; exact dist_pos.2 (hFull'.1 s v1 hs1)
      · rw [← hConj0, hConjDist, hRotDist]; exact dist_pos.2 (hFull'.1 s v0 hs0)
      · rw [← hRotV2, hConjDist, hRotDist]; exact dist_pos.2 (hFull'.1 s v2 hs2)
      · have hMap := congrArg (starRingEnd ℂ) hBalRot
        rw [← hConj1, ← hConj0, ← hRotV2, hConjDist, hConjDist, hConjDist]
        simp only [map_add, map_zero, Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal] at hMap ⊢
        linear_combination hMap
  obtain ⟨zS, q0, q1, q2, hq0, hq1, hq2, hLenSum, hr0, hr1, hr2, hBal3⟩ := hMapped
  have hSumGt : Real.pi / 3 < ψ₁ + ψ₂ :=
    full_k3_angle_lt_120 hψ1_pos hψ2_pos h12 hSumLe hq0 hq1 hq2 hr0 hr1 hr2 hBal3
  -- Step 1B: 5-line polynomial identity `dist (rhoTri ψ₁ : ℂ) q2 ≤ T.length`!
  have hDistLe : dist (rhoTri ψ₁ : ℂ) q2 ≤ T.length := by
    let e₁ : ℂ := (rhoTri ψ₁ : ℂ)
    have hId : e₁ - zS = (q0 - zS) * omega3 + (q1 - zS) * omega3Inv := by
      rw [hq0, hq1]
      apply Complex.ext <;>
        simp only [e₁, rhoTri, omega3, omega3Inv, unitPt, Real.cos_neg, Real.sin_neg,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
    have hNormW : ‖omega3‖ = 1 := norm_omega3
    have hNormWI : ‖omega3Inv‖ = 1 := by
      have : ‖omega3Inv‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [omega3Inv]
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
      nlinarith [norm_nonneg omega3Inv]
    have h1 : dist e₁ zS ≤ dist zS q0 + dist zS q1 := by
      rw [Complex.dist_eq, hId]
      calc ‖(q0 - zS) * omega3 + (q1 - zS) * omega3Inv‖
          ≤ ‖(q0 - zS) * omega3‖ + ‖(q1 - zS) * omega3Inv‖ := norm_add_le _ _
        _ = ‖q0 - zS‖ + ‖q1 - zS‖ := by rw [norm_mul, norm_mul, hNormW, hNormWI, mul_one, mul_one]
        _ = dist zS q0 + dist zS q1 := by rw [← Complex.dist_eq, ← Complex.dist_eq, dist_comm q0, dist_comm q1]
    have htri := dist_triangle e₁ zS q2
    linarith
  -- Step 1C: Explicit circle exit `p = (1 - t₀) e₁ + t₀ q2` with `0 ≤ ϑ < ψ₁`!
  rw [hq2] at hDistLe
  obtain ⟨ϑ, hϑ0, hϑ_lt, hExitIneq⟩ := full_k3_circle_exit hψ1_pos hψ2_pos h12 hSumLe hSumGt hDistLe
  refine ⟨ψ₁, ψ₂, ϑ, hψ1_pos, h12, hSumLe, hSumGt, hϑ0, hϑ_lt, ?_, ⟨i₂, hi2NeM, rfl⟩, ?_⟩
  · intro j hj
    have : j ∈ ({i₁, i₂} : Finset (Fin 3)) := by rw [← hEraseEq]; exact Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> linarith
  · rw [hGapSumEq]; linarith

/-! ### Section 2: Scalar Gap Statistics (`maxGapVal`, `secondGapVal`, `largeGapSum`) -/

/-- Maximum consecutive gap half-angle of `S : CircleTerminals k`. -/
noncomputable def maxGapVal {k : ℕ} (S : CircleTerminals k) : ℝ :=
  (Finset.univ.image (halfGap S)).max' (Finset.image_nonempty.2 ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩, Finset.mem_univ _⟩)

lemma maxGapVal_eq_of_isMax {k : ℕ} (S : CircleTerminals k) {iMax : Fin k} (hiMax : IsMaxGapIdx S iMax) :
    maxGapVal S = halfGap S iMax := by
  unfold maxGapVal
  apply le_antisymm
  · rw [Finset.max'_le_iff]; intro y hy; rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩; exact hiMax j
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ iMax))

/-- Second-largest gap half-angle of `S : CircleTerminals k` (`k ≥ 3`). -/
noncomputable def secondGapVal {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k) : ℝ :=
  open Classical in
  let iM := Classical.choose (Finset.exists_max_image Finset.univ (halfGap S)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have hNonempty : ((Finset.univ : Finset (Fin k)).erase iM).Nonempty := by
    have : 2 ≤ ((Finset.univ : Finset (Fin k)).erase iM).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.card_pos.1 (by omega)
  (((Finset.univ : Finset (Fin k)).erase iM).image (halfGap S)).max' (Finset.image_nonempty.2 hNonempty)

lemma secondGapVal_spec {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    {iMax : Fin k} (hiMax : IsMaxGapIdx S iMax) :
    (∀ j : Fin k, j ≠ iMax → halfGap S j ≤ secondGapVal hk3 S) ∧
    (∃ j : Fin k, j ≠ iMax ∧ halfGap S j = secondGapVal hk3 S) := by
  classical
  let hEx := Finset.exists_max_image (Finset.univ : Finset (Fin k)) (halfGap S) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let iM := Classical.choose hEx
  have hiM : IsMaxGapIdx S iM := fun j => (Classical.choose_spec hEx).2 j (Finset.mem_univ j)
  have hMaxEq : halfGap S iM = halfGap S iMax := le_antisymm (hiMax iM) (hiM iMax)
  have hSpecM : (∀ j : Fin k, j ≠ iM → halfGap S j ≤ secondGapVal hk3 S) ∧
      (∃ j : Fin k, j ≠ iM ∧ halfGap S j = secondGapVal hk3 S) := by
    unfold secondGapVal
    constructor
    · intro j hj
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩))
    · have hNonempty : ((Finset.univ : Finset (Fin k)).erase iM).Nonempty := by
        have : 2 ≤ ((Finset.univ : Finset (Fin k)).erase iM).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        exact Finset.card_pos.1 (by omega)
      have hMem := Finset.max'_mem (((Finset.univ : Finset (Fin k)).erase iM).image (halfGap S))
        (Finset.image_nonempty.2 hNonempty)
      rcases Finset.mem_image.1 hMem with ⟨j, hj, hjeq⟩
      exact ⟨j, (Finset.mem_erase.1 hj).1, hjeq⟩
  by_cases hEq : iM = iMax
  · rwa [← hEq]
  · -- `iM ≠ iMax` both attain the max, so `secondGapVal hk3 S = halfGap S iMax`!
    have hVal : secondGapVal hk3 S = halfGap S iMax := by
      apply le_antisymm
      · obtain ⟨j, _, hj⟩ := hSpecM.2; rw [← hj]; exact hiMax j
      · exact hSpecM.1 iMax (Ne.symm hEq)
    exact ⟨fun j _ => hVal ▸ hiMax j, ⟨iM, hEq, hMaxEq.trans hVal.symm⟩⟩

/-- Sum of all half-gaps of `S` that are `≥ 1/2` (our scalar monotonicity potential `L(S)`!). -/
noncomputable def largeGapSum {k : ℕ} (S : CircleTerminals k) : ℝ :=
  open Classical in
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => (1 / 2 : ℝ) ≤ halfGap S j), halfGap S j

lemma largeGapSum_le_pi {k : ℕ} (S : CircleTerminals k) : largeGapSum S ≤ Real.pi := by
  classical
  unfold largeGapSum
  rw [← sum_halfGap_eq_pi S]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => le_of_lt (halfGap_pos S j))

lemma largeGapSum_nonneg {k : ℕ} (S : CircleTerminals k) : 0 ≤ largeGapSum S := by
  classical
  unfold largeGapSum
  exact Finset.sum_nonneg (fun j _ => le_of_lt (halfGap_pos S j))

lemma two_mul_secondGapVal_le_largeGapSum {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (hge : (1 / 2 : ℝ) ≤ secondGapVal hk3 S) :
    2 * secondGapVal hk3 S ≤ largeGapSum S := by
  classical
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) (halfGap S)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hM : IsMaxGapIdx S iMax := fun j => hiMax j (Finset.mem_univ j)
  obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec hk3 S hM
  have hSub : ({iMax, j2} : Finset (Fin k)) ⊆ Finset.univ.filter (fun j : Fin k => (1 / 2 : ℝ) ≤ halfGap S j) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans hge (hj2Eq ▸ hM j2)⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj2Eq ▸ hge⟩
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => le_of_lt (halfGap_pos S j))
  rw [Finset.sum_pair hj2Ne.symm] at hSum
  unfold largeGapSum
  have := hM j2
  linarith

lemma largeGapSum_shiftTerminals {k : ℕ} (S : CircleTerminals k) (r : Fin k) :
    largeGapSum (shiftTerminals S r) = largeGapSum S := by
  classical
  have hk := S.hk; have hr := r.isLt
  let rotFin : Fin k ≃ Fin k :=
    { toFun := fun i => ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + k - r.val) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        have hi := i.isLt; apply Fin.ext; dsimp only
        by_cases h : i.val + r.val < k
        · rw [Nat.mod_eq_of_lt h, show i.val + r.val + k - r.val = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hMod : (i.val + r.val) % k = i.val + r.val - k := by
            conv_lhs => rw [show i.val + r.val = (i.val + r.val - k) + k by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hMod, show i.val + r.val - k + k - r.val = i.val by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        have hi := i.isLt; apply Fin.ext; dsimp only
        by_cases h : r.val ≤ i.val
        · have hMod : (i.val + k - r.val) % k = i.val - r.val := by
            conv_lhs => rw [show i.val + k - r.val = (i.val - r.val) + k by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hMod, show i.val - r.val + r.val = i.val by omega, Nat.mod_eq_of_lt hi]
        · have hlt : i.val + k - r.val < k := by omega
          rw [Nat.mod_eq_of_lt hlt, show i.val + k - r.val + r.val = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  unfold largeGapSum
  refine Finset.sum_bij (fun i _ => rotFin i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.1 hi).2
    rw [halfGap_shiftTerminals] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · intro a _ b _ h; exact rotFin.injective h
  · intro j hj
    have h := (Finset.mem_filter.1 hj).2
    refine ⟨rotFin.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rotFin.apply_symm_apply j⟩
    rw [halfGap_shiftTerminals]; change (1 / 2 : ℝ) ≤ halfGap S (rotFin (rotFin.symm j))
    rwa [rotFin.apply_symm_apply]
  · intro i _; exact halfGap_shiftTerminals S r i

/-- Monotonicity of `largeGapSum` under one small-cherry contraction (`ψ < 1/2`):
    always `largeGapSum S ≤ largeGapSum S_red`, and whenever BOTH merged neighbor gaps
    are `≥ 1/2`, `ψ ≤ largeGapSum S_red - largeGapSum S`! -/
lemma largeGapSum_contraction_step {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k) (i : Fin k)
    (S_red : CircleTerminals (k - 1)) (ϑ : ℝ)
    (hψ_lt : halfGap S i < 1 / 2)
    (hϑ1 : -halfGap S i < ϑ) (hϑ2 : ϑ < halfGap S i)
    (hGap0 : halfGap S_red ⟨0, by omega⟩ = halfGap (shiftTerminals S i) ⟨1, by omega⟩ + (halfGap S i - ϑ) / 2)
    (hGapLast : halfGap S_red ⟨k - 2, by omega⟩ = halfGap (shiftTerminals S i) ⟨k - 1, by omega⟩ + (halfGap S i + ϑ) / 2)
    (hGapMid : ∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
      halfGap S_red t = halfGap (shiftTerminals S i) ⟨t.val + 1, by omega⟩) :
    largeGapSum S ≤ largeGapSum S_red ∧
    ((1 / 2 : ℝ) ≤ halfGap S_red ⟨0, by omega⟩ →
     (1 / 2 : ℝ) ≤ halfGap S_red ⟨k - 2, by omega⟩ →
      halfGap S i ≤ largeGapSum S_red - largeGapSum S) := by
  classical
  let S' := shiftTerminals S i
  rw [← largeGapSum_shiftTerminals S i]
  have hS'0 : halfGap S' ⟨0, by omega⟩ = halfGap S i := by
    rw [halfGap_shiftTerminals]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  let term (x : ℝ) : ℝ := if (1 / 2 : ℝ) ≤ x then x else 0
  have hEqL : ∀ {n : ℕ} (A : CircleTerminals n), largeGapSum A = ∑ j : Fin n, term (halfGap A j) := by
    intro n A; unfold largeGapSum; rw [Finset.sum_filter]
  rw [hEqL S', hEqL S_red]
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  let tL : Fin (k - 1) := ⟨k - 2, by omega⟩
  have ht0NeL : t0 ≠ tL := fun h => by have := congrArg Fin.val h; simp [t0, tL] at this; omega
  let sMid : Finset (Fin (k - 1)) := (Finset.univ.erase t0).erase tL
  let sMidS' : Finset (Fin k) := ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩
  have hMidEq : (∑ t ∈ sMid, term (halfGap S_red t)) = ∑ j ∈ sMidS', term (halfGap S' j) := by
    refine Finset.sum_bij (fun t _ => (⟨t.val + 1, by have := t.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · intro j hj
      have hjL : j.val ≠ k - 1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).2).1 (Fin.ext h)
      have hjLt := j.isLt
      exact ⟨⟨j.val - 1, by omega⟩,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tL] at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [t0] at this; omega, Finset.mem_univ _⟩⟩,
        Fin.ext (by simp; omega)⟩
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      rw [hGapMid t ht0 htL]
  have hSumR : (∑ t : Fin (k - 1), term (halfGap S_red t)) =
      term (halfGap S_red t0) + term (halfGap S_red tL) + ∑ t ∈ sMid, term (halfGap S_red t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ht0NeL.symm, Finset.mem_univ tL⟩)]; ring
  have h01Ne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  have h0LNe : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1LNe : (⟨1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hSumS' : (∑ j : Fin k, term (halfGap S' j)) =
      term (halfGap S' ⟨0, by omega⟩) + term (halfGap S' ⟨1, by omega⟩) + term (halfGap S' ⟨k - 1, by omega⟩) +
      ∑ j ∈ sMidS', term (halfGap S' j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h01Ne.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin k)⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h1LNe.symm, Finset.mem_erase.2 ⟨h0LNe.symm, Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)⟩⟩)]
    ring
  have hTerm0 : term (halfGap S' ⟨0, by omega⟩) = 0 := by
    dsimp only [term]; rw [hS'0, ite_eq_right (fun h => by linarith)]
  have hTermMono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → term x ≤ term y := by
    intro x y hx hxy; dsimp only [term]; split_ifs <;> linarith
  have hTermDiff : ∀ x d : ℝ, 0 < x → 0 < d → (1 / 2 : ℝ) ≤ x + d → d ≤ term (x + d) - term x := by
    intro x d hx hd hge; dsimp only [term]; split_ifs <;> linarith
  rw [hSumR, hSumS', hMidEq, hTerm0, zero_add]
  constructor
  · have h1 := hTermMono (halfGap S' ⟨1, by omega⟩) (halfGap S_red t0) (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0])
    have h2 := hTermMono (halfGap S' ⟨k - 1, by omega⟩) (halfGap S_red tL) (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast])
    linarith
  · intro h0ge hLge
    have h1 := hTermDiff (halfGap S' ⟨1, by omega⟩) ((halfGap S i - ϑ) / 2) (halfGap_pos S' _) (by linarith) (by linarith [hGap0])
    have h2 := hTermDiff (halfGap S' ⟨k - 1, by omega⟩) ((halfGap S i + ϑ) / 2) (halfGap_pos S' _) (by linarith) (by linarith [hGapLast])
    rw [hGap0, hGapLast]; linarith

/-! ### Section 3: Titu's Lemma & Step 3 Unified Large-Cherry Closure -/

/-- Elementary 2-line Cauchy–Schwarz / Titu's lemma for merging two quadratic terms. -/
lemma titu_quad_add {a₁ a₂ b₁ b₂ : ℝ} (_ha1 : 0 ≤ a₁) (_ha2 : 0 ≤ a₂) (hb1 : 0 < b₁) (hb2 : 0 < b₂) :
    (a₁ + a₂) ^ 2 / (b₁ + b₂) ≤ a₁ ^ 2 / b₁ + a₂ ^ 2 / b₂ := by
  have h1 : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
  rw [div_add_div _ _ (ne_of_gt hb1) (ne_of_gt hb2), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Step 3 unified closure: given a single large cherry (`0.98 < ψ ≤ π/2`) with either Case Ia/Ib (`ψ ≤ π/3`)
    or Case III (`ψ ≤ 1.065`), combining `σ ≥ melzakG ψ ϑt - Fmaster ψ + Δk` with
    `σ_base ≥ 0.034983 + 0.3776 * (π/2 - ψ̃₂)` and `2 ψ - γ - Δk ≤ ψ̃₃ < π - ψ̃₂` yields `0.0780 < σ + σ_base`! -/
lemma step3_regime_closure {ψ ϑt Δk ψ₂_fin ψ₃_fin σ σ_base : ℝ}
    (hψ_lo : 49 / 50 < ψ) (hψ_hi : ψ ≤ 1065 / 1000)
    (hϑ1 : -ψ < ϑt) (hϑ2 : ϑt < ψ)
    (hΔk0 : 0 ≤ Δk)
    (hΔk_pi3 : Real.pi / 3 < ψ → 3 * ψ - Real.pi < Δk)
    (hσ : melzakG ψ ϑt - Fmaster ψ + Δk ≤ σ)
    (hMax : 2 * ψ - (ψ - ϑt) / 2 - Δk ≤ ψ₃_fin)
    (hSumLt : ψ₂_fin + ψ₃_fin < Real.pi)
    (hBaseFl : (34983 / 1000000 : ℝ) < σ_base)
    (hBaseLin : (34983 / 1000000 : ℝ) + (3776 / 10000 : ℝ) * (Real.pi / 2 - ψ₂_fin) ≤ σ_base) :
    (780 / 10000 : ℝ) < σ + σ_base := by
  have hψ_pos : 0 < ψ := by linarith
  have hψ_pi2 : ψ ≤ Real.pi / 2 := by linarith [pi_gt_31415926]
  have hd0 := deltaZero_ge_01350 (le_of_lt hψ_lo) hψ_hi
  have hGap : (3 / 2 : ℝ) * ψ - Real.pi / 2 + deltaZero ψ - ((ψ - ϑt) / 2 - betaZero ψ) - Δk <
      Real.pi / 2 - ψ₂_fin := by
    unfold betaZero deltaZero; linarith
  by_cases hNeg : ϑt < 0
  · -- Regime 1 (`ϑt < 0`): `melzakG ψ ϑt ≥ rhoTri ψ - 1 + ψ / 2`!
    have hDist : rhoTri ψ - 1 ≤ Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos ϑt) := by
      rw [Real.le_sqrt (by linarith [rhoTri_ge_one (le_of_lt hψ_pos) hψ_pi2])
          (by have := Real.cos_le_one ϑt; nlinarith [rhoTri_ge_one (le_of_lt hψ_pos) hψ_pi2])]
      have := Real.cos_le_one ϑt; nlinarith [rhoTri_ge_one (le_of_lt hψ_pos) hψ_pi2]
    have hG : rhoTri ψ - 1 + ψ / 2 < melzakG ψ ϑt := by unfold melzakG; linarith
    have hF : Fmaster ψ = bSuper + ψ := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2])
    have hR1 := step3_neg_theta_gt (le_of_lt hψ_lo) hψ_hi
    linarith
  · push Not at hNeg
    -- Common lower bound on `B(ψ) - F(ψ) + 0.3776 * (3/2 ψ - π/2) + 0.6224 * Δk`:
    have hJ : (833 / 100000 : ℝ) <
        melzakB ψ - Fmaster ψ + (3776 / 10000 : ℝ) * (3 / 2 * ψ - Real.pi / 2) + (6224 / 10000 : ℝ) * Δk := by
      by_cases hpi3 : ψ ≤ Real.pi / 3
      · linarith [step3_J1_gt (le_of_lt hψ_lo) hpi3]
      · push Not at hpi3
        have h2 := step3_J2_gt (le_of_lt hpi3) hψ_hi
        have hΔ := hΔk_pi3 hpi3
        linarith
    by_cases hReg2 : thetaZero ψ ≤ ϑt
    · -- Regime 2 (`ϑt ≥ ϑ₀`, i.e., `γ ≤ β₀`):
      have hB := melzakB_le_melzakG hψ_pos hψ_pi2 (le_of_lt hϑ1) (le_of_lt hϑ2)
      have hδnp : (ψ - ϑt) / 2 - betaZero ψ ≤ 0 := by unfold betaZero; linarith
      nlinarith
    · -- Regime 3 (`0 ≤ ϑt < ϑ₀`): `melzakG_quad_ge_148` gives `+ 2.96 δ²`!
      push Not at hReg2
      have hQ := melzakG_quad_ge_148 (by linarith) hψ_pi2 hNeg (le_of_lt hReg2)
      set δ : ℝ := (ψ - ϑt) / 2 - betaZero ψ
      have hMin : -(12043 / 1000000 : ℝ) < (296 / 100 : ℝ) * δ ^ 2 - (3776 / 10000 : ℝ) * δ := by
        nlinarith [sq_nonneg (δ - 3776 / 59200)]
      nlinarith

/-! ### Section 4: One-Step Cherry Contraction Accounting (All Cases I/II/III) -/

private lemma mod_sub_add_mod {k a b : ℕ} (ha : a < k) (hb : b < k) :
    ((a + k - b) % k + b) % k = a := by
  by_cases hle : b ≤ a
  · have hlt : a - b < k := by omega
    rw [show a + k - b = (a - b) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show a - b + b = a by omega, Nat.mod_eq_of_lt ha]
  · have hlt : a + k - b < k := by omega
    rw [Nat.mod_eq_of_lt hlt, show a + k - b + b = a + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma choose_good_cherry {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    ∃ (i : Fin k) (j₀ : Fin T.nSteiner),
      IsConsecCherry T i j₀ ∧ i ≠ iMax ∧
      (((i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val) → halfGap S i ≤ Real.pi / 3) := by
  obtain ⟨i₁, i₂, j₁, j₂, _, hi12Ne, hNext1, hNext2, hC1, hC2⟩ := full_has_two_cherries hk4 S T hFull hPlanar
  have hTry : ∀ (i : Fin k), i ≠ iMax →
      (((i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val) → halfGap S i ≤ Real.pi / 3) ∨
      (Real.pi / 3 < halfGap S i ∧ ((i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val)) := by
    intro i _
    by_cases h : halfGap S i ≤ Real.pi / 3
    · exact Or.inl (fun _ => h)
    · by_cases ha : (i.val + k - 1) % k = iMax.val ∨ (i.val + 1) % k = iMax.val
      · exact Or.inr ⟨lt_of_not_ge h, ha⟩
      · exact Or.inl (fun h' => absurd h' ha)
  have hModSym : ∀ {a b : Fin k}, (b.val + k - 1) % k = a.val → (a.val + 1) % k = b.val := by
    intro a b hm; have h1 := a.isLt; have h2 := b.isLt
    by_cases h0 : b.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hm
      rw [← hm, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
    · have hlt : b.val - 1 < k := by omega
      rw [show b.val + k - 1 = (b.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hm
      rw [← hm, show b.val - 1 + 1 = b.val by omega, Nat.mod_eq_of_lt h2]
  by_cases h1M : i₁ = iMax
  · subst h1M
    rcases hTry i₂ hi12Ne.symm with hOK | ⟨_, hAdj⟩
    · exact ⟨i₂, j₂, hC2, hi12Ne.symm, hOK⟩
    · exfalso; rcases hAdj with hL | hR
      · exact hNext1 (hModSym hL)
      · exact hNext2 hR
  · rcases hTry i₁ h1M with hOK | ⟨hGt1, hAdj1⟩
    · exact ⟨i₁, j₁, hC1, h1M, hOK⟩
    · by_cases h2M : i₂ = iMax
      · subst h2M
        exfalso; rcases hAdj1 with hL | hR
        · exact hNext2 (hModSym hL)
        · exact hNext1 hR
      · have h3Sum : halfGap S i₁ + halfGap S i₂ + halfGap S iMax ≤ Real.pi := by
          have hSub : ({i₁, i₂, iMax} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hS := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => le_of_lt (halfGap_pos S j))
          rw [sum_halfGap_eq_pi S, Finset.sum_insert (by simp [hi12Ne, h1M]), Finset.sum_pair h2M] at hS
          linarith
        have h2Le : halfGap S i₂ ≤ Real.pi / 3 := by linarith [hiMax i₁]
        exact ⟨i₂, j₂, hC2, h2M, fun _ => h2Le⟩

private lemma secondGapVal_shiftTerminals {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (i iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    secondGapVal hk3 (shiftTerminals S i) = secondGapVal hk3 S := by
  let S' := shiftTerminals S i
  obtain ⟨hiMax', _⟩ := shiftTerminals_gapSumOmit Fmaster S i iMax hiMax
  let iM : Fin k := ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hLeS, jS, hjSNe, hjSEq⟩ := secondGapVal_spec hk3 S hiMax
  obtain ⟨hLe', j', hj'Ne, hj'Eq⟩ := secondGapVal_spec hk3 S' hiMax'
  have hhi := i.isLt; have hhm := iMax.isLt
  apply le_antisymm
  · rw [← hj'Eq, halfGap_shiftTerminals]
    apply hLeS
    intro hEq
    have h1 : (j'.val + i.val) % k = iMax.val := congrArg Fin.val hEq
    have h2 : j'.val = (iMax.val + k - i.val) % k := by
      have hj' := j'.isLt
      by_cases hsum : j'.val + i.val < k
      · rw [Nat.mod_eq_of_lt hsum] at h1
        rw [show iMax.val + k - i.val = j'.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
      · have hMod : (j'.val + i.val) % k = j'.val + i.val - k := by
          conv_lhs => rw [show j'.val + i.val = (j'.val + i.val - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hMod] at h1
        rw [show iMax.val + k - i.val = j'.val by omega, Nat.mod_eq_of_lt hj']
    exact hj'Ne (Fin.ext h2)
  · rw [← hjSEq]
    let jS' : Fin k := ⟨(jS.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩
    have hjS'Eq : halfGap S' jS' = halfGap S jS := by
      rw [halfGap_shiftTerminals]; congr 1; apply Fin.ext
      exact mod_sub_add_mod jS.isLt hhi
    have hjS'Ne : jS' ≠ iM := by
      intro hEq; apply hjSNe; apply Fin.ext
      have h1 : (jS.val + k - i.val) % k = (iMax.val + k - i.val) % k := congrArg Fin.val hEq
      have h2 := congrArg (fun x => (x + i.val) % k) h1
      rw [mod_sub_add_mod jS.isLt hhi, mod_sub_add_mod hhm hhi] at h2; exact h2
    rw [← hjS'Eq]; exact hLe' jS' hjS'Ne

private lemma dispatch_I_III {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k)
    (i : Fin k) (S_red : CircleTerminals (k - 1)) (ϑ σ ϑt Δk : ℝ)
    (hψ_pos : 0 < halfGap S i) (hψ_le : halfGap S i ≤ Real.pi / 2)
    (hϑ1 : -halfGap S i < ϑ) (hϑ2 : ϑ < halfGap S i)
    (hGap0 : halfGap S_red ⟨0, by omega⟩ = halfGap (shiftTerminals S i) ⟨1, by omega⟩ + (halfGap S i - ϑ) / 2)
    (hGapLast : halfGap S_red ⟨k - 2, by omega⟩ = halfGap (shiftTerminals S i) ⟨k - 1, by omega⟩ + (halfGap S i + ϑ) / 2)
    (hGapMid : ∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
      halfGap S_red t = halfGap (shiftTerminals S i) ⟨t.val + 1, by omega⟩)
    (h2ndPres : halfGap S i < 1 / 2 → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S →
      (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red)
    (hϑEq : ϑt = ϑ ∨ ϑt = -ϑ) (hΔk0 : 0 ≤ Δk)
    (hΔk3 : Real.pi / 3 < halfGap S i → 3 * halfGap S i - Real.pi < Δk)
    (hσGe : melzakG (halfGap S i) ϑt - Fmaster (halfGap S i) + Δk ≤ σ)
    (hMaxGe : 2 * halfGap S i - (halfGap S i - ϑt) / 2 - Δk ≤ maxGapVal S_red)
    (hSmallBranch : halfGap S i < 1 / 2 → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red →
      ∃ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₁ ∧ 0 ≤ Δ₂ ∧
        secondGapVal (by omega) S_red - secondGapVal (by omega) S ≤ Δ₁ + Δ₂ ∧
        (0 < Δ₂ → halfGap S i ≤ largeGapSum S_red - largeGapSum S) ∧
        (55 / 100 : ℝ) * Δ₁ + (1 / 4 : ℝ) * Δ₂ ^ 2 / halfGap S i ≤ σ) :
    0 < σ ∧
    ((4335 / 100000 : ℝ) < σ ∨
     (∃ ψ' ϑ' Δ' : ℝ, 49 / 50 < ψ' ∧ ψ' ≤ 1065 / 1000 ∧ -ψ' < ϑ' ∧ ϑ' < ψ' ∧ 0 ≤ Δ' ∧
       (Real.pi / 3 < ψ' → 3 * ψ' - Real.pi < Δ') ∧
       melzakG ψ' ϑ' - Fmaster ψ' + Δ' ≤ σ ∧ 2 * ψ' - (ψ' - ϑ') / 2 - Δ' ≤ maxGapVal S_red) ∨
     (∃ ψ' : ℝ, 0 < ψ' ∧ ψ' < 1 / 2 ∧ largeGapSum S ≤ largeGapSum S_red ∧
       ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red) ∧
       ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red →
         ∃ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₁ ∧ 0 ≤ Δ₂ ∧
           secondGapVal (by omega) S_red - secondGapVal (by omega) S ≤ Δ₁ + Δ₂ ∧
           (0 < Δ₂ → ψ' ≤ largeGapSum S_red - largeGapSum S) ∧
           (55 / 100 : ℝ) * Δ₁ + (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ' ≤ σ))) := by
  set ψ : ℝ := halfGap S i
  have hϑ1' : -ψ < ϑt := by rcases hϑEq with rfl | rfl <;> linarith
  have hϑ2' : ϑt < ψ := by rcases hϑEq with rfl | rfl <;> linarith
  have hBge : melzakB ψ ≤ melzakG ψ ϑt := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1') (le_of_lt hϑ2')
  have hσPos : 0 < σ := by
    by_cases hpi3 : ψ ≤ Real.pi / 3
    · have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos hpi3; linarith
    · push Not at hpi3
      have hF : Fmaster ψ = bSuper + ψ := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2, pi_gt_31415926])
      have hΔ := hΔk3 hpi3
      by_cases h1065 : 1065 / 1000 < ψ
      · linarith [step3_caseIII_gt_1065 h1065 hψ_le]
      · push Not at h1065
        have hJ2 := step3_J2_gt (le_of_lt hpi3) h1065
        have hStep : (melzakB ψ - Fmaster ψ + (3 * ψ - Real.pi)) ≥
            melzakB ψ - Fmaster ψ + (3776 / 10000 : ℝ) * (3 / 2 * ψ - Real.pi / 2) + (6224 / 10000 : ℝ) * (3 * ψ - Real.pi) := by
          have : 3 * ψ - Real.pi - ((3776 / 10000 : ℝ) * (3 / 2 * ψ - Real.pi / 2) + (6224 / 10000 : ℝ) * (3 * ψ - Real.pi)) =
              (5664 / 10000 : ℝ) * (ψ - Real.pi / 3) := by ring
          linarith
        linarith
  refine ⟨hσPos, ?_⟩
  by_cases hSmall : ψ < 1 / 2
  · right; right
    have hL := (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).1
    exact ⟨ψ, hψ_pos, hSmall, hL, h2ndPres hSmall, hSmallBranch hSmall⟩
  · push Not at hSmall
    by_cases hMed : ψ ≤ 49 / 50
    · left; linarith [medium_cherry_surplus hSmall hMed]
    · push Not at hMed
      by_cases h1065 : ψ ≤ 1065 / 1000
      · right; left; exact ⟨ψ, ϑt, Δk, hMed, h1065, hϑ1', hϑ2', hΔk0, hΔk3, hσGe, hMaxGe⟩
      · push Not at h1065
        left
        have hpi3 : Real.pi / 3 < ψ := by linarith [pi_lt_31415927]
        have hF : Fmaster ψ = bSuper + ψ := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2])
        have hΔ := hΔk3 hpi3
        linarith [step3_caseIII_gt_1065 h1065 hψ_le]

private lemma one_step_caseI_branch {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k)
    (i iMax : Fin k) (S_red : CircleTerminals (k - 1)) (iMax_red : Fin (k - 1))
    (hiMaxR : IsMaxGapIdx S_red iMax_red)
    (ϑ σ : ℝ)
    (hψ_pos : 0 < halfGap S i) (hψ_le : halfGap S i ≤ Real.pi / 2)
    (hψ_pi3 : halfGap S i ≤ Real.pi / 3)
    (hϑ1 : -halfGap S i < ϑ) (hϑ2 : ϑ < halfGap S i)
    (hGap0 : halfGap S_red ⟨0, by omega⟩ = halfGap (shiftTerminals S i) ⟨1, by omega⟩ + (halfGap S i - ϑ) / 2)
    (hGapLast : halfGap S_red ⟨k - 2, by omega⟩ = halfGap (shiftTerminals S i) ⟨k - 1, by omega⟩ + (halfGap S i + ϑ) / 2)
    (hGapMid : ∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
      halfGap S_red t = halfGap (shiftTerminals S i) ⟨t.val + 1, by omega⟩)
    (hiMax' : IsMaxGapIdx (shiftTerminals S i) ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩)
    (hS'0 : halfGap (shiftTerminals S i) ⟨0, by omega⟩ = halfGap S i)
    (h2ndEq' : secondGapVal (by omega) (shiftTerminals S i) = secondGapVal (by omega) S)
    (hMidSum : (∑ t ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k - 1))).erase ⟨k - 2, by omega⟩, Fmaster (halfGap S_red t)) =
      ∑ j ∈ ((Finset.univ.erase (⟨0, by omega⟩ : Fin k)).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩,
        Fmaster (halfGap (shiftTerminals S i) j))
    (hSumAllR : (∑ t : Fin (k - 1), Fmaster (halfGap S_red t)) =
      Fmaster (halfGap S_red ⟨0, by omega⟩) + Fmaster (halfGap S_red ⟨k - 2, by omega⟩) +
      ∑ t ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k - 1))).erase ⟨k - 2, by omega⟩, Fmaster (halfGap S_red t))
    (hSumAllS' : (∑ j : Fin k, Fmaster (halfGap (shiftTerminals S i) j)) =
      Fmaster (halfGap S i) + Fmaster (halfGap (shiftTerminals S i) ⟨1, by omega⟩) +
      Fmaster (halfGap (shiftTerminals S i) ⟨k - 1, by omega⟩) +
      ∑ j ∈ ((Finset.univ.erase (⟨0, by omega⟩ : Fin k)).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩,
        Fmaster (halfGap (shiftTerminals S i) j))
    (hGβ : melzakG (halfGap S i) ϑ = dist (unitPt ϑ) (rhoTri (halfGap S i) : ℂ) + (halfGap S i - ϑ) / 2)
    (hGα : melzakG (halfGap S i) (-ϑ) = dist (unitPt ϑ) (rhoTri (halfGap S i) : ℂ) + (halfGap S i + ϑ) / 2)
    (hσEq : σ = dist (unitPt ϑ) (rhoTri (halfGap S i) : ℂ) -
      (gapSumOmit Fmaster (shiftTerminals S i) ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩ -
       gapSumOmit Fmaster S_red iMax_red))
    (h2ndPres : halfGap S i < 1 / 2 → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S →
      (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red)
    (hCaseI : (iMax.val + k - i.val) % k = 1 ∨ (iMax.val + k - i.val) % k = k - 1) :
    0 < σ ∧
    ((4335 / 100000 : ℝ) < σ ∨
     (∃ ψ' ϑ' Δ' : ℝ, 49 / 50 < ψ' ∧ ψ' ≤ 1065 / 1000 ∧ -ψ' < ϑ' ∧ ϑ' < ψ' ∧ 0 ≤ Δ' ∧
       (Real.pi / 3 < ψ' → 3 * ψ' - Real.pi < Δ') ∧
       melzakG ψ' ϑ' - Fmaster ψ' + Δ' ≤ σ ∧ 2 * ψ' - (ψ' - ϑ') / 2 - Δ' ≤ maxGapVal S_red) ∨
     (∃ ψ' : ℝ, 0 < ψ' ∧ ψ' < 1 / 2 ∧ largeGapSum S ≤ largeGapSum S_red ∧
       ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red) ∧
       ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red →
         ∃ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₁ ∧ 0 ≤ Δ₂ ∧
           secondGapVal (by omega) S_red - secondGapVal (by omega) S ≤ Δ₁ + Δ₂ ∧
           (0 < Δ₂ → ψ' ≤ largeGapSum S_red - largeGapSum S) ∧
           (55 / 100 : ℝ) * Δ₁ + (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ' ≤ σ))) := by
  classical
  let S' := shiftTerminals S i
  let iM : Fin k := ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩
  set ψ : ℝ := halfGap S i
  set α : ℝ := (ψ + ϑ) / 2
  set β : ℝ := (ψ - ϑ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  let tL : Fin (k - 1) := ⟨k - 2, by omega⟩
  let sMid : Finset (Fin (k - 1)) := (Finset.univ.erase t0).erase tL
  let sMidS' : Finset (Fin k) := ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩
  have hGap0' : halfGap S_red t0 = halfGap S' ⟨1, by omega⟩ + β := hGap0
  have hGapLast' : halfGap S_red tL = halfGap S' ⟨k - 1, by omega⟩ + α := hGapLast
  have hDispatchI_III := fun (ϑt Δk : ℝ) =>
    dispatch_I_III hk4 S i S_red ϑ σ ϑt Δk hψ_pos hψ_le hϑ1 hϑ2 hGap0 hGapLast hGapMid h2ndPres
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
          · rw [show iM = ⟨1, by omega⟩ from Fin.ext h1'] at hleM
            exact le_trans (by linarith [hGap0']) (le_max_left _ _)
          · rw [show iM = ⟨k - 1, by omega⟩ from Fin.ext hL'] at hleM
            exact le_trans (by linarith [hGapLast']) (le_max_right _ _)
    rcases le_total (halfGap S_red tL) (halfGap S_red t0) with h | h
    · left; intro t; have := hMaxT t; rwa [max_eq_left h] at this
    · right; intro t; have := hMaxT t; rwa [max_eq_right h] at this
  have hMidLe2nd : ∀ t : Fin (k - 1), t ≠ t0 → t ≠ tL → halfGap S_red t ≤ secondGapVal (by omega) S := by
    intro t ht0 htL
    have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
    have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
    rw [hGapMid t h1 h2, ← h2ndEq']
    exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨t.val + 1, by omega⟩
      (fun h => by have hv : t.val + 1 = iM.val := congrArg Fin.val h; dsimp only [iM] at hv; rcases hCaseI with h1' | hL' <;> omega)
  rcases hCaseI with hiM1 | hiML
  · have hiMEq : iM = ⟨1, by omega⟩ := Fin.ext hiM1
    have hGapS' : gapSumOmit Fmaster S' iM =
        Fmaster ψ + Fmaster (halfGap S' ⟨k - 1, by omega⟩) + ∑ j ∈ sMidS', Fmaster (halfGap S' j) := by
      unfold gapSumOmit
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => Fmaster (halfGap S' j)) (Finset.mem_univ iM)
      rw [hSumAllS'] at h; rw [hiMEq] at h ⊢; linarith
    have hL_le2nd : halfGap S' ⟨k - 1, by omega⟩ ≤ secondGapVal (by omega) S := by
      rw [← h2ndEq']; exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨k - 1, by omega⟩
        (fun h => by have hv : k - 1 = iM.val := congrArg Fin.val h; dsimp only [iM] at hv; omega)
    rcases hMaxIn0L with hM0 | hML
    · have hGapR : gapSumOmit Fmaster S_red iMax_red =
          Fmaster (halfGap S_red tL) + ∑ t ∈ sMid, Fmaster (halfGap S_red t) := by
        rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hM0]
        unfold gapSumOmit
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ t0)
        rw [hSumAllR] at h; linarith
      have hA1 : α ≤ Fmaster (halfGap S_red tL) - Fmaster (halfGap S' ⟨k - 1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨k - 1, by omega⟩) (y := halfGap S_red tL)
          (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast'])
        linarith [hGapLast']
      have hσGe : melzakG ψ (-ϑ) - Fmaster ψ + 0 ≤ σ := by rw [hσEq, hGapS', hGapR, hMidSum, hGα]; linarith
      have hMaxGe : 2 * ψ - (ψ - -ϑ) / 2 - 0 ≤ maxGapVal S_red := by
        rw [maxGapVal_eq_of_isMax S_red hM0, hGap0']
        have h1 : ψ ≤ halfGap S' ⟨1, by omega⟩ := by rw [← hS'0, ← hiMEq]; exact hiMax' ⟨0, by omega⟩
        dsimp only [β]; linarith
      refine hDispatchI_III (-ϑ) 0 (Or.inr rfl) le_rfl (fun h => absurd h (not_lt.2 hψ_pi3)) hσGe hMaxGe ?_
      intro hSmall h2ndGe
      obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hM0
      by_cases hj2L : j2 = tL
      · subst hj2L
        set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
        refine ⟨0, Δ, le_rfl, le_max_left _ _, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
        · intro _
          have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := by linarith
          have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := le_trans hLge (hM0 tL)
          exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
        · have hΔle : Δ ≤ α := max_le (le_of_lt hα_pos) (by linarith [hGapLast'])
          have hSq : Δ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hΔle 2
          have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) (by linarith : -ψ < -ϑ) (by linarith : -ϑ < ψ)
          have hEqα : (ψ - -ϑ) / 2 = α := by dsimp only [α]; ring
          rw [hEqα] at hQ
          have hdiv : (1 / 4 : ℝ) * Δ ^ 2 / ψ ≤ (1 / 4 : ℝ) * α ^ 2 / ψ :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
          linarith
      · have hle := hMidLe2nd j2 hj2Ne hj2L
        refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
        have hB := melzakB_le_melzakG hψ_pos hψ_le (by linarith : -ψ ≤ -ϑ) (by linarith : -ϑ ≤ ψ)
        have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos hψ_pi3
        simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith
    · have hGapR : gapSumOmit Fmaster S_red iMax_red =
          Fmaster (halfGap S_red t0) + ∑ t ∈ sMid, Fmaster (halfGap S_red t) := by
        rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hML]
        unfold gapSumOmit
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ tL)
        rw [hSumAllR] at h; linarith
      set Δk : ℝ := halfGap S' ⟨1, by omega⟩ - halfGap S' ⟨k - 1, by omega⟩
      have hΔk0 : 0 ≤ Δk := sub_nonneg.2 (by rw [← hiMEq]; exact hiMax' ⟨k - 1, by omega⟩)
      have hA1 : Δk + β ≤ Fmaster (halfGap S_red t0) - Fmaster (halfGap S' ⟨k - 1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨k - 1, by omega⟩) (y := halfGap S_red t0)
          (le_of_lt (halfGap_pos S' _)) (by dsimp only [Δk] at hΔk0; linarith [hGap0'])
        dsimp only [Δk]; linarith [hGap0']
      have hσGe : melzakG ψ ϑ - Fmaster ψ + Δk ≤ σ := by rw [hσEq, hGapS', hGapR, hMidSum, hGβ]; linarith
      have hMaxGe : 2 * ψ - (ψ - ϑ) / 2 - Δk ≤ maxGapVal S_red := by
        rw [maxGapVal_eq_of_isMax S_red hML, hGapLast']
        have h1 : ψ ≤ halfGap S' ⟨1, by omega⟩ := by rw [← hS'0, ← hiMEq]; exact hiMax' ⟨0, by omega⟩
        dsimp only [Δk, α]; linarith
      refine hDispatchI_III ϑ Δk (Or.inl rfl) hΔk0 (fun h => absurd h (not_lt.2 hψ_pi3)) hσGe hMaxGe ?_
      intro hSmall h2ndGe
      obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hML
      by_cases hj20 : j2 = t0
      · subst hj20
        set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
        set Δ₁ := min Δ Δk
        set Δ₂ := Δ - Δ₁
        have hΔ1_0 : 0 ≤ Δ₁ := le_min (le_max_left _ _) hΔk0
        have hΔ2_0 : 0 ≤ Δ₂ := sub_nonneg.2 (min_le_left _ _)
        have hΔ2_le : Δ₂ ≤ β := by
          dsimp only [Δ₂, Δ₁, Δ, Δk]
          rcases min_cases (max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S))
            (halfGap S' ⟨1, by omega⟩ - halfGap S' ⟨k - 1, by omega⟩) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; linarith
          · rw [hm]; rcases max_cases 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S) with ⟨hM, _⟩ | ⟨hM, _⟩
            · rw [hM]; linarith
            · rw [hM]; linarith [hGap0']
        refine ⟨Δ₁, Δ₂, hΔ1_0, hΔ2_0, by dsimp only [Δ₂]; linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
        · intro _
          have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := by linarith
          have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := le_trans h0ge (hML t0)
          exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
        · have hSq : Δ₂ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hΔ2_0 hΔ2_le 2
          have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) hϑ1 hϑ2
          have hdiv : (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ ≤ (1 / 4 : ℝ) * β ^ 2 / ψ :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
          have hΔ1le : Δ₁ ≤ Δk := min_le_right _ _
          linarith
      · have hle := hMidLe2nd j2 hj20 hj2Ne
        refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
        have hB := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
        have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos hψ_pi3
        simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith
  · have hiMEq : iM = ⟨k - 1, by omega⟩ := Fin.ext hiML
    have hGapS' : gapSumOmit Fmaster S' iM =
        Fmaster ψ + Fmaster (halfGap S' ⟨1, by omega⟩) + ∑ j ∈ sMidS', Fmaster (halfGap S' j) := by
      unfold gapSumOmit
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => Fmaster (halfGap S' j)) (Finset.mem_univ iM)
      rw [hSumAllS'] at h; rw [hiMEq] at h ⊢; linarith
    have hR_le2nd : halfGap S' ⟨1, by omega⟩ ≤ secondGapVal (by omega) S := by
      rw [← h2ndEq']; exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨1, by omega⟩
        (fun h => by have hv : (1 : ℕ) = iM.val := congrArg Fin.val h; dsimp only [iM] at hv; omega)
    rcases hMaxIn0L with hM0 | hML
    · have hGapR : gapSumOmit Fmaster S_red iMax_red =
          Fmaster (halfGap S_red tL) + ∑ t ∈ sMid, Fmaster (halfGap S_red t) := by
        rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hM0]
        unfold gapSumOmit
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ t0)
        rw [hSumAllR] at h; linarith
      set Δk : ℝ := halfGap S' ⟨k - 1, by omega⟩ - halfGap S' ⟨1, by omega⟩
      have hΔk0 : 0 ≤ Δk := sub_nonneg.2 (by rw [← hiMEq]; exact hiMax' ⟨1, by omega⟩)
      have hA1 : Δk + α ≤ Fmaster (halfGap S_red tL) - Fmaster (halfGap S' ⟨1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨1, by omega⟩) (y := halfGap S_red tL)
          (le_of_lt (halfGap_pos S' _)) (by dsimp only [Δk] at hΔk0; linarith [hGapLast'])
        dsimp only [Δk]; linarith [hGapLast']
      have hσGe : melzakG ψ (-ϑ) - Fmaster ψ + Δk ≤ σ := by rw [hσEq, hGapS', hGapR, hMidSum, hGα]; linarith
      have hMaxGe : 2 * ψ - (ψ - -ϑ) / 2 - Δk ≤ maxGapVal S_red := by
        rw [maxGapVal_eq_of_isMax S_red hM0, hGap0']
        have h1 : ψ ≤ halfGap S' ⟨k - 1, by omega⟩ := by rw [← hS'0, ← hiMEq]; exact hiMax' ⟨0, by omega⟩
        dsimp only [Δk, β]; linarith
      refine hDispatchI_III (-ϑ) Δk (Or.inr rfl) hΔk0 (fun h => absurd h (not_lt.2 hψ_pi3)) hσGe hMaxGe ?_
      intro hSmall h2ndGe
      obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hM0
      by_cases hj2L : j2 = tL
      · subst hj2L
        set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
        set Δ₁ := min Δ Δk
        set Δ₂ := Δ - Δ₁
        have hΔ1_0 : 0 ≤ Δ₁ := le_min (le_max_left _ _) hΔk0
        have hΔ2_0 : 0 ≤ Δ₂ := sub_nonneg.2 (min_le_left _ _)
        have hΔ2_le : Δ₂ ≤ α := by
          dsimp only [Δ₂, Δ₁, Δ, Δk]
          rcases min_cases (max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S))
            (halfGap S' ⟨k - 1, by omega⟩ - halfGap S' ⟨1, by omega⟩) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; linarith
          · rw [hm]; rcases max_cases 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S) with ⟨hM, _⟩ | ⟨hM, _⟩
            · rw [hM]; linarith
            · rw [hM]; linarith [hGapLast']
        refine ⟨Δ₁, Δ₂, hΔ1_0, hΔ2_0, by dsimp only [Δ₂]; linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
        · intro _
          have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := by linarith
          have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := le_trans hLge (hM0 tL)
          exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
        · have hSq : Δ₂ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hΔ2_0 hΔ2_le 2
          have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) (by linarith : -ψ < -ϑ) (by linarith : -ϑ < ψ)
          have hEqα : (ψ - -ϑ) / 2 = α := by dsimp only [α]; ring
          rw [hEqα] at hQ
          have hdiv : (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ ≤ (1 / 4 : ℝ) * α ^ 2 / ψ :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
          have hΔ1le : Δ₁ ≤ Δk := min_le_right _ _
          linarith
      · have hle := hMidLe2nd j2 hj2Ne hj2L
        refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
        have hB := melzakB_le_melzakG hψ_pos hψ_le (by linarith : -ψ ≤ -ϑ) (by linarith : -ϑ ≤ ψ)
        have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos hψ_pi3
        simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith
    · have hGapR : gapSumOmit Fmaster S_red iMax_red =
          Fmaster (halfGap S_red t0) + ∑ t ∈ sMid, Fmaster (halfGap S_red t) := by
        rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hML]
        unfold gapSumOmit
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ tL)
        rw [hSumAllR] at h; linarith
      have hA1 : β ≤ Fmaster (halfGap S_red t0) - Fmaster (halfGap S' ⟨1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨1, by omega⟩) (y := halfGap S_red t0)
          (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0'])
        linarith [hGap0']
      have hσGe : melzakG ψ ϑ - Fmaster ψ + 0 ≤ σ := by rw [hσEq, hGapS', hGapR, hMidSum, hGβ]; linarith
      have hMaxGe : 2 * ψ - (ψ - ϑ) / 2 - 0 ≤ maxGapVal S_red := by
        rw [maxGapVal_eq_of_isMax S_red hML, hGapLast']
        have h1 : ψ ≤ halfGap S' ⟨k - 1, by omega⟩ := by rw [← hS'0, ← hiMEq]; exact hiMax' ⟨0, by omega⟩
        dsimp only [α]; linarith
      refine hDispatchI_III ϑ 0 (Or.inl rfl) le_rfl (fun h => absurd h (not_lt.2 hψ_pi3)) hσGe hMaxGe ?_
      intro hSmall h2ndGe
      obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hML
      by_cases hj20 : j2 = t0
      · subst hj20
        set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
        refine ⟨0, Δ, le_rfl, le_max_left _ _, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
        · intro _
          have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := by linarith
          have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := le_trans h0ge (hML t0)
          exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
        · have hΔle : Δ ≤ β := max_le (le_of_lt hβ_pos) (by linarith [hGap0'])
          have hSq : Δ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hΔle 2
          have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) hϑ1 hϑ2
          have hdiv : (1 / 4 : ℝ) * Δ ^ 2 / ψ ≤ (1 / 4 : ℝ) * β ^ 2 / ψ :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
          linarith
      · have hle := hMidLe2nd j2 hj20 hj2Ne
        refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
        have hB := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
        have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos hψ_pi3
        simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith

/-- Exact single-step surplus accounting for one cherry contraction on `k ≥ 4` terminals:
    produces `(S_red, T_red)` (`k - 1` terminals, full & planar) with `σ > 0`, `maxGapVal S ≤ maxGapVal S_red`,
    AND exhaustively delivers ONE of:
    1. Instant closure `4335 / 100000 < σ` (medium cherry, large Case II, or large Case III `ψ > 1.065`);
    2. Step-3 large-cherry certificate (closes whenever `1.46 < ψ̃₂` via `step3_regime_closure`);
    3. Small-cherry Step-4 accounting (`ψ < 1/2`, `largeGapSum S ≤ largeGapSum S_red`,
       and whenever `1/2 ≤ secondGapVal S_red`, exact `(Δ₁, Δ₂)` linear+quadratic decomposition)! -/
private lemma one_step_cherry_accounting {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    ∃ (S_red : CircleTerminals (k - 1)) (T_red : CircleSteinerTree S_red)
      (iMax_red : Fin (k - 1)),
      T_red.IsFull ∧ T_red.IsPlanar ∧ IsMaxGapIdx S_red iMax_red ∧
      maxGapVal S ≤ maxGapVal S_red ∧
      let σ := (T.length - gapSumOmit Fmaster S iMax) - (T_red.length - gapSumOmit Fmaster S_red iMax_red)
      0 < σ ∧
      ((4335 / 100000 : ℝ) < σ ∨
       (∃ ψ ϑt Δk : ℝ, 49 / 50 < ψ ∧ ψ ≤ 1065 / 1000 ∧ -ψ < ϑt ∧ ϑt < ψ ∧ 0 ≤ Δk ∧
         (Real.pi / 3 < ψ → 3 * ψ - Real.pi < Δk) ∧
         melzakG ψ ϑt - Fmaster ψ + Δk ≤ σ ∧
         2 * ψ - (ψ - ϑt) / 2 - Δk ≤ maxGapVal S_red) ∨
       (∃ ψ : ℝ, 0 < ψ ∧ ψ < 1 / 2 ∧ largeGapSum S ≤ largeGapSum S_red ∧
         ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red) ∧
         ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red →
           ∃ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₁ ∧ 0 ≤ Δ₂ ∧
             secondGapVal (by omega) S_red - secondGapVal (by omega) S ≤ Δ₁ + Δ₂ ∧
             (0 < Δ₂ → ψ ≤ largeGapSum S_red - largeGapSum S) ∧
             (55 / 100 : ℝ) * Δ₁ + (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ ≤ σ))) := by
  classical
  obtain ⟨i, j₀, hCherry, hiNeMax, hAdjSmall⟩ := choose_good_cherry hk4 S T hFull hPlanar iMax hiMax
  set ψ : ℝ := halfGap S i
  have hψ_pos : 0 < ψ := halfGap_pos S i
  have hψ_le : ψ ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S hiMax hiNeMax
  obtain ⟨S_red, T_red, ϑ, hϑ1, hϑ2, hFullR, hPlanarR, hLenEq, hGap0, hGapLast, hGapMid⟩ :=
    cherry_contraction (by omega) S T hFull hPlanar i j₀ hCherry hψ_le
  obtain ⟨iMax_red, _, hiMaxR_spec⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k - 1))) (halfGap S_red)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hiMaxR : IsMaxGapIdx S_red iMax_red := fun t => hiMaxR_spec t (Finset.mem_univ t)
  let S' := shiftTerminals S i
  obtain ⟨hiMax', hGapShift⟩ := shiftTerminals_gapSumOmit Fmaster S i iMax hiMax
  let iM : Fin k := ⟨(iMax.val + k - i.val) % k, Nat.mod_lt _ (by omega)⟩
  have hS'0 : halfGap S' ⟨0, by omega⟩ = ψ := by
    rw [halfGap_shiftTerminals]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have hiM_ne0 : iM.val ≠ 0 := by
    intro h0; have hhi := i.isLt; have hhm := iMax.isLt; dsimp only [iM] at h0
    by_cases hle : i.val ≤ iMax.val
    · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
      exact hiNeMax (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  have hMaxEq' : halfGap S' iM = maxGapVal S := by
    rw [maxGapVal_eq_of_isMax S hiMax, halfGap_shiftTerminals]
    congr 1; apply Fin.ext; exact mod_sub_add_mod iMax.isLt i.isLt
  have h2ndEq' : secondGapVal (by omega) S' = secondGapVal (by omega) S :=
    secondGapVal_shiftTerminals (by omega) S i iMax hiMax
  set α : ℝ := (ψ + ϑ) / 2
  set β : ℝ := (ψ - ϑ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hαβ : α + β = ψ := by dsimp only [α, β]; ring
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  let tL : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hGap0' : halfGap S_red t0 = halfGap S' ⟨1, by omega⟩ + β := hGap0
  have hGapLast' : halfGap S_red tL = halfGap S' ⟨k - 1, by omega⟩ + α := hGapLast
  have ht0NeL : t0 ≠ tL := fun h => by have := congrArg Fin.val h; simp [t0, tL] at this; omega
  let sMid : Finset (Fin (k - 1)) := (Finset.univ.erase t0).erase tL
  let sMidS' : Finset (Fin k) := ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨k - 1, by omega⟩
  have hMidSum : (∑ t ∈ sMid, Fmaster (halfGap S_red t)) = ∑ j ∈ sMidS', Fmaster (halfGap S' j) := by
    refine Finset.sum_bij (fun t _ => (⟨t.val + 1, by have := t.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      exact Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · intro j hj
      have hjL : j.val ≠ k - 1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).2).1 (Fin.ext h)
      have hjLt := j.isLt
      exact ⟨⟨j.val - 1, by omega⟩,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tL] at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [t0] at this; omega, Finset.mem_univ _⟩⟩,
        Fin.ext (by simp; omega)⟩
    · intro t ht
      have hneL : t ≠ tL := (Finset.mem_erase.1 ht).1
      have hne0 : t ≠ t0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      have ht0 : 0 < t.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have htL : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => hneL (Fin.ext h); omega
      rw [hGapMid t ht0 htL]
  have hSumAllR : (∑ t : Fin (k - 1), Fmaster (halfGap S_red t)) =
      Fmaster (halfGap S_red t0) + Fmaster (halfGap S_red tL) + ∑ t ∈ sMid, Fmaster (halfGap S_red t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ht0NeL.symm, Finset.mem_univ tL⟩)]; ring
  have h01Ne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  have h0LNe : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1LNe : (⟨1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hSumAllS' : (∑ j : Fin k, Fmaster (halfGap S' j)) =
      Fmaster ψ + Fmaster (halfGap S' ⟨1, by omega⟩) + Fmaster (halfGap S' ⟨k - 1, by omega⟩) +
      ∑ j ∈ sMidS', Fmaster (halfGap S' j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h01Ne.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin k)⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h1LNe.symm, Finset.mem_erase.2 ⟨h0LNe.symm, Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)⟩⟩),
        hS'0]; ring
  have hiM_adj : (iM.val = 1 ∨ iM.val = k - 1) → ψ ≤ Real.pi / 3 := by
    intro h; apply hAdjSmall
    have hiL := i.isLt; have hmL := iMax.isLt; dsimp only [iM] at h
    rcases h with h1 | hL
    · right
      by_cases hle : i.val ≤ iMax.val
      · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; rw [show i.val + 1 = k by omega, Nat.mod_self]; omega
    · left
      by_cases hle : i.val ≤ iMax.val
      · rw [show iMax.val + k - i.val = (iMax.val - i.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hL
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hL
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  -- Helper: `maxGapVal S ≤ maxGapVal S_red`:
  have hMaxMono : maxGapVal S ≤ maxGapVal S_red := by
    rw [maxGapVal_eq_of_isMax S_red hiMaxR, ← hMaxEq']
    by_cases h1 : iM.val = 1
    · have : iM = ⟨1, by omega⟩ := Fin.ext h1; rw [this]
      exact le_trans (by linarith [hGap0] : halfGap S' ⟨1, by omega⟩ ≤ halfGap S_red t0) (hiMaxR t0)
    · by_cases hL : iM.val = k - 1
      · have : iM = ⟨k - 1, by omega⟩ := Fin.ext hL; rw [this]
        exact le_trans (by linarith [hGapLast] : halfGap S' ⟨k - 1, by omega⟩ ≤ halfGap S_red tL) (hiMaxR tL)
      · let tM : Fin (k - 1) := ⟨iM.val - 1, by have := iM.isLt; omega⟩
        have hEq : halfGap S_red tM = halfGap S' iM := by
          have := hGapMid tM (by simp [tM]; omega) (by simp [tM]; have := iM.isLt; omega)
          rwa [show (⟨tM.val + 1, by have := iM.isLt; omega⟩ : Fin k) = iM from Fin.ext (by simp [tM]; omega)] at this
        rw [← hEq]; exact hiMaxR tM
  -- Helper identities for `melzakG ψ ϑ` and `melzakG ψ (-ϑ)`:
  have hGβ : melzakG ψ ϑ = dist (unitPt ϑ) (rhoTri ψ : ℂ) + β := melzakG_eq_norm ψ ϑ
  have hGα : melzakG ψ (-ϑ) = dist (unitPt ϑ) (rhoTri ψ : ℂ) + α := by
    rw [melzakG_eq_norm]
    have hEven : dist (unitPt (-ϑ)) (rhoTri ψ : ℂ) = dist (unitPt ϑ) (rhoTri ψ : ℂ) := by
      rw [Complex.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      congr 1; ring
    rw [hEven]; dsimp only [α]; ring
  have hBarβ : melzakB ψ ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) + β := by
    rw [← hGβ]; exact melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
  have hBarα : melzakB ψ ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) + α := by
    rw [← hGα]; exact melzakB_le_melzakG hψ_pos hψ_le (by linarith) (by linarith)
  have hDistGe : rhoTri ψ - 1 ≤ dist (unitPt ϑ) (rhoTri ψ : ℂ) := by
    rw [Complex.dist_eq, norm_sub_rev]
    have h1 := norm_sub_norm_le (rhoTri ψ : ℂ) (unitPt ϑ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [rhoTri_ge_one (le_of_lt hψ_pos) hψ_le]), norm_unitPt] at h1
    linarith
  set σ : ℝ := (T.length - gapSumOmit Fmaster S iMax) - (T_red.length - gapSumOmit Fmaster S_red iMax_red)
  have hσEq : σ = dist (unitPt ϑ) (rhoTri ψ : ℂ) - (gapSumOmit Fmaster S' iM - gapSumOmit Fmaster S_red iMax_red) := by
    dsimp only [σ]; rw [hLenEq, ← hGapShift]; ring
  refine ⟨S_red, T_red, iMax_red, hFullR, hPlanarR, hiMaxR, hMaxMono, ?_⟩
  -- Helper: if `ψ < 1/2` and `1/2 ≤ secondGapVal S`, then `1/2 ≤ secondGapVal S_red`!
  have h2ndPres : ψ < 1 / 2 → (1 / 2 : ℝ) ≤ secondGapVal (by omega) S →
      (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red := by
    intro hSmall h2ge
    obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S' hiMax'
    rw [h2ndEq'] at hj2Eq
    have hj2_ne0 : j2.val ≠ 0 := fun h0 => by
      have : j2 = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hS'0] at hj2Eq; linarith
    let mapJ (j : Fin k) : Fin (k - 1) :=
      if j.val = 1 then t0
      else if j.val = k - 1 then tL
      else ⟨j.val - 1, by have := j.isLt; omega⟩
    have hMapGe : ∀ j : Fin k, j.val ≠ 0 → halfGap S' j ≤ halfGap S_red (mapJ j) := by
      intro j hj0; dsimp only [mapJ]; split_ifs with h1 hL
      · have : j = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; linarith [hGap0]
      · have : j = ⟨k - 1, by omega⟩ := Fin.ext hL; rw [this]; linarith [hGapLast]
      · have hj := j.isLt
        have hm := hGapMid ⟨j.val - 1, by omega⟩ (by simp; omega) (by simp; omega)
        have hEq : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
        rw [hEq] at hm; linarith
    have hMapNe : mapJ iM ≠ mapJ j2 := by
      intro hEq; apply hj2Ne; apply Fin.ext
      have hV := congrArg Fin.val hEq
      dsimp only [mapJ] at hV
      have hi1 := iM.isLt; have hj1 := j2.isLt
      split_ifs at hV with h1 h2 h3 h2 h3 h4 h4 <;> simp [t0, tL] at hV <;> omega
    have hGeM : (1 / 2 : ℝ) ≤ halfGap S_red (mapJ iM) :=
      le_trans h2ge (le_trans (hj2Eq ▸ hiMax' j2) (hMapGe iM hiM_ne0))
    have hGe2 : (1 / 2 : ℝ) ≤ halfGap S_red (mapJ j2) :=
      le_trans h2ge (by rw [← hj2Eq]; exact hMapGe j2 hj2_ne0)
    by_cases hA : mapJ iM = iMax_red
    · have hB : mapJ j2 ≠ iMax_red := fun h => hMapNe (hA.trans h.symm)
      exact le_trans hGe2 ((secondGapVal_spec (by omega) S_red hiMaxR).1 (mapJ j2) hB)
    · exact le_trans hGeM ((secondGapVal_spec (by omega) S_red hiMaxR).1 (mapJ iM) hA)
  have hDispatchI_III := fun (ϑt Δk : ℝ) =>
    dispatch_I_III hk4 S i S_red ϑ σ ϑt Δk hψ_pos hψ_le hϑ1 hϑ2 hGap0 hGapLast hGapMid h2ndPres
  -- Now split into Case I (`iM = 1 ∨ iM = k - 1`) vs Case II & III (`1 < iM < k - 1`)!
  by_cases hCaseI : iM.val = 1 ∨ iM.val = k - 1
  · exact one_step_caseI_branch hk4 S i iMax S_red iMax_red hiMaxR ϑ σ
      hψ_pos hψ_le (hiM_adj hCaseI) hϑ1 hϑ2 hGap0 hGapLast hGapMid
      hiMax' hS'0 h2ndEq' hMidSum hSumAllR hSumAllS' hGβ hGα hσEq h2ndPres hCaseI
  · -- **CASES II & III (`1 < iM.val < k - 1`):**
    push Not at hCaseI
    have hiM_gt1 : 1 < iM.val := by omega
    have hiM_ltL : iM.val < k - 1 := by have := iM.isLt; omega
    let tM : Fin (k - 1) := ⟨iM.val - 1, by omega⟩
    have htM_mem : tM ∈ sMid := Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tM, tL] at this; omega,
      Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [tM, t0] at this; omega, Finset.mem_univ _⟩⟩
    have htM_gap : halfGap S_red tM = halfGap S' iM := by
      have := hGapMid tM (by simp [tM]; omega) (by simp [tM]; omega)
      rwa [show (⟨tM.val + 1, by omega⟩ : Fin k) = iM from Fin.ext (by simp [tM]; omega)] at this
    have hiM_memS' : iM ∈ sMidS' :=
      Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩⟩⟩
    have hMidErase : (∑ t ∈ sMid.erase tM, Fmaster (halfGap S_red t)) =
        ∑ j ∈ sMidS'.erase iM, Fmaster (halfGap S' j) := by
      have h1 := Finset.sum_erase_add sMid (fun t => Fmaster (halfGap S_red t)) htM_mem
      have h2 := Finset.sum_erase_add sMidS' (fun j => Fmaster (halfGap S' j)) hiM_memS'
      rw [htM_gap] at h1; linarith [hMidSum]
    have hGapS'_val : gapSumOmit Fmaster S' iM =
        Fmaster ψ + Fmaster (halfGap S' ⟨1, by omega⟩) + Fmaster (halfGap S' ⟨k - 1, by omega⟩) +
        ∑ j ∈ sMidS'.erase iM, Fmaster (halfGap S' j) := by
      unfold gapSumOmit
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => Fmaster (halfGap S' j)) (Finset.mem_univ iM)
      have h2 := Finset.sum_erase_add sMidS' (fun j => Fmaster (halfGap S' j)) hiM_memS'
      rw [hSumAllS'] at h1; linarith
    have hR_le2nd : halfGap S' ⟨1, by omega⟩ ≤ secondGapVal (by omega) S := by
      rw [← h2ndEq']; exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨1, by omega⟩
        (fun h => hCaseI.1 (by have hv : (1 : ℕ) = iM.val := congrArg Fin.val h; exact hv.symm))
    have hL_le2nd : halfGap S' ⟨k - 1, by omega⟩ ≤ secondGapVal (by omega) S := by
      rw [← h2ndEq']; exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨k - 1, by omega⟩
        (fun h => hCaseI.2 (by have hv : k - 1 = iM.val := congrArg Fin.val h; exact hv.symm))
    have hMidLe2nd : ∀ t : Fin (k - 1), t ≠ t0 → t ≠ tL → t ≠ tM → halfGap S_red t ≤ secondGapVal (by omega) S := by
      intro t ht0 htL htM
      have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
      have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
      rw [hGapMid t h1 h2, ← h2ndEq']
      exact (secondGapVal_spec (by omega) S' hiMax').1 ⟨t.val + 1, by omega⟩
        (fun h => htM (Fin.ext (by have hv : t.val + 1 = iM.val := congrArg Fin.val h; dsimp only [tM]; omega)))
    by_cases hCaseII : max (halfGap S_red t0) (halfGap S_red tL) ≤ halfGap S' iM
    · -- **CASE II (`tM` stays largest in `S_red`!):**
      have hMaxTM : IsMaxGapIdx S_red tM := by
        intro t; rw [htM_gap]
        by_cases ht0 : t = t0
        · rw [ht0]; exact le_trans (le_max_left _ _) hCaseII
        · by_cases htL : t = tL
          · rw [htL]; exact le_trans (le_max_right _ _) hCaseII
          · have h1 : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
            have h2 : t.val < k - 2 := by have := t.isLt; have : t.val ≠ k - 2 := fun h => htL (Fin.ext h); omega
            rw [hGapMid t h1 h2]; exact hiMax' _
      have hGapR : gapSumOmit Fmaster S_red iMax_red =
          Fmaster (halfGap S_red t0) + Fmaster (halfGap S_red tL) +
          ∑ t ∈ sMid.erase tM, Fmaster (halfGap S_red t) := by
        rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hMaxTM]
        unfold gapSumOmit
        have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ tM)
        have h2 := Finset.sum_erase_add sMid (fun t => Fmaster (halfGap S_red t)) htM_mem
        rw [hSumAllR] at h1; linarith
      have hA1_0 : β ≤ Fmaster (halfGap S_red t0) - Fmaster (halfGap S' ⟨1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨1, by omega⟩) (y := halfGap S_red t0) (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0']); linarith [hGap0']
      have hA1_L : α ≤ Fmaster (halfGap S_red tL) - Fmaster (halfGap S' ⟨k - 1, by omega⟩) := by
        have := Fmaster_diff_ge (x := halfGap S' ⟨k - 1, by omega⟩) (y := halfGap S_red tL) (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast']); linarith [hGapLast']
      have hσCaseII : rhoTri ψ - 1 + ψ - Fmaster ψ ≤ σ := by
        rw [hσEq, hGapS'_val, hGapR, hMidErase]; linarith
      by_cases hSmall : ψ < 1 / 2
      · have hLin := caseII_linear_surplus_pi3 hψ_pos (by linarith [pi_gt_31415926])
        have hσPos : 0 < σ := by linarith
        refine ⟨hσPos, Or.inr (Or.inr ⟨ψ, hψ_pos, hSmall,
          (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).1,
          h2ndPres hSmall, ?_⟩)⟩
        intro _
        obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hMaxTM
        set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
        have hΔle : Δ ≤ ψ := by
          apply max_le (le_of_lt hψ_pos)
          by_cases hj0 : j2 = t0
          · subst hj0; linarith [hGap0]
          · by_cases hjL : j2 = tL
            · subst hjL; linarith [hGapLast]
            · linarith [hMidLe2nd j2 hj0 hjL hj2Ne]
        refine ⟨Δ, 0, le_max_left _ _, le_rfl, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)],
          fun h => absurd h (lt_irrefl _), ?_⟩
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, add_zero]; linarith
      · -- `ψ ≥ 1/2` in Case II: `σ ≥ 0.55 * 0.50 = 0.275 > 0.04336` (on `[1/2, π/3]`) or `> 0.337` (on `(π/3, π/2]`)!
        push Not at hSmall
        have hBig : (4335 / 100000 : ℝ) < σ := by
          by_cases hpi3 : ψ ≤ Real.pi / 3
          · linarith [caseII_linear_surplus_pi3 hψ_pos hpi3]
          · push Not at hpi3; linarith [caseII_large_surplus_pi3_pi2 (le_of_lt hpi3) hψ_le]
        exact ⟨by linarith, Or.inl hBig⟩
    · -- **CASE III (`max (halfGap S_red t0) (halfGap S_red tL) > halfGap S' iM`):**
      push Not at hCaseII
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
      have hSum4 : ψ + halfGap S' ⟨1, by omega⟩ + halfGap S' ⟨k - 1, by omega⟩ + halfGap S' iM ≤ Real.pi := by
        have hSub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k - 1, by omega⟩, iM} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hS := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => le_of_lt (halfGap_pos S' j))
        have hne0M : (⟨0, by omega⟩ : Fin k) ≠ iM := fun h => hiM_ne0 (congrArg Fin.val h).symm
        have hne1M : (⟨1, by omega⟩ : Fin k) ≠ iM := fun h => hCaseI.1 (congrArg Fin.val h).symm
        have hneLM : (⟨k - 1, by omega⟩ : Fin k) ≠ iM := fun h => hCaseI.2 (congrArg Fin.val h).symm
        rw [sum_halfGap_eq_pi S', Finset.sum_insert (by simp [h01Ne, h0LNe, hne0M]),
            Finset.sum_insert (by simp [h1LNe, hne1M]), Finset.sum_pair hneLM, hS'0] at hS
        linarith
      rcases hMax0L with hM0 | hML
      · -- `t0` is largest in `S_red`:
        have hGapR : gapSumOmit Fmaster S_red iMax_red =
            Fmaster (halfGap S_red tL) + Fmaster (halfGap S' iM) +
            ∑ t ∈ sMid.erase tM, Fmaster (halfGap S_red t) := by
          rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hM0]
          unfold gapSumOmit
          have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ t0)
          have h2 := Finset.sum_erase_add sMid (fun t => Fmaster (halfGap S_red t)) htM_mem
          rw [hSumAllR] at h1; rw [htM_gap] at h2; linarith
        set Δk : ℝ := halfGap S' iM - halfGap S' ⟨1, by omega⟩
        have hΔk0 : 0 ≤ Δk := sub_nonneg.2 (hiMax' ⟨1, by omega⟩)
        have hΔk3 : Real.pi / 3 < ψ → 3 * ψ - Real.pi < Δk := fun _ => by
          have hMge : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          have hLpos := halfGap_pos S' ⟨k - 1, by omega⟩
          dsimp only [Δk]; linarith
        have hA1_M : Δk ≤ Fmaster (halfGap S' iM) - Fmaster (halfGap S' ⟨1, by omega⟩) :=
          Fmaster_diff_ge (le_of_lt (halfGap_pos S' _)) (hiMax' ⟨1, by omega⟩)
        have hA1_L : α ≤ Fmaster (halfGap S_red tL) - Fmaster (halfGap S' ⟨k - 1, by omega⟩) := by
          have := Fmaster_diff_ge (x := halfGap S' ⟨k - 1, by omega⟩) (y := halfGap S_red tL) (le_of_lt (halfGap_pos S' _)) (by linarith [hGapLast']); linarith [hGapLast']
        have hσGe : melzakG ψ (-ϑ) - Fmaster ψ + Δk ≤ σ := by
          rw [hσEq, hGapS'_val, hGapR, hMidErase, hGα]; linarith
        have hMaxGe : 2 * ψ - (ψ - -ϑ) / 2 - Δk ≤ maxGapVal S_red := by
          rw [maxGapVal_eq_of_isMax S_red hM0, hGap0']
          have hMge : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          dsimp only [Δk, β]; linarith
        refine hDispatchI_III (-ϑ) Δk (Or.inr rfl) hΔk0 hΔk3 hσGe hMaxGe ?_
        intro hSmall h2ndGe
        obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hM0
        by_cases hj2M : j2 = tM
        · -- Subcase IIIa (`secondGapVal S_red = halfGap S' iM`): `Δ ≤ Δk`, linear!
          subst hj2M
          set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
          have hΔle : Δ ≤ Δk := max_le hΔk0 (by dsimp only [Δk]; linarith [htM_gap])
          refine ⟨Δ, 0, le_max_left _ _, le_rfl, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], fun h => absurd h (lt_irrefl _), ?_⟩
          have hB := melzakB_le_melzakG hψ_pos hψ_le (by linarith : -ψ ≤ -ϑ) (by linarith : -ϑ ≤ ψ)
          have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos (by linarith [pi_gt_31415926])
          simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, add_zero]; linarith
        · by_cases hj2L : j2 = tL
          · -- Subcase IIIb (`secondGapVal S_red = halfGap S_red tL = ψ_L + α`): quadratic!
            subst hj2L
            set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
            refine ⟨0, Δ, le_rfl, le_max_left _ _, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
            · intro _
              have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := by linarith
              have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := le_trans hLge (hM0 tL)
              exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
            · have hΔle : Δ ≤ α := max_le (le_of_lt hα_pos) (by linarith [hGapLast'])
              have hSq : Δ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hΔle 2
              have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) (by linarith : -ψ < -ϑ) (by linarith : -ϑ < ψ)
              have hEqα : (ψ - -ϑ) / 2 = α := by dsimp only [α]; ring
              rw [hEqα] at hQ
              have hdiv : (1 / 4 : ℝ) * Δ ^ 2 / ψ ≤ (1 / 4 : ℝ) * α ^ 2 / ψ :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
              linarith
          · have hle := hMidLe2nd j2 hj2Ne hj2L hj2M
            refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
            have hB := melzakB_le_melzakG hψ_pos hψ_le (by linarith : -ψ ≤ -ϑ) (by linarith : -ϑ ≤ ψ)
            have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos (by linarith [pi_gt_31415926])
            simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith
      · -- Symmetric `tL` is largest in `S_red`:
        have hGapR : gapSumOmit Fmaster S_red iMax_red =
            Fmaster (halfGap S_red t0) + Fmaster (halfGap S' iM) +
            ∑ t ∈ sMid.erase tM, Fmaster (halfGap S_red t) := by
          rw [gapSumOmit_eq_of_isMax Fmaster S_red hiMaxR hML]
          unfold gapSumOmit
          have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (k - 1))) (fun t => Fmaster (halfGap S_red t)) (Finset.mem_univ tL)
          have h2 := Finset.sum_erase_add sMid (fun t => Fmaster (halfGap S_red t)) htM_mem
          rw [hSumAllR] at h1; rw [htM_gap] at h2; linarith
        set Δk : ℝ := halfGap S' iM - halfGap S' ⟨k - 1, by omega⟩
        have hΔk0 : 0 ≤ Δk := sub_nonneg.2 (hiMax' ⟨k - 1, by omega⟩)
        have hΔk3 : Real.pi / 3 < ψ → 3 * ψ - Real.pi < Δk := fun _ => by
          have hMge : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          have hRpos := halfGap_pos S' ⟨1, by omega⟩
          dsimp only [Δk]; linarith
        have hA1_M : Δk ≤ Fmaster (halfGap S' iM) - Fmaster (halfGap S' ⟨k - 1, by omega⟩) :=
          Fmaster_diff_ge (le_of_lt (halfGap_pos S' _)) (hiMax' ⟨k - 1, by omega⟩)
        have hA1_0 : β ≤ Fmaster (halfGap S_red t0) - Fmaster (halfGap S' ⟨1, by omega⟩) := by
          have := Fmaster_diff_ge (x := halfGap S' ⟨1, by omega⟩) (y := halfGap S_red t0) (le_of_lt (halfGap_pos S' _)) (by linarith [hGap0']); linarith [hGap0']
        have hσGe : melzakG ψ ϑ - Fmaster ψ + Δk ≤ σ := by
          rw [hσEq, hGapS'_val, hGapR, hMidErase, hGβ]; linarith
        have hMaxGe : 2 * ψ - (ψ - ϑ) / 2 - Δk ≤ maxGapVal S_red := by
          rw [maxGapVal_eq_of_isMax S_red hML, hGapLast']
          have hMge : ψ ≤ halfGap S' iM := by rw [← hS'0]; exact hiMax' ⟨0, by omega⟩
          dsimp only [Δk, α]; linarith
        refine hDispatchI_III ϑ Δk (Or.inl rfl) hΔk0 hΔk3 hσGe hMaxGe ?_
        intro hSmall h2ndGe
        obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S_red hML
        by_cases hj2M : j2 = tM
        · subst hj2M
          set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
          have hΔle : Δ ≤ Δk := max_le hΔk0 (by dsimp only [Δk]; linarith [htM_gap])
          refine ⟨Δ, 0, le_max_left _ _, le_rfl, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], fun h => absurd h (lt_irrefl _), ?_⟩
          have hB := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
          have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos (by linarith [pi_gt_31415926])
          simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, add_zero]; linarith
        · by_cases hj20 : j2 = t0
          · subst hj20
            set Δ := max 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)
            refine ⟨0, Δ, le_rfl, le_max_left _ _, by linarith [le_max_right 0 (secondGapVal (by omega) S_red - secondGapVal (by omega) S)], ?_, ?_⟩
            · intro _
              have h0ge : (1 / 2 : ℝ) ≤ halfGap S_red t0 := by linarith
              have hLge : (1 / 2 : ℝ) ≤ halfGap S_red tL := le_trans h0ge (hML t0)
              exact (largeGapSum_contraction_step hk4 S i S_red ϑ hSmall hϑ1 hϑ2 hGap0 hGapLast hGapMid).2 h0ge hLge
            · have hΔle : Δ ≤ β := max_le (le_of_lt hβ_pos) (by linarith [hGap0'])
              have hSq : Δ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hΔle 2
              have hQ := small_cherry_quad hψ_pos (le_of_lt hSmall) hϑ1 hϑ2
              have hdiv : (1 / 4 : ℝ) * Δ ^ 2 / ψ ≤ (1 / 4 : ℝ) * β ^ 2 / ψ :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ_pos)
              linarith
          · have hle := hMidLe2nd j2 hj20 hj2Ne hj2M
            refine ⟨0, 0, le_rfl, le_rfl, by linarith, fun h => absurd h (lt_irrefl _), ?_⟩
            have hB := melzakB_le_melzakG hψ_pos hψ_le (le_of_lt hϑ1) (le_of_lt hϑ2)
            have hA3 := Fmaster_admissible.2.2.2.2.1 ψ hψ_pos (by linarith [pi_gt_31415926])
            simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; linarith

/-! ### Section 5: Folded Cauchy–Schwarz Induction & Theorem 8.1 Proof -/

/-- Folded Cauchy–Schwarz induction on `n = k - 3`: every full planar circle Steiner tree on
    `n + 3` terminals EITHER already beats `0.0780` OR admits an extreme 3-terminal base `(ψ̃₂ > 1.46)`
    with accumulated linear+quadratic Step-4 budget! -/
private lemma iterated_surplus_induction : ∀ (n : ℕ) (S : CircleTerminals (n + 3))
    (T : CircleSteinerTree S), T.IsFull → T.IsPlanar →
    ∀ (iMax : Fin (n + 3)), IsMaxGapIdx S iMax →
    (780 / 10000 : ℝ) < T.length - gapSumOmit Fmaster S iMax ∨
    (∃ (ψ₂_fin ψ₃_fin σ_base x Dlin Dquad Bquad : ℝ),
      146 / 100 < ψ₂_fin ∧ ψ₂_fin + ψ₃_fin < Real.pi ∧
      maxGapVal S ≤ ψ₃_fin ∧
      (34983 / 1000000 : ℝ) < σ_base ∧
      (34983 / 1000000 : ℝ) + (3776 / 10000 : ℝ) * (Real.pi / 2 - ψ₂_fin) ≤ σ_base ∧
      0 < x ∧ 0 ≤ Dlin ∧ 0 ≤ Dquad ∧ 0 ≤ Bquad ∧
      (0 < Dquad → 0 < Bquad) ∧
      ψ₂_fin - x ≤ Dlin + Dquad ∧
      ((1 / 2 : ℝ) ≤ secondGapVal (by omega) S → x = secondGapVal (by omega) S ∧ Bquad ≤ Real.pi - largeGapSum S) ∧
      (secondGapVal (by omega) S < 1 / 2 → x < 1 / 2 ∧ Bquad ≤ Real.pi) ∧
      σ_base + (55 / 100 : ℝ) * Dlin + (if Dquad = 0 then 0 else (1 / 4 : ℝ) * Dquad ^ 2 / Bquad) ≤
        T.length - gapSumOmit Fmaster S iMax)
  | 0, S, T, hFull, _, iMax, hiMax => by
    obtain ⟨ψ₁, ψ₂, ϑ, h10, h12, hSumLe, hSumGt, hϑ0, hϑ1, hAllLe, ⟨j2, hj2Ne, hj2Eq⟩, hBase⟩ :=
      full_k3_exit_bound S T hFull iMax hiMax
    have h2ndEq : secondGapVal (by omega) S = ψ₂ := by
      obtain ⟨hLe, j, hjNe, hjEq⟩ := secondGapVal_spec (by omega) S hiMax
      exact le_antisymm (hjEq ▸ hAllLe j hjNe) (hj2Eq ▸ hLe j2 hj2Ne)
    by_cases hNonExt : ψ₂ ≤ 146 / 100
    · left; exact lt_of_lt_of_le (sigma_base_nonextreme h10 h12 hSumLe hSumGt hNonExt hϑ0 hϑ1) hBase
    · push Not at hNonExt
      right
      set ψ₃ := maxGapVal S
      have hSum3 : ψ₂ + ψ₃ < Real.pi := by
        have hM := maxGapVal_eq_of_isMax S hiMax
        -- `ψ₁ + ψ₂ + ψ₃ = π` (actually `ψ₁ > 0` and `ψ₁, ψ₂, ψ₃` are the 3 distinct gaps of `S`!):
        have hExists3 : ∃ j1 : Fin 3, j1 ≠ j2 ∧ j1 ≠ iMax := by
          have hcard : ((Finset.univ : Finset (Fin 3)) \ {j2, iMax}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hj2Ne]
          obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by omega : 0 < ((Finset.univ : Finset (Fin 3)) \ {j2, iMax}).card)
          have := (Finset.mem_sdiff.1 hj1).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact ⟨j1, this.1, this.2⟩
        obtain ⟨j1, hj12, hj1M⟩ := hExists3
        have hSub3 : ({j1, j2, iMax} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
        have hle3 := Finset.sum_le_sum_of_subset_of_nonneg hSub3 (fun j _ _ => le_of_lt (halfGap_pos S j))
        rw [sum_halfGap_eq_pi S, Finset.sum_insert (by simp [hj12, hj1M]), Finset.sum_pair hj2Ne] at hle3
        have hj1Pos := halfGap_pos S j1
        dsimp only [ψ₃]; linarith
      have h2geHalf : (1 / 2 : ℝ) ≤ secondGapVal (by omega) S := by linarith
      refine ⟨ψ₂, ψ₃, T.length - gapSumOmit Fmaster S iMax, ψ₂, 0, 0, 0,
        hNonExt, hSum3, le_rfl,
        lt_of_lt_of_le (sigma_base_floor h10 h12 hSumLe hSumGt hϑ0 hϑ1) hBase,
        le_trans (sigma_base_linear h10 h12 hSumLe (le_of_lt hNonExt) hϑ0 hϑ1) hBase,
        by linarith, le_rfl, le_rfl, le_rfl, fun h => absurd h (lt_irrefl _), by linarith,
        fun _ => ⟨h2ndEq.symm, by linarith [largeGapSum_le_pi S]⟩,
        fun h => absurd h (not_lt.2 h2geHalf), by simp⟩
  | n + 1, S, T, hFull, hPlanar, iMax, hiMax => by
    obtain ⟨S_red, T_red, iMax_red, hFullR, hPlanarR, hiMaxR, hMaxMono, hσPos, hCases⟩ :=
      one_step_cherry_accounting (by omega) S T hFull hPlanar iMax hiMax
    set σ := (T.length - gapSumOmit Fmaster S iMax) - (T_red.length - gapSumOmit Fmaster S_red iMax_red)
    -- Apply IH to `(S_red, T_red)` (note `n + 1 + 3 - 1 = n + 3` definitionally!):
    rcases iterated_surplus_induction n S_red T_red hFullR hPlanarR iMax_red hiMaxR with hEarly | hIH
    · left; linarith
    · obtain ⟨ψ₂_fin, ψ₃_fin, σ_base, xR, DlinR, DquadR, BquadR,
        hψ2Gt, hSumFin, hMaxFin, hBaseFl, hBaseLin, hxRpos, hDlin0, hDquad0, hBquad0, hQpos,
        hTele, hRegA, hRegB, hSurpR⟩ := hIH
      have hTotEq : T.length - gapSumOmit Fmaster S iMax = σ + (T_red.length - gapSumOmit Fmaster S_red iMax_red) := by
        dsimp only [σ]; ring
      have hσBase_le : σ_base ≤ T_red.length - gapSumOmit Fmaster S_red iMax_red := by
        have hq_nn : 0 ≤ (if DquadR = 0 then 0 else (1 / 4 : ℝ) * DquadR ^ 2 / BquadR) := by
          split_ifs with h0
          · exact le_rfl
          · exact div_nonneg (by positivity) (le_of_lt (hQpos (lt_of_le_of_ne hDquad0 (Ne.symm h0))))
        linarith
      rcases hCases with hBigσ | hStep3 | hStep4
      · -- Instant closure (`σ > 0.04336`, `+ σ_base > 0.07834 > 0.0780`)!
        left; linarith
      · -- Step 3 large cherry (`0.98 < ψ ≤ 1.065`):
        obtain ⟨ψ, ϑt, Δk, hψlo, hψhi, hϑ1, hϑ2, hΔk0, hΔk3, hσGe, hMaxGe⟩ := hStep3
        left
        have hCl := step3_regime_closure hψlo hψhi hϑ1 hϑ2 hΔk0 hΔk3 hσGe
          (le_trans hMaxGe hMaxFin) hSumFin hBaseFl hBaseLin
        linarith
      · -- Step 4 small cherry (`ψ < 1/2`):
        obtain ⟨ψ, hψ0, hψHalf, hLmono, h2ndPres, hStep4Acc⟩ := hStep4
        have h2ndPos : 0 < secondGapVal (by omega) S := by
          obtain ⟨_, j2, _, hj2Eq⟩ := secondGapVal_spec (by omega) S hiMax
          rw [← hj2Eq]; exact halfGap_pos S j2
        by_cases hRgeHalf : (1 / 2 : ℝ) ≤ secondGapVal (by omega) S_red
        · -- `S_red` is in Regime (a)! Merge `(Δ₁, Δ₂, ψ)` with `(DlinR, DquadR, BquadR)` via Titu's lemma!
          obtain ⟨hxR, hBR⟩ := hRegA hRgeHalf
          obtain ⟨Δ₁, Δ₂, hΔ1_0, hΔ2_0, hΔsum, hΔ2L, hΔcost⟩ := hStep4Acc hRgeHalf
          right
          set Dlin' := Δ₁ + DlinR
          set Dquad' := Δ₂ + DquadR
          set Bquad' := (if 0 < Δ₂ then ψ else 0) + BquadR
          have hBquad'_le : Bquad' ≤ Real.pi - largeGapSum S := by
            dsimp only [Bquad']; split_ifs with h2pos
            · linarith [hΔ2L h2pos]
            · linarith
          have hQpos' : 0 < Dquad' → 0 < Bquad' := by
            intro hpos; dsimp only [Bquad', Dquad'] at hpos ⊢
            split_ifs with h2pos
            · linarith
            · have h2eq : Δ₂ = 0 := le_antisymm (le_of_not_gt h2pos) hΔ2_0
              have : 0 < DquadR := by linarith
              linarith [hQpos this]
          have hQuadMerge : (if Dquad' = 0 then 0 else (1 / 4 : ℝ) * Dquad' ^ 2 / Bquad') ≤
              (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ + (if DquadR = 0 then 0 else (1 / 4 : ℝ) * DquadR ^ 2 / BquadR) := by
            by_cases hD2 : Δ₂ = 0
            · have hNotPos : ¬(0 < Δ₂) := by linarith
              have hEqD : Dquad' = DquadR := by dsimp only [Dquad']; linarith
              have hEqB : Bquad' = BquadR := by dsimp only [Bquad']; simp [hNotPos]
              rw [hEqD, hEqB, hD2]; simp
            · have h2pos : 0 < Δ₂ := lt_of_le_of_ne hΔ2_0 (Ne.symm hD2)
              have hD'ne : Dquad' ≠ 0 := ne_of_gt (by dsimp only [Dquad']; linarith)
              rw [ite_eq_right (fun h => absurd h hD'ne)]
              by_cases hDR : DquadR = 0
              · rw [ite_eq_left hDR, add_zero]
                have hEqD : Dquad' = Δ₂ := by dsimp only [Dquad']; linarith
                have hBle : ψ ≤ Bquad' := by dsimp only [Bquad']; simp [h2pos]; linarith
                rw [hEqD]
                exact div_le_div_of_nonneg_left (by positivity) hψ0 hBle
              · rw [ite_eq_right (fun h => absurd h hDR)]
                have hDRpos : 0 < DquadR := lt_of_le_of_ne hDquad0 (Ne.symm hDR)
                have hBRpos : 0 < BquadR := hQpos hDRpos
                have hBeq : Bquad' = ψ + BquadR := by dsimp only [Bquad']; simp [h2pos]
                rw [hBeq]
                have hT := titu_quad_add hΔ2_0 hDquad0 hψ0 hBRpos
                have hEq1 : (1 / 4 : ℝ) * (Δ₂ + DquadR) ^ 2 / (ψ + BquadR) =
                    (1 / 4 : ℝ) * ((Δ₂ + DquadR) ^ 2 / (ψ + BquadR)) := by ring
                have hEq2 : (1 / 4 : ℝ) * Δ₂ ^ 2 / ψ + (1 / 4 : ℝ) * DquadR ^ 2 / BquadR =
                    (1 / 4 : ℝ) * (Δ₂ ^ 2 / ψ + DquadR ^ 2 / BquadR) := by ring
                dsimp only [Dquad']; rw [hEq1, hEq2]; linarith
          refine ⟨ψ₂_fin, ψ₃_fin, σ_base, secondGapVal (by omega) S, Dlin', Dquad', Bquad',
            hψ2Gt, hSumFin, le_trans hMaxMono hMaxFin, hBaseFl, hBaseLin,
            h2ndPos, add_nonneg hΔ1_0 hDlin0, add_nonneg hΔ2_0 hDquad0,
            add_nonneg (by split_ifs <;> linarith) hBquad0, hQpos',
            by dsimp only [Dlin', Dquad']; linarith,
            fun _ => ⟨rfl, hBquad'_le⟩,
            fun hlt => ⟨hlt, by linarith [largeGapSum_nonneg S]⟩,
            by dsimp only [Dlin']; linarith⟩
        · -- `S_red` is in Regime (b) (`secondGapVal S_red < 1/2`), and by `h2ndPres`, `secondGapVal S < 1/2` too!
          push Not at hRgeHalf
          obtain ⟨hxRlt, hBRpi⟩ := hRegB hRgeHalf
          have hSltHalf : secondGapVal (by omega) S < 1 / 2 :=
            lt_of_not_ge (fun h => not_lt.2 (h2ndPres h) hRgeHalf)
          right
          refine ⟨ψ₂_fin, ψ₃_fin, σ_base, xR, DlinR, DquadR, BquadR,
            hψ2Gt, hSumFin, le_trans hMaxMono hMaxFin, hBaseFl, hBaseLin,
            hxRpos, hDlin0, hDquad0, hBquad0, hQpos, hTele,
            fun hge => absurd hSltHalf (not_lt.2 hge),
            fun _ => ⟨hxRlt, hBRpi⟩, by linarith⟩

/-- **Theorem 8.1 (Quantitative Circle-Steiner Surplus — 100% Unconditional):**
    for every `κ ≥ 3`, every `S : CircleTerminals κ`, every planar embedded straight-line tree
    `T : CircleSteinerTree S` satisfying `T.IsFull` and `T.IsPlanar` (covering both full
    length-minimizing Euclidean Steiner trees and stationary `120°` trivalent configurations),
    and every maximum-gap index `iMax`,
    `(780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax`. -/
theorem thm_8_1_steiner_surplus_proof
    {κ : ℕ} (hκ : 3 ≤ κ) (S : CircleTerminals κ)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin κ) (hiMax : IsMaxGapIdx S iMax) :
    (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax := by
  -- Part A: Early cap-surplus exit whenever `∃ ℓ ≠ iMax, 0.964 ≤ halfGap S ℓ`!
  by_cases hPartA : ∃ ℓ : Fin κ, ℓ ≠ iMax ∧ (964 / 1000 : ℝ) ≤ halfGap S ℓ
  · obtain ⟨ℓ, hℓNe, hℓGe⟩ := hPartA
    have hMinT : T.IsMinimalPlanar :=
      ⟨hPlanar, hFull.1, fun t => by have h := hFull.2.1 t; omega, hFull.2.2⟩
    have hME := (thm_4_2_master_engine_proof Fmaster Fmaster_admissible S iMax hiMax).1 T hMinT
    have hDiff : (780 / 10000 : ℝ) < gapSumOmit Fmaster S iMax - gapSumOmit Phi064 S iMax := by
      unfold gapSumOmit
      rw [← Finset.sum_sub_distrib]
      have hTermNN : ∀ j ∈ (Finset.univ : Finset (Fin κ)).erase iMax,
          0 ≤ Fmaster (halfGap S j) - Phi064 (halfGap S j) := fun j _ => by
        unfold Phi064 phi064 phiMaster
        linarith [min_le_left (Fmaster (halfGap S j) / 2) (64 / 100 : ℝ)]
      have hSingle := Finset.single_le_sum hTermNN (Finset.mem_erase.2 ⟨hℓNe, Finset.mem_univ ℓ⟩)
      exact lt_of_lt_of_le (Fmaster_cap_surplus_ge_0964 hℓGe) hSingle
    linarith
  · -- Part B: All non-largest half-gaps are `< 0.964`!
    push Not at hPartA
    have hPhiLe : gapSumOmit Phi064 S iMax ≤ gapSumOmit Fmaster S iMax := by
      unfold gapSumOmit
      apply Finset.sum_le_sum; intro j _
      unfold Phi064 phi064 phiMaster
      linarith [min_le_left (Fmaster (halfGap S j) / 2) (64 / 100 : ℝ)]
    suffices hF : (780 / 10000 : ℝ) < T.length - gapSumOmit Fmaster S iMax by linarith
    -- Cast `κ` to `n + 3` (`n := κ - 3`) and apply `iterated_surplus_induction`!
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, κ = n + 3 := ⟨κ - 3, by omega⟩
    rcases iterated_surplus_induction n S T hFull hPlanar iMax hiMax with hDone | hStep4
    · exact hDone
    · obtain ⟨ψ₂_fin, _, σ_base, x, Dlin, Dquad, Bquad,
        hψ2Gt, _, _, hBaseFl, _, hxPos, hDlin0, hDquad0, hBquad0, hQpos,
        hTele, hRegA, hRegB, hSurp⟩ := hStep4
      -- Step 4(3) final Cauchy–Schwarz closure:
      have hClosure : ∀ A : ℝ, 0 < A → Bquad ≤ A → 146 / 100 - x ≤ (11 / 10 : ℝ) * A →
          (1 / 4 : ℝ) * (146 / 100 - x) ^ 2 / A ≤
            (55 / 100 : ℝ) * Dlin + (if Dquad = 0 then 0 else (1 / 4 : ℝ) * Dquad ^ 2 / Bquad) := by
        intro A hA0 hBA hSlope
        have hTotGt : 146 / 100 - x < Dlin + Dquad := by linarith
        by_cases hDqBig : 146 / 100 - x ≤ Dquad
        · have h146pos : 0 < 146 / 100 - x := by
            by_cases hs : (1 / 2 : ℝ) ≤ secondGapVal (by omega) S
            · have hx := (hRegA hs).1
              obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S hiMax
              have := hPartA j2 hj2Ne; linarith
            · linarith [(hRegB (lt_of_not_ge hs)).1]
          have hDqPos : 0 < Dquad := by linarith
          have hBpos : 0 < Bquad := hQpos hDqPos
          rw [ite_eq_right (fun h => absurd h (ne_of_gt hDqPos))]
          have h1 : (1 / 4 : ℝ) * (146 / 100 - x) ^ 2 / A ≤ (1 / 4 : ℝ) * Dquad ^ 2 / A :=
            div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 146 / 100 - x) hDqBig 2]) (le_of_lt hA0)
          have h2 : (1 / 4 : ℝ) * Dquad ^ 2 / A ≤ (1 / 4 : ℝ) * Dquad ^ 2 / Bquad :=
            div_le_div_of_nonneg_left (by positivity) hBpos hBA
          linarith
        · push Not at hDqBig
          have hDlGt : 146 / 100 - x - Dquad < Dlin := by linarith
          have hQuadGe : (1 / 4 : ℝ) * Dquad ^ 2 / A ≤
              (if Dquad = 0 then 0 else (1 / 4 : ℝ) * Dquad ^ 2 / Bquad) := by
            by_cases h0 : Dquad = 0
            · rw [h0]; simp
            · rw [ite_eq_right (fun h => absurd h h0)]
              exact div_le_div_of_nonneg_left (by positivity) (hQpos (lt_of_le_of_ne hDquad0 (Ne.symm h0))) hBA
          -- Convex quadratic `f(d) = 0.55(L - d) + 0.25 d² / A` on `[0, L]` has `f(d) - f(L) = (L - d)(0.55 - 0.25(L + d)/A) ≥ 0`
          -- since `L + d ≤ 2 L ≤ 2.2 A`!
          have hDiff : (55 / 100 : ℝ) * (146 / 100 - x - Dquad) + (1 / 4 : ℝ) * Dquad ^ 2 / A -
              (1 / 4 : ℝ) * (146 / 100 - x) ^ 2 / A =
              (146 / 100 - x - Dquad) * ((55 / 100 : ℝ) - (1 / 4 : ℝ) * ((146 / 100 - x) + Dquad) / A) := by
            field_simp [ne_of_gt hA0]; ring
          have hFac : 0 ≤ (55 / 100 : ℝ) - (1 / 4 : ℝ) * ((146 / 100 - x) + Dquad) / A := by
            rw [sub_nonneg, div_le_iff₀ hA0]; linarith
          have hProd : 0 ≤ (146 / 100 - x - Dquad) * ((55 / 100 : ℝ) - (1 / 4 : ℝ) * ((146 / 100 - x) + Dquad) / A) :=
            mul_nonneg (by linarith) hFac
          linarith
      by_cases hReg : (1 / 2 : ℝ) ≤ secondGapVal (by omega) S
      · -- Regime (a): `x = secondGapVal S ∈ [0.50, 0.964)`, `A := π - 2 x`!
        obtain ⟨hxEq, hBle⟩ := hRegA hReg
        obtain ⟨_, j2, hj2Ne, hj2Eq⟩ := secondGapVal_spec (by omega) S hiMax
        have hxLt : x < 964 / 1000 := by rw [hxEq, ← hj2Eq]; exact hPartA j2 hj2Ne
        have hxGe : 1 / 2 ≤ x := by rw [hxEq]; exact hReg
        have hApos : 0 < Real.pi - 2 * x := by linarith [pi_gt_31415926]
        have hBA : Bquad ≤ Real.pi - 2 * x := by
          have := two_mul_secondGapVal_le_largeGapSum (by omega) S hReg; linarith
        have hSlope : 146 / 100 - x ≤ (11 / 10 : ℝ) * (Real.pi - 2 * x) := by linarith [pi_gt_31415926]
        have hCl := hClosure (Real.pi - 2 * x) hApos hBA hSlope
        -- `(1.46 - x)² / (π - 2 x) ≥ (1.46 - 0.964)² / (π - 1.928) > 0.2026`!
        have hNum : (496 / 1000 : ℝ) ^ 2 * (Real.pi - 2 * x) ≤ (146 / 100 - x) ^ 2 * (Real.pi - 1928 / 1000) := by
          -- Factor `(1.46 - x)² (π - 1.928) - 0.496² (π - 2x) = (0.964 - x) * [(π - 1.928)(2.424 - x) - 2 * 0.496²] > 0`!
          have hId : (146 / 100 - x) ^ 2 * (Real.pi - 1928 / 1000) - (496 / 1000 : ℝ) ^ 2 * (Real.pi - 2 * x) =
              (964 / 1000 - x) * ((Real.pi - 1928 / 1000) * (1956 / 1000 - x) - 2 * (496 / 1000 : ℝ) ^ 2) := by ring
          have hPos : 0 < (Real.pi - 1928 / 1000) * (1956 / 1000 - x) - 2 * (496 / 1000 : ℝ) ^ 2 := by
            nlinarith [pi_gt_31415926]
          nlinarith
        have hFrac : (5067 / 100000 : ℝ) < (1 / 4 : ℝ) * (146 / 100 - x) ^ 2 / (Real.pi - 2 * x) := by
          rw [lt_div_iff₀ hApos]
          have h1 : (5067 / 100000 : ℝ) * (Real.pi - 1928 / 1000) < (1 / 4 : ℝ) * (496 / 1000 : ℝ) ^ 2 := by
            linarith [pi_lt_31415927]
          have hDen2 : 0 < Real.pi - 1928 / 1000 := by linarith [pi_gt_31415926]
          nlinarith
        linarith
      · -- Regime (b): `x < 1 / 2`, `A := π`!
        push Not at hReg
        obtain ⟨hxLt, hBpi⟩ := hRegB hReg
        have hSlope : 146 / 100 - x ≤ (11 / 10 : ℝ) * Real.pi := by linarith [pi_gt_31415926]
        have hCl := hClosure Real.pi Real.pi_pos hBpi hSlope
        have hFrac : (7333 / 100000 : ℝ) < (1 / 4 : ℝ) * (146 / 100 - x) ^ 2 / Real.pi := by
          rw [lt_div_iff₀ Real.pi_pos]
          have hsq : (96 / 100 : ℝ) ^ 2 < (146 / 100 - x) ^ 2 := by nlinarith
          nlinarith [pi_lt_31415927]
        linarith

end Lane2

end MPSHorseshoe
end