/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Pairing2Base

/-!
# Pairing 2 Region 4 — Subcase 4A (`V`-Tree Regime: `X_M ≤ h^*(S)`)

Proves 100% unconditionally Subcase 4A of Theorem 5.5 Part 2 (TeX lines 1765–1780):
for `0 ≤ α ≤ β`, `α < 0.26`, `β < 0.40`, `α > β/2`, `0 < Δ < 0.90`, `U.2 ∈ (0, Δ)`,
and `X_M ≤ h^*(S)`, we have `c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Elementary Algebraic Helpers for Subcase 4A -/

private lemma sqrt_one_add_ge_lin {t c : ℝ} (ht0 : 0 ≤ t) (hc0 : 0 ≤ c) (hc : c ^ 2 * t + 2 * c ≤ 1) :
    1 + c * t ≤ √(1 + t) := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  nlinarith only [hc, ht0]

private lemma sec_sub_one_ge_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 78 / 100) :
    (1 / 2 : ℝ) * x ^ 2 * (1 + (5 / 12 : ℝ) * x ^ 2) ≤ 1 / Real.cos x - 1 := by
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  rw [le_sub_iff_add_le, le_div_iff₀ hcx]
  have hc4 := cos_le_poly4 hx0
  have hpos : 0 ≤ (1 / 2 : ℝ) * x ^ 2 * (1 + (5 / 12 : ℝ) * x ^ 2) + 1 := by positivity
  have hprod : ((1 / 2 : ℝ) * x ^ 2 * (1 + (5 / 12 : ℝ) * x ^ 2) + 1) * (1 - x ^ 2 / 2 + x ^ 4 / 24) ≤ 1 := by
    have hid : 1 - ((1 / 2 : ℝ) * x ^ 2 * (1 + (5 / 12 : ℝ) * x ^ 2) + 1) * (1 - x ^ 2 / 2 + x ^ 4 / 24) =
        x ^ 6 * (1 / 12 - (5 / 576 : ℝ) * x ^ 2) := by ring
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx]
    have hfac : 0 ≤ 1 / 12 - (5 / 576 : ℝ) * x ^ 2 := by nlinarith only [hx2]
    have hx6 : 0 ≤ x ^ 6 := by positivity
    nlinarith only [hid, hfac, hx6]
  nlinarith only [hc4, hpos, hprod]

/-- Exact `E(θ, λ)` supporting-tangent lower bound via Cauchy–Schwarz (zero derivatives!). -/
private lemma E_tangent_lb {θ lam θ0 R : ℝ}
    (_hθ0 : 0 ≤ θ0) (_hlam : 0 ≤ lam) (hR_pos : 0 < R) (hR_sq : R ^ 2 = θ0 ^ 2 / 3 + 4 * lam ^ 2) :
    (√3 + 12 * lam ^ 2 / R - 6 * lam - (236 / 1000 : ℝ) * θ0 ^ 2) -
      (√3 - θ0 / R - (472 / 1000 : ℝ) * θ0) * θ ≤
    √3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam + (236 / 1000 : ℝ) * θ ^ 2 := by
  have hcs : (θ0 * θ + 12 * lam ^ 2) / R ≤ 3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) := by
    rw [div_le_iff₀ hR_pos]
    have hrad : 0 ≤ θ ^ 2 / 3 + 4 * lam ^ 2 := by positivity
    have hsq : (θ0 * θ + 12 * lam ^ 2) ^ 2 ≤ (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) * R) ^ 2 := by
      have hid : 9 * (θ ^ 2 / 3 + 4 * lam ^ 2) * (θ0 ^ 2 / 3 + 4 * lam ^ 2) - (θ0 * θ + 12 * lam ^ 2) ^ 2 =
          12 * lam ^ 2 * (θ - θ0) ^ 2 := by ring
      have h1 : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) * R) ^ 2 = 9 * (θ ^ 2 / 3 + 4 * lam ^ 2) * (θ0 ^ 2 / 3 + 4 * lam ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hrad, hR_sq]; ring
      rw [h1]; nlinarith only [hid, sq_nonneg (lam * (θ - θ0))]
    have hrhs_nn : 0 ≤ 3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) * R := by positivity
    nlinarith only [hsq, hrhs_nn]
  have hquad : (472 / 1000 : ℝ) * θ0 * θ - (236 / 1000 : ℝ) * θ0 ^ 2 ≤ (236 / 1000 : ℝ) * θ ^ 2 := by
    nlinarith only [sq_nonneg (θ - θ0)]
  have hrew : (θ0 * θ + 12 * lam ^ 2) / R = (θ0 / R) * θ + 12 * lam ^ 2 / R := by ring
  linarith

/-- Monotonicity of `λ ↦ 3 √(θ²/3 + 4 λ²) - 6 λ` (strictly decreasing on `λ ≥ 0`). -/
private lemma E_anti_lam {θ lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h12 : lam1 ≤ lam2) :
    3 * √(θ ^ 2 / 3 + 4 * lam2 ^ 2) - 6 * lam2 ≤ 3 * √(θ ^ 2 / 3 + 4 * lam1 ^ 2) - 6 * lam1 := by
  have hr1 : 0 ≤ θ ^ 2 / 3 + 4 * lam1 ^ 2 := by positivity
  have hr2 : 0 ≤ θ ^ 2 / 3 + 4 * lam2 ^ 2 := by positivity
  have h2 : 0 ≤ lam2 := le_trans h1 h12
  suffices h : √(θ ^ 2 / 3 + 4 * lam2 ^ 2) - √(θ ^ 2 / 3 + 4 * lam1 ^ 2) ≤ 2 * (lam2 - lam1) by linarith
  have hle : √(θ ^ 2 / 3 + 4 * lam2 ^ 2) ≤ √(θ ^ 2 / 3 + 4 * lam1 ^ 2) + 2 * (lam2 - lam1) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hr1]
    have hrt : 2 * lam1 ≤ √(θ ^ 2 / 3 + 4 * lam1 ^ 2) := by
      rw [Real.le_sqrt (by linarith) hr1]; nlinarith only [sq_nonneg θ]
    nlinarith only [hrt, h12]
  linarith

/-- Universal `PhiMY` lower bound in the `V`-tree regime `X_M ≤ h^*(S)`:
    for every `h ∈ [0, X_M]`, `S * √(1 + X_M + 4 X_M² / S²) ≤ √(4 h² + (1 + h) S²) + (X_M - h)`. -/
private lemma vtree_min_at_XM {h XM S : ℝ} (hh0 : 0 ≤ h) (hhM : h ≤ XM) (hS0 : 0 < S) (hS4 : S ≤ 4)
    (hVtree : XM ≤ S * √(1 - S ^ 2 / 16) / (2 * √3) - S ^ 2 / 8) :
    S * √(1 + XM + 4 * XM ^ 2 / S ^ 2) ≤ √(4 * h ^ 2 + (1 + h) * S ^ 2) + (XM - h) := by
  have hrad_eq : S * √(1 + XM + 4 * XM ^ 2 / S ^ 2) = √(4 * XM ^ 2 + (1 + XM) * S ^ 2) := by
    calc S * √(1 + XM + 4 * XM ^ 2 / S ^ 2)
        = √(S ^ 2) * √(1 + XM + 4 * XM ^ 2 / S ^ 2) := by rw [Real.sqrt_sq hS0.le]
      _ = √(S ^ 2 * (1 + XM + 4 * XM ^ 2 / S ^ 2)) := (Real.sqrt_mul (sq_nonneg S) _).symm
      _ = √(4 * XM ^ 2 + (1 + XM) * S ^ 2) := by congr 1; field_simp [ne_of_gt hS0]; ring
  rw [hrad_eq]
  let g : ℝ → ℝ := fun x => √(4 * x ^ 2 + (1 + x) * S ^ 2) + (XM - x)
  suffices hdec : g XM ≤ g h by dsimp [g] at hdec; linarith
  rcases eq_or_lt_of_le hhM with rfl | hlt
  · exact le_rfl
  have hpos_rad : ∀ x : ℝ, 0 ≤ x → 0 < 4 * x ^ 2 + (1 + x) * S ^ 2 := fun x hx => by positivity
  have hdiff : ∀ x ∈ Set.Icc h XM,
      HasDerivAt g ((8 * x + S ^ 2) / (2 * √(4 * x ^ 2 + (1 + x) * S ^ 2)) - 1) x := fun x hx => by
    have hp := hpos_rad x (le_trans hh0 hx.1)
    have hpoly : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + (1 + t) * S ^ 2) (8 * x + S ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x := by convert (hasDerivAt_pow 2 x).const_mul 4 using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => (1 + t) * S ^ 2) (S ^ 2) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).mul_const (S ^ 2)
      exact h1.add h2
    have hrt : HasDerivAt (fun t : ℝ => √(4 * t ^ 2 + (1 + t) * S ^ 2))
        ((8 * x + S ^ 2) / (2 * √(4 * x ^ 2 + (1 + x) * S ^ 2))) x := by
      convert hpoly.sqrt (ne_of_gt hp) using 1
    have hlin : HasDerivAt (fun t : ℝ => XM - t) (-1) x := by
      convert (hasDerivAt_const x XM).sub (hasDerivAt_id' x) using 1; ring
    convert hrt.add hlin using 1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
  have hc0 : 0 ≤ c := le_trans hh0 hc.1.le
  have hrt_pos : 0 < √(4 * c ^ 2 + (1 + c) * S ^ 2) := Real.sqrt_pos.mpr (hpos_rad c hc0)
  have hder : (8 * c + S ^ 2) / (2 * √(4 * c ^ 2 + (1 + c) * S ^ 2)) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by positivity)]
    have hsq : (8 * c + S ^ 2) ^ 2 ≤ (2 * √(4 * c ^ 2 + (1 + c) * S ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hpos_rad c hc0).le]
      have h1 : 4 * (4 * c ^ 2 + (1 + c) * S ^ 2) - (8 * c + S ^ 2) ^ 2 =
          4 * S ^ 2 * (1 - S ^ 2 / 16) - 48 * (c + S ^ 2 / 8) ^ 2 := by ring
      have hc_le : c + S ^ 2 / 8 ≤ S * √(1 - S ^ 2 / 16) / (2 * √3) := by linarith [hc.2]
      have hrt_nn : 0 ≤ 1 - S ^ 2 / 16 := by nlinarith only [hS0, hS4]
      have hc_nn : 0 ≤ c + S ^ 2 / 8 := by positivity
      have hsq_c : (c + S ^ 2 / 8) ^ 2 ≤ (S * √(1 - S ^ 2 / 16) / (2 * √3)) ^ 2 := by nlinarith only [hc_le, hc_nn]
      have hrhs_eq : 48 * (S * √(1 - S ^ 2 / 16) / (2 * √3)) ^ 2 = 4 * S ^ 2 * (1 - S ^ 2 / 16) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hrt_nn, Real.sq_sqrt (by norm_num)]
        field_simp; ring
      nlinarith only [h1, hsq_c, hrhs_eq]
    nlinarith only [hsq, hrt_pos]
  rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
  nlinarith only [hslope, hder, hlt]

/-! ### 2. Subcase 4A Main Theorem (`pairing2_region4_sub4A`) -/

/-- Subcase 4A(i)–(ii) polynomial bound via `f_{ct}(k)`. -/
private lemma sub4A_case_i_ii {γ0 k ξ0 S XM : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hΔ_lt : 2 * k * γ0 < 9 / 10)
    (hξ0 : 0 ≤ ξ0) (hξ_lt : ξ0 < 1 / 3)
    (hS_lo : 2 * k * γ0 * (1 - k ^ 2 * γ0 ^ 2 / 6) ≤ S) (hS_hi : S ≤ 2 * k * γ0)
    (hXM_lo : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2) ≤ XM)
    (hXM_hi : XM ≤ k * γ0 / √3)
    (hcase : (48 / 100 : ℝ) ≤ k ∨ ξ0 ≤ 1 / 4) :
    (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤ S * √(1 + XM + 4 * XM ^ 2 / S ^ 2) - 2 * k * γ0 := by
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hkg_sq_eq : k ^ 2 * γ0 ^ 2 = (k * γ0) ^ 2 := by ring
  have hXM0 : 0 ≤ XM := le_trans (by positivity) hXM_lo
  have hS_pos : 0 < S := by
    have hkg : k * γ0 < 45 / 100 := by linarith
    have h1 : 0 < 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hkg, hkg0]
    rw [hkg_sq_eq] at hS_lo
    nlinarith only [hS_lo, h1, hkg0]
  set t := XM + 4 * XM ^ 2 / S ^ 2 with ht_def
  have ht0 : 0 ≤ t := by positivity
  -- Core algebraic step: for any `ct > 0` with `1 + ct * t ≤ √(1 + t)`,
  -- `S * √(1 + t) - 2 k γ0 ≥ (ct * (1/(2k) + 2 + 4k + 4k² + 3/2 k³) - k³/3) * γ0³`!
  have hcore : ∀ ct : ℝ, 0 < ct → 1 + ct * t ≤ √(1 + t) →
      (ct * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3) * γ0 ^ 3 ≤
        S * √(1 + t) - 2 * k * γ0 := by
    intro ct hct hsqrt
    have h1 : S * (1 + ct * t) ≤ S * √(1 + t) := mul_le_mul_of_nonneg_left hsqrt hS_pos.le
    have h2 : S * (1 + ct * t) = S + ct * (S * XM + 4 * XM ^ 2 / S) := by
      rw [ht_def]; field_simp [ne_of_gt hS_pos]
    have hS_sub : 2 * k * γ0 - S ≤ (k ^ 3 / 3) * γ0 ^ 3 := by nlinarith only [hS_lo]
    have hSXM : k * (1 + k) ^ 2 * γ0 ^ 3 ≤ S * XM := by
      have hkg : k * γ0 < 45 / 100 := by linarith
      have hprod_ge1 : 1 ≤ (1 - k ^ 2 * γ0 ^ 2 / 6) * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2) := by
        have hid : (1 - k ^ 2 * γ0 ^ 2 / 6) * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2) - 1 =
            γ0 ^ 2 * ((5 / 12 : ℝ) * (1 + k) ^ 2 - k ^ 2 / 6 - (5 / 72 : ℝ) * k ^ 2 * (1 + k) ^ 2 * γ0 ^ 2) := by ring
        have h1' : (k * γ0) ^ 2 ≤ 1 / 4 := by nlinarith only [hkg, hkg0]
        have hfac : 0 ≤ (5 / 12 : ℝ) * (1 + k) ^ 2 - k ^ 2 / 6 - (5 / 72 : ℝ) * k ^ 2 * (1 + k) ^ 2 * γ0 ^ 2 := by
          have hk2 : k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith only [hk_pos]
          have hterm : (5 / 72 : ℝ) * (k * γ0) ^ 2 * (1 + k) ^ 2 ≤ (5 / 288 : ℝ) * (1 + k) ^ 2 := by
            nlinarith only [h1', sq_nonneg (1 + k)]
          have : (5 / 72 : ℝ) * k ^ 2 * (1 + k) ^ 2 * γ0 ^ 2 = (5 / 72 : ℝ) * (k * γ0) ^ 2 * (1 + k) ^ 2 := by ring
          nlinarith only [hk2, hterm, this, sq_nonneg (1 + k)]
        nlinarith only [hid, hfac, sq_nonneg γ0]
      have hmul : (2 * k * γ0 * (1 - k ^ 2 * γ0 ^ 2 / 6)) * ((1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2)) ≤ S * XM :=
        mul_le_mul hS_lo hXM_lo (by positivity) hS_pos.le
      have hrew : (2 * k * γ0 * (1 - k ^ 2 * γ0 ^ 2 / 6)) * ((1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2)) =
          k * (1 + k) ^ 2 * γ0 ^ 3 * ((1 - k ^ 2 * γ0 ^ 2 / 6) * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2)) := by ring
      have hk1 : 0 ≤ k * (1 + k) ^ 2 * γ0 ^ 3 := by positivity
      nlinarith only [hmul, hrew, hprod_ge1, hk1]
    have h4XM : (1 + k) ^ 4 / (2 * k) * γ0 ^ 3 ≤ 4 * XM ^ 2 / S := by
      have hXM_s : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 ≤ XM := by
        have hnn : 0 ≤ (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 := by positivity
        nlinarith only [hXM_lo, hnn, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 by positivity]
      have hXM_sq : (1 / 4 : ℝ) * (1 + k) ^ 4 * γ0 ^ 4 ≤ XM ^ 2 := by
        nlinarith only [hXM_s, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 by positivity]
      have hdiv1 : (1 + k) ^ 4 * γ0 ^ 4 / (2 * k * γ0) ≤ 4 * XM ^ 2 / S := by
        rw [div_le_div_iff₀ (by positivity) hS_pos]
        have h4 : (1 + k) ^ 4 * γ0 ^ 4 ≤ 4 * XM ^ 2 := by linarith
        nlinarith only [h4, hS_hi, hS_pos, show 0 ≤ (1 + k) ^ 4 * γ0 ^ 4 by positivity]
      have heq : (1 + k) ^ 4 / (2 * k) * γ0 ^ 3 = (1 + k) ^ 4 * γ0 ^ 4 / (2 * k * γ0) := by
        field_simp [ne_of_gt hk_pos, ne_of_gt hγ0_pos]
      linarith
    have hsum_id : k * (1 + k) ^ 2 + (1 + k) ^ 4 / (2 * k) = 1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3 := by
      field_simp [ne_of_gt hk_pos]; ring
    have htot : (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) * γ0 ^ 3 ≤ S * XM + 4 * XM ^ 2 / S := by
      rw [← hsum_id]; linarith
    nlinarith only [h1, h2, hS_sub, htot, hct]
  -- Now split on `k ≥ 0.50` vs `k < 0.50`!
  rcases le_or_gt (1 / 2 : ℝ) k with hk50 | hk50
  · -- `k ≥ 0.50`: `t ≤ 0.62`, so `ct = 439/1000` works, and `f_{0.439}(k) ≥ 8/3`!
    have ht_ub : t ≤ 62 / 100 := by
      have hkg : k * γ0 < 45 / 100 := by linarith
      have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hXM_u : XM ≤ 26 / 100 := by
        have h1 : k * γ0 / √3 ≤ 26 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hS_l : (1932 / 1000 : ℝ) * (k * γ0) ≤ S := by
        have hsq : (k * γ0) ^ 2 ≤ (45 / 100 : ℝ) ^ 2 := by nlinarith only [hkg, hkg0]
        have h1 : 1932 / 2000 ≤ 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hsq]
        have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by rw [← hkg_sq_eq]; linarith
        nlinarith only [hS', h1, hkg0]
      have hfrac : 4 * XM ^ 2 / S ^ 2 ≤ 36 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : XM ^ 2 ≤ (k * γ0) ^ 2 / 3 := by
          have := mul_le_mul hXM_hi hXM_hi hXM0 (by positivity)
          rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)] at this
          linarith
        have h2 : (1932 / 1000 : ℝ) ^ 2 * (k * γ0) ^ 2 ≤ S ^ 2 := by
          nlinarith only [hS_l, hkg0]
        nlinarith only [h1, h2, sq_nonneg (k * γ0)]
      dsimp [t]; linarith
    have hsqrt := sqrt_one_add_ge_lin (t := t) (c := 439 / 1000) ht0 (by norm_num) (by linarith)
    have hval := hcore (439 / 1000) (by norm_num) hsqrt
    rw [ht_def, ← add_assoc] at hval
    have hpoly : (8 / 3 : ℝ) ≤ (439 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 := by
      suffices hmul : 0 ≤ k * ((439 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 8 / 3) by
        nlinarith only [hmul, hk_pos]
      set d := k - 1 / 2 with hd_def
      have hd0 : 0 ≤ d := by linarith
      have hid : k * ((439 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 8 / 3) =
          (383 / 96000 : ℝ) + (17363 / 12000 : ℝ) * d + (19511 / 4000 : ℝ) * d ^ 2 +
          (7219 / 3000 : ℝ) * d ^ 3 + (1951 / 6000 : ℝ) * d ^ 4 := by
        field_simp [ne_of_gt hk_pos]; rw [show k = 1 / 2 + d by linarith]; ring
      rw [hid]; positivity
    have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 8 / 3 := by nlinarith only [hξ0, hξ_lt]
    have hγ3 : 0 ≤ γ0 ^ 3 := by positivity
    nlinarith only [hval, hpoly, hξ_ub, hγ3]
  · -- `k < 0.50`: `t ≤ 0.433`, so `ct = 455/1000` works!
    have ht_ub : t ≤ 433 / 1000 := by
      have hkg : k * γ0 < 165 / 1000 := by nlinarith only [hk50, hγ0_pos, hγ0_le, hk_pos]
      have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hXM_u : XM ≤ 953 / 10000 := by
        have h1 : k * γ0 / √3 ≤ 953 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hS_l : (199 / 100 : ℝ) * (k * γ0) ≤ S := by
        have hsq : (k * γ0) ^ 2 ≤ (165 / 1000 : ℝ) ^ 2 := by nlinarith only [hkg, hkg0]
        have h1 : 199 / 200 ≤ 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hsq]
        have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by rw [← hkg_sq_eq]; linarith
        nlinarith only [hS', h1, hkg0]
      have hfrac : 4 * XM ^ 2 / S ^ 2 ≤ 337 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : XM ^ 2 ≤ (k * γ0) ^ 2 / 3 := by
          have := mul_le_mul hXM_hi hXM_hi hXM0 (by positivity)
          rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)] at this
          linarith
        have h2 : (199 / 100 : ℝ) ^ 2 * (k * γ0) ^ 2 ≤ S ^ 2 := by nlinarith only [hS_l, hkg0]
        nlinarith only [h1, h2, sq_nonneg (k * γ0)]
      dsimp [t]; linarith
    have hsqrt := sqrt_one_add_ge_lin (t := t) (c := 455 / 1000) ht0 (by norm_num) (by linarith)
    have hval := hcore (455 / 1000) (by norm_num) hsqrt
    rw [ht_def, ← add_assoc] at hval
    have hγ3 : 0 ≤ γ0 ^ 3 := by positivity
    rcases hcase with hk48 | hξ25
    · have hpoly : (8 / 3 : ℝ) ≤ (455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 := by
        suffices hmul : 0 ≤ k * ((455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 8 / 3) by
          nlinarith only [hmul, hk_pos]
        set d := k - 48 / 100 with hd_def
        have hd0 : 0 ≤ d := by linarith
        have hid : k * ((455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 8 / 3) =
            (3662603 / 156250000 : ℝ) + (6576457 / 4687500 : ℝ) * d + (153859 / 31250 : ℝ) * d ^ 2 +
            (3113 / 1250 : ℝ) * d ^ 3 + (419 / 1200 : ℝ) * d ^ 4 := by
          field_simp [ne_of_gt hk_pos]; rw [show k = 48 / 100 + d by linarith]; ring
        rw [hid]; positivity
      have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 8 / 3 := by nlinarith only [hξ0, hξ_lt]
      nlinarith only [hval, hpoly, hξ_ub, hγ3]
    · -- `ξ0 ≤ 1/4`, `2 + 6 ξ0² ≤ 2.375`!
      have hpoly : (2375 / 1000 : ℝ) ≤ (455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 := by
        suffices hmul : 0 ≤ k * ((455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 2375 / 1000) by
          nlinarith only [hmul, hk_pos]
        set d := k - 279 / 1000 with hd_def
        have hd_lo : -(279 / 1000 : ℝ) < d := by linarith
        have hid : k * ((455 / 1000 : ℝ) * (1 / (2 * k) + 2 + 4 * k + 4 * k ^ 2 + (3 / 2 : ℝ) * k ^ 3) - k ^ 3 / 3 - 2375 / 1000) =
            ((455 / 1000 : ℝ) * (1 / 2 + 2 * (279 / 1000 + d) + 4 * (279 / 1000 + d) ^ 2 +
              4 * (279 / 1000 + d) ^ 3 + (3 / 2) * (279 / 1000 + d) ^ 4) -
            (279 / 1000 + d) ^ 4 / 3 - (2375 / 1000) * (279 / 1000 + d)) := by
          field_simp [ne_of_gt hk_pos]; rw [show k = 279 / 1000 + d by linarith]; ring
        rw [hid]
        have hexp : ((455 / 1000 : ℝ) * (1 / 2 + 2 * (279 / 1000 + d) + 4 * (279 / 1000 + d) ^ 2 +
              4 * (279 / 1000 + d) ^ 3 + (3 / 2) * (279 / 1000 + d) ^ 4) -
            (279 / 1000 + d) ^ 4 / 3 - (2375 / 1000) * (279 / 1000 + d)) =
            (830960430913 / 400000000000000 : ℝ) + (590416247 / 100000000000 : ℝ) * d +
            (701283379 / 200000000 : ℝ) * d ^ 2 + (220967 / 100000 : ℝ) * d ^ 3 +
            (419 / 1200 : ℝ) * d ^ 4 := by ring
        rw [hexp]
        have hpart1 : 0 ≤ (830960430913 / 400000000000000 : ℝ) + (590416247 / 100000000000 : ℝ) * d + (1 / 2 : ℝ) * d ^ 2 := by
          nlinarith only [sq_nonneg (d + 590416247 / 100000000000)]
        have hpart2 : 0 ≤ d ^ 2 * ((601283379 / 200000000 : ℝ) + (220967 / 100000 : ℝ) * d + (419 / 1200 : ℝ) * d ^ 2) := by
          have hq : 0 ≤ (601283379 / 200000000 : ℝ) + (220967 / 100000 : ℝ) * d + (419 / 1200 : ℝ) * d ^ 2 := by
            nlinarith only [hd_lo, sq_nonneg d]
          exact mul_nonneg (sq_nonneg d) hq
        linarith
      have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 2375 / 1000 := by nlinarith only [hξ0, hξ25]
      nlinarith only [hval, hpoly, hξ_ub, hγ3]

/-- Subcase 4A(iii): `k ∈ (0, 0.48]`, `ξ0 ∈ (0.25, 1/3)`, `λ ∈ [0.25, 1]`. -/
private lemma sub4A_case_iii {γ0 k ξ0 S XM : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hk_le : k ≤ 48 / 100)
    (hξ_lo : (1 / 4 : ℝ) < ξ0) (hξ_lt : ξ0 < 1 / 3)
    (hS_lo : 2 * k * γ0 * (1 - k ^ 2 * γ0 ^ 2 / 6) ≤ S) (hS_hi : S ≤ 2 * k * γ0)
    (hXM_hi : XM ≤ k * γ0 / √3)
    (hXM_beta : ∀ ξm : ℝ, 0 ≤ ξm → ξm ≤ ξ0 → (1 / 2 : ℝ) * ((958 / 1000 : ℝ) * (1 + ξm + k / 2) ^ 2) * γ0 ^ 2 ≤ XM) :
    (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤ S * √(1 + XM + 4 * XM ^ 2 / S ^ 2) - 2 * k * γ0 := by
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hkg_sq_eq : k ^ 2 * γ0 ^ 2 = (k * γ0) ^ 2 := by ring
  have hkg : k * γ0 ≤ 16 / 100 := by nlinarith only [hk_pos, hk_le, hγ0_pos, hγ0_le]
  have hS_pos : 0 < S := by
    have h1 : 0 < 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hkg, hkg0]
    have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by rw [← hkg_sq_eq]; linarith
    nlinarith only [hS', h1, hkg0]
  set t := XM + 4 * XM ^ 2 / S ^ 2 with ht_def
  have hXM0 : 0 ≤ XM := le_trans (by positivity) (hXM_beta 0 le_rfl (by linarith))
  have ht0 : 0 ≤ t := by positivity
  have ht_ub : t ≤ 433 / 1000 := by
    have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hXM_u : XM ≤ 953 / 10000 := by
      have h1 : k * γ0 / √3 ≤ 953 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hS_l : (199 / 100 : ℝ) * (k * γ0) ≤ S := by
      have hsq : (k * γ0) ^ 2 ≤ (16 / 100 : ℝ) ^ 2 := by nlinarith only [hkg, hkg0]
      have h1 : 199 / 200 ≤ 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hsq]
      have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by rw [← hkg_sq_eq]; linarith
      nlinarith only [hS', h1, hkg0]
    have hfrac : 4 * XM ^ 2 / S ^ 2 ≤ 337 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : XM ^ 2 ≤ (k * γ0) ^ 2 / 3 := by
        have := mul_le_mul hXM_hi hXM_hi hXM0 (by positivity)
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)] at this; linarith
      have h2 : (199 / 100 : ℝ) ^ 2 * (k * γ0) ^ 2 ≤ S ^ 2 := by nlinarith only [hS_l, hkg0]
      nlinarith only [h1, h2, sq_nonneg (k * γ0)]
    dsimp [t]; linarith
  have hsqrt := sqrt_one_add_ge_lin (t := t) (c := 455 / 1000) ht0 (by norm_num) (by linarith)
  have hS_ge : (19908 / 10000 : ℝ) * (k * γ0) ≤ S := by
    have hsq : (k * γ0) ^ 2 ≤ (16 / 100 : ℝ) ^ 2 := by nlinarith only [hkg, hkg0]
    have h1 : 9954 / 10000 ≤ 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hsq]
    have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by rw [← hkg_sq_eq]; linarith
    nlinarith only [hS', h1, hkg0]
  have hP_core : ∀ ξm : ℝ, 0 ≤ ξm → ξm ≤ ξ0 →
      let M0 := (958 / 1000 : ℝ) * (1 + ξm + k / 2) ^ 2
      ((455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3) * γ0 ^ 3 ≤
        S * √(1 + t) - 2 * k * γ0 := by
    intro ξm hξm0 hξmle M0
    have hM0_nn : 0 ≤ M0 := by dsimp [M0]; positivity
    have hXM1 : (1 / 2 : ℝ) * M0 * γ0 ^ 2 ≤ XM := hXM_beta ξm hξm0 hξmle
    have h1 : S * (1 + (455 / 1000 : ℝ) * t) ≤ S * √(1 + t) := mul_le_mul_of_nonneg_left hsqrt hS_pos.le
    have h2 : S * (1 + (455 / 1000 : ℝ) * t) = S + (455 / 1000 : ℝ) * (S * XM + 4 * XM ^ 2 / S) := by
      rw [ht_def]; field_simp [ne_of_gt hS_pos]
    have hS_sub : 2 * k * γ0 - S ≤ (k ^ 3 / 3) * γ0 ^ 3 := by nlinarith only [hS_lo]
    have hSXM : (9954 / 10000 : ℝ) * k * M0 * γ0 ^ 3 ≤ S * XM := by
      have hmul := mul_le_mul hS_ge hXM1 (by positivity) hS_pos.le
      have hrew : ((19908 / 10000 : ℝ) * (k * γ0)) * ((1 / 2 : ℝ) * M0 * γ0 ^ 2) = (9954 / 10000 : ℝ) * k * M0 * γ0 ^ 3 := by ring
      linarith
    have h4XM : M0 ^ 2 / (2 * k) * γ0 ^ 3 ≤ 4 * XM ^ 2 / S := by
      have hsq : (1 / 4 : ℝ) * M0 ^ 2 * γ0 ^ 4 ≤ XM ^ 2 := by nlinarith only [hXM1, show 0 ≤ (1 / 2 : ℝ) * M0 * γ0 ^ 2 by positivity]
      have hdiv : M0 ^ 2 * γ0 ^ 4 / (2 * k * γ0) ≤ 4 * XM ^ 2 / S := by
        rw [div_le_div_iff₀ (by positivity) hS_pos]
        nlinarith only [hsq, hS_hi, hS_pos, show 0 ≤ M0 ^ 2 * γ0 ^ 4 by positivity]
      have heq : M0 ^ 2 / (2 * k) * γ0 ^ 3 = M0 ^ 2 * γ0 ^ 4 / (2 * k * γ0) := by field_simp [ne_of_gt hk_pos, ne_of_gt hγ0_pos]
      linarith
    nlinarith only [h1, h2, hS_sub, hSXM, h4XM]
  have hγ3 : 0 ≤ γ0 ^ 3 := by positivity
  set d := 48 / 100 - k with hd_def
  have hd0 : 0 ≤ d := by linarith
  have hd_lt : d < 48 / 100 := by linarith
  rcases le_or_gt ξ0 (3 / 10 : ℝ) with hξ30 | hξ30
  · have hval := hP_core (1 / 4) (by norm_num) hξ_lo.le
    dsimp only at hval; rw [ht_def, ← add_assoc] at hval
    set M0 := (958 / 1000 : ℝ) * (1 + 1 / 4 + k / 2) ^ 2
    have hpoly : (254 / 100 : ℝ) ≤ (455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 := by
      suffices hmul : 0 ≤ k * ((455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 - 254 / 100) by
        nlinarith only [hmul, hk_pos]
      have hid : k * ((455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 - 254 / 100) =
          (707099857095767 / 50000000000000000 : ℝ) + (58106468111317 / 250000000000000 : ℝ) * d +
          d ^ 2 * ((18433950009351 / 10000000000000 : ℝ) - (26617041333 / 100000000000 : ℝ) * d -
            (5083503599 / 24000000000 : ℝ) * d ^ 2) := by
        dsimp [M0]; field_simp [ne_of_gt hk_pos]; rw [show k = 48 / 100 - d by linarith]; ring
      rw [hid]
      have hq : 0 ≤ (18433950009351 / 10000000000000 : ℝ) - (26617041333 / 100000000000 : ℝ) * d -
          (5083503599 / 24000000000 : ℝ) * d ^ 2 := by nlinarith only [hd0, hd_lt]
      have hsq := mul_nonneg (sq_nonneg d) hq
      linarith
    have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 254 / 100 := by nlinarith only [hξ_lo, hξ30]
    nlinarith only [hval, hpoly, hξ_ub, hγ3]
  · have hval := hP_core (3 / 10) (by norm_num) hξ30.le
    dsimp only at hval; rw [ht_def, ← add_assoc] at hval
    set M0 := (958 / 1000 : ℝ) * (1 + 3 / 10 + k / 2) ^ 2
    have hpoly : (8 / 3 : ℝ) ≤ (455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 := by
      suffices hmul : 0 ≤ k * ((455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 - 8 / 3) by
        nlinarith only [hmul, hk_pos]
      have hid : k * ((455 / 1000 : ℝ) * ((9954 / 10000 : ℝ) * k * M0 + M0 ^ 2 / (2 * k)) - k ^ 3 / 3 - 8 / 3) =
          (355409779446967 / 3125000000000000 : ℝ) + (13800937918207 / 93750000000000 : ℝ) * d +
          d ^ 2 * ((4943507162199 / 2500000000000 : ℝ) - (14654222069 / 50000000000 : ℝ) * d -
            (5083503599 / 24000000000 : ℝ) * d ^ 2) := by
        dsimp [M0]; field_simp [ne_of_gt hk_pos]; rw [show k = 48 / 100 - d by linarith]; ring
      rw [hid]
      have hq : 0 ≤ (4943507162199 / 2500000000000 : ℝ) - (14654222069 / 50000000000 : ℝ) * d -
          (5083503599 / 24000000000 : ℝ) * d ^ 2 := by nlinarith only [hd0, hd_lt]
      have hsq := mul_nonneg (sq_nonneg d) hq
      linarith
    have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 8 / 3 := by nlinarith only [hξ_lo, hξ_lt]
    nlinarith only [hval, hpoly, hξ_ub, hγ3]

/-- Factored core reduction for Subcase 4A(iv): reduces `Q(θ X_M) - 2 k γ0` to the `E(θ, lamM)` bound. -/
private lemma sub4A_E_bound {γ0 k lam S1 S2 XM h0 lamM c1 ct1 : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hk_le : k ≤ 48 / 100)
    (hlam0 : 0 ≤ lam) (hlam_lt : lam < 1 / 4) (hlamM : lam ≤ lamM)
    (hS1_lo : 2 * (1 - lam) * k * γ0 * (1 - ((1 - lam) * k * γ0) ^ 2 / 6) ≤ S1)
    (hS1_hi : S1 ≤ 2 * (1 - lam) * k * γ0)
    (hS2_lo : 2 * lam * k * γ0 * (1 - (lam * k * γ0) ^ 2 / 6) ≤ S2)
    (hS2_hi : S2 ≤ 2 * lam * k * γ0)
    (hXM_pos : 0 < XM) (hXM_hi : XM ≤ k * γ0 / √3)
    (hh0 : 0 ≤ h0) (hhM : h0 ≤ XM)
    (hc1 : 0 < c1) (hct1 : 0 < ct1) (hct_half : (236 / 1000 : ℝ) ≤ ct1 / 2)
    (hS1_c1 : c1 * (k * γ0) ≤ S1)
    (hct_sq : ct1 ^ 2 * (XM + XM ^ 2 / S1 ^ 2) + 2 * ct1 ≤ 1) :
    let θ := h0 / XM
    let m := XM / γ0 ^ 2
    (√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * lamM ^ 2) - 6 * lamM + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) * γ0 ^ 3 +
      ct1 * c1 * θ * k * m * γ0 ^ 3 - (k ^ 3 / 3) * γ0 ^ 3 ≤
    √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) - 2 * k * γ0 := by
  intro θ m
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hθ0 : 0 ≤ θ := div_nonneg hh0 hXM_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hXM_pos).mpr hhM
  have hh0_eq : h0 = θ * XM := by dsimp [θ]; rw [div_mul_cancel₀ _ (ne_of_gt hXM_pos)]
  have hm_pos : 0 < m := div_pos hXM_pos (by positivity)
  have hXM_eq : XM = m * γ0 ^ 2 := by dsimp [m]; rw [div_mul_cancel₀ _ (by positivity)]
  have hinv_γ : √3 * m / k ≤ 1 / γ0 := by
    rw [div_le_div_iff₀ hk_pos hγ0_pos, one_mul]
    have h1 : m * γ0 ^ 2 ≤ k * γ0 / √3 := by rw [← hXM_eq]; exact hXM_hi
    have h2 : m * γ0 ^ 2 * √3 ≤ k * γ0 := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp h1
    nlinarith only [h2, hγ0_pos]
  have hXM_cub : √3 * m ^ 2 / k * γ0 ^ 3 ≤ XM := by
    have h1 : √3 * m / k * (m * γ0 ^ 3) ≤ (1 / γ0) * (m * γ0 ^ 3) := mul_le_mul_of_nonneg_right hinv_γ (by positivity)
    have h2 : (1 / γ0) * (m * γ0 ^ 3) = XM := by rw [hXM_eq]; field_simp [ne_of_gt hγ0_pos]
    have h3 : √3 * m / k * (m * γ0 ^ 3) = √3 * m ^ 2 / k * γ0 ^ 3 := by ring
    linarith
  have hS_sub : 2 * k * γ0 - (S1 + S2) ≤ (k ^ 3 / 3) * γ0 ^ 3 := by
    have h1 : (1 - lam) ^ 3 + lam ^ 3 ≤ 1 := by
      have hid : 1 - ((1 - lam) ^ 3 + lam ^ 3) = 3 * lam * (1 - lam) := by ring
      nlinarith only [hid, hlam0, hlam_lt]
    have hk3 : 0 ≤ (k ^ 3 / 3) * γ0 ^ 3 := by positivity
    nlinarith only [hS1_lo, hS2_lo, h1, hk3]
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (mul_pos hc1 hkg0) hS1_c1
  have hS2_nn : 0 ≤ S2 := by
    have hlkg0 : 0 ≤ lam * (k * γ0) := mul_nonneg hlam0 hkg0.le
    have hlkg : lam * (k * γ0) ≤ 1 := by
      have hkg : k * γ0 ≤ 1 := by nlinarith only [hk_pos, hk_le, hγ0_pos, hγ0_le]
      nlinarith only [hlam0, hlam_lt, hkg, hkg0]
    have h1 : 0 ≤ 1 - (lam * (k * γ0)) ^ 2 / 6 := by nlinarith only [hlkg, hlkg0]
    have hS2' : 2 * (lam * (k * γ0)) * (1 - (lam * (k * γ0)) ^ 2 / 6) ≤ S2 := by
      convert hS2_lo using 1; ring
    nlinarith only [hS2', h1, hlkg0]
  have hT1 : √3 * (1 - θ) * (m ^ 2 / k) * γ0 ^ 3 ≤ XM - h0 := by
    rw [hh0_eq, show XM - θ * XM = (1 - θ) * XM by ring]
    have h1 := mul_le_mul_of_nonneg_left hXM_cub (show 0 ≤ 1 - θ by linarith)
    have hrew : (1 - θ) * (√3 * m ^ 2 / k * γ0 ^ 3) = √3 * (1 - θ) * (m ^ 2 / k) * γ0 ^ 3 := by ring
    linarith
  have hT2 : (3 * √(θ ^ 2 / 3 + 4 * lamM ^ 2) - 6 * lamM) * (m ^ 2 / k) * γ0 ^ 3 ≤
      √(h0 ^ 2 + (1 + h0) * S2 ^ 2) - S2 := by
    have hmono := E_anti_lam (θ := θ) hlam0 hlamM
    suffices h2 : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (m ^ 2 / k) * γ0 ^ 3 ≤ √(h0 ^ 2 + S2 ^ 2) - S2 by
      have hrt : √(h0 ^ 2 + S2 ^ 2) ≤ √(h0 ^ 2 + (1 + h0) * S2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hh0, sq_nonneg S2])
      have hmk : 0 ≤ m ^ 2 / k * γ0 ^ 3 := by positivity
      nlinarith only [h2, hrt, hmono, hmk]
    have hdec_S2 : √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) - 2 * lam * k * γ0 ≤ √(h0 ^ 2 + S2 ^ 2) - S2 := by
      have hle : √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) ≤ √(h0 ^ 2 + S2 ^ 2) + (2 * lam * k * γ0 - S2) := by
        rw [Real.sqrt_le_iff]; refine ⟨by linarith [Real.sqrt_nonneg (h0 ^ 2 + S2 ^ 2)], ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity)]
        have hrt : S2 ≤ √(h0 ^ 2 + S2 ^ 2) := by rw [Real.le_sqrt hS2_nn (by positivity)]; nlinarith only [sq_nonneg h0]
        nlinarith only [hrt, hS2_hi]
      linarith
    have hrat_eq : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam) = θ ^ 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ θ ^ 2 / 3 + 4 * lam ^ 2 by positivity)
      nlinarith only [hsq]
    rcases eq_or_lt_of_le (show 0 ≤ √(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam by positivity) with hden0 | hden_pos
    · have hθ_zero : θ = 0 := by
        have : θ ^ 2 = 0 := by rw [← hrat_eq, ← hden0, mul_zero]
        exact sq_eq_zero_iff.mp this
      have hlam_zero : lam = 0 := by
        have := Real.sqrt_nonneg (θ ^ 2 / 3 + 4 * lam ^ 2); linarith
      rw [hθ_zero, hlam_zero]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, add_zero, Real.sqrt_zero, sub_zero, zero_mul]
      have hrt : S2 ≤ √(h0 ^ 2 + S2 ^ 2) := by rw [Real.le_sqrt hS2_nn (by positivity)]; nlinarith only [sq_nonneg h0]
      linarith
    · have hnum : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (m ^ 2 / k) * γ0 ^ 3 ≤
          √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) - 2 * lam * k * γ0 := by
        have hden_ub : √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) + 2 * lam * k * γ0 ≤
            (k * γ0) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam) := by
          have h1 : √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) ≤ (k * γ0) * √(θ ^ 2 / 3 + 4 * lam ^ 2) := by
            calc √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2)
                ≤ √((k * γ0) ^ 2 * (θ ^ 2 / 3 + 4 * lam ^ 2)) := by
                  apply Real.sqrt_le_sqrt
                  have hh0_u : h0 ≤ θ * (k * γ0 / √3) := by rw [hh0_eq]; exact mul_le_mul_of_nonneg_left hXM_hi hθ0
                  have hh0_sq : h0 ^ 2 ≤ θ ^ 2 * (k * γ0) ^ 2 / 3 := by
                    have := mul_le_mul hh0_u hh0_u hh0 (by positivity)
                    have hr : θ * (k * γ0 / √3) * (θ * (k * γ0 / √3)) = θ ^ 2 * (k * γ0) ^ 2 / 3 := by
                      rw [show θ * (k * γ0 / √3) * (θ * (k * γ0 / √3)) = θ ^ 2 * (k * γ0) ^ 2 / (√3 * √3) by ring,
                          Real.mul_self_sqrt (by norm_num)]
                    linarith
                  nlinarith only [hh0_sq]
              _ = √((k * γ0) ^ 2) * √(θ ^ 2 / 3 + 4 * lam ^ 2) := Real.sqrt_mul (sq_nonneg _) _
              _ = (k * γ0) * √(θ ^ 2 / 3 + 4 * lam ^ 2) := by rw [Real.sqrt_sq hkg0.le]
          linarith
        have hmul_id : (√(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) - 2 * lam * k * γ0) *
            (√(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) + 2 * lam * k * γ0) = θ ^ 2 * m ^ 2 * γ0 ^ 4 := by
          have hdiff : (√(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) - 2 * lam * k * γ0) *
              (√(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) + 2 * lam * k * γ0) =
              √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) ^ 2 - (2 * lam * k * γ0) ^ 2 := by ring
          rw [hdiff, Real.sq_sqrt (by positivity), hh0_eq, hXM_eq]; ring
        have hden_lb : 0 ≤ √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) - 2 * lam * k * γ0 := by
          have : 2 * lam * k * γ0 ≤ √(h0 ^ 2 + (2 * lam * k * γ0) ^ 2) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [sq_nonneg h0]
          linarith
        have hprod : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (m ^ 2 / k) * γ0 ^ 3 *
            ((k * γ0) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam)) = θ ^ 2 * m ^ 2 * γ0 ^ 4 := by
          have h1 : (3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (m ^ 2 / k) * γ0 ^ 3 *
              ((k * γ0) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam)) =
              ((3 * √(θ ^ 2 / 3 + 4 * lam ^ 2) - 6 * lam) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam)) *
                (m ^ 2 * γ0 ^ 4) := by field_simp [ne_of_gt hk_pos]
          rw [h1, hrat_eq]; ring
        have hden2_pos : 0 < (k * γ0) * (√(θ ^ 2 / 3 + 4 * lam ^ 2) + 2 * lam) := mul_pos hkg0 hden_pos
        nlinarith only [hden_ub, hmul_id, hden_lb, hprod, hden2_pos]
      linarith
  have hT3 : (ct1 * c1 * θ * k * m + (236 / 1000 : ℝ) * θ ^ 2 * (m ^ 2 / k)) * γ0 ^ 3 ≤
      √(h0 ^ 2 + (1 + h0) * S1 ^ 2) - S1 := by
    set t1 := h0 + h0 ^ 2 / S1 ^ 2 with ht1_def
    have ht1_0 : 0 ≤ t1 := by positivity
    have ht1_le : t1 ≤ XM + XM ^ 2 / S1 ^ 2 := by
      have hsq : h0 ^ 2 ≤ XM ^ 2 := by nlinarith only [hh0, hhM]
      have hdiv : h0 ^ 2 / S1 ^ 2 ≤ XM ^ 2 / S1 ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
      dsimp [t1]; linarith
    have hsq1 : ct1 ^ 2 * t1 + 2 * ct1 ≤ 1 := by nlinarith only [hct_sq, ht1_le, sq_nonneg ct1]
    have hrt := sqrt_one_add_ge_lin ht1_0 hct1.le hsq1
    have hrew : √(h0 ^ 2 + (1 + h0) * S1 ^ 2) = S1 * √(1 + t1) := by
      calc √(h0 ^ 2 + (1 + h0) * S1 ^ 2)
          = √(S1 ^ 2 * (1 + t1)) := by congr 1; rw [ht1_def]; field_simp [ne_of_gt hS1_pos]; ring
        _ = √(S1 ^ 2) * √(1 + t1) := Real.sqrt_mul (sq_nonneg S1) _
        _ = S1 * √(1 + t1) := by rw [Real.sqrt_sq hS1_pos.le]
    have h1 : ct1 * (S1 * h0 + h0 ^ 2 / S1) ≤ √(h0 ^ 2 + (1 + h0) * S1 ^ 2) - S1 := by
      rw [hrew]
      have hm := mul_le_mul_of_nonneg_left hrt hS1_pos.le
      have h2 : S1 * (1 + ct1 * t1) - S1 = ct1 * (S1 * h0 + h0 ^ 2 / S1) := by
        rw [ht1_def]; field_simp [ne_of_gt hS1_pos]; ring
      linarith
    have hA : c1 * θ * k * m * γ0 ^ 3 ≤ S1 * h0 := by
      rw [hh0_eq, hXM_eq]
      have h := mul_le_mul_of_nonneg_right hS1_c1 (show 0 ≤ θ * (m * γ0 ^ 2) by positivity)
      linarith
    have hB : (1 / 2 : ℝ) * θ ^ 2 * (m ^ 2 / k) * γ0 ^ 3 ≤ h0 ^ 2 / S1 := by
      have hS1_le : S1 ≤ 2 * (k * γ0) := by
        have hS1' : S1 ≤ 2 * (1 - lam) * (k * γ0) := by linarith
        nlinarith only [hS1', hlam0, hkg0]
      rw [le_div_iff₀ hS1_pos, hh0_eq, hXM_eq]
      have h1' : (1 / 2 : ℝ) * θ ^ 2 * (m ^ 2 / k) * γ0 ^ 3 * (2 * (k * γ0)) = (θ * (m * γ0 ^ 2)) ^ 2 := by
        field_simp [ne_of_gt hk_pos]
      have hnn : 0 ≤ (1 / 2 : ℝ) * θ ^ 2 * (m ^ 2 / k) * γ0 ^ 3 := by positivity
      nlinarith only [h1', hS1_le, hnn]
    have hC : (236 / 1000 : ℝ) * θ ^ 2 * (m ^ 2 / k) * γ0 ^ 3 ≤ ct1 * (h0 ^ 2 / S1) := by
      have hnn : 0 ≤ θ ^ 2 * (m ^ 2 / k) * γ0 ^ 3 := by positivity
      nlinarith only [hB, hct_half, hct1, hnn]
    nlinarith only [h1, hA, hC, hct1]
  linarith

/-- Subcase 4A(iv), `lam ≤ 0.20` branch. -/
private lemma sub4A_iv_small_lam {γ0 k ξ0 lam S1 S2 XM h0 : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hk_le : k ≤ 48 / 100)
    (hξ_lo : (1 / 4 : ℝ) < ξ0) (hξ_lt : ξ0 < 1 / 3)
    (hlam0 : 0 ≤ lam) (hlam20 : lam ≤ 2 / 10)
    (hS1_lo : 2 * (1 - lam) * k * γ0 * (1 - ((1 - lam) * k * γ0) ^ 2 / 6) ≤ S1)
    (hS1_hi : S1 ≤ 2 * (1 - lam) * k * γ0)
    (hS2_lo : 2 * lam * k * γ0 * (1 - (lam * k * γ0) ^ 2 / 6) ≤ S2)
    (hS2_hi : S2 ≤ 2 * lam * k * γ0)
    (hXM_lo : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 ≤ XM)
    (hXM_hi : XM ≤ k * γ0 / √3)
    (hh0 : 0 ≤ h0) (hhM : h0 ≤ XM) :
    (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤
      √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) - 2 * k * γ0 := by
  have hlam_lt : lam < 1 / 4 := by linarith
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hkg : k * γ0 ≤ 16 / 100 := by nlinarith only [hk_pos, hk_le, hγ0_pos, hγ0_le]
  have hXM_pos : 0 < XM := lt_of_lt_of_le (by positivity) hXM_lo
  set θ := h0 / XM with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg hh0 hXM_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hXM_pos).mpr hhM
  set m := XM / γ0 ^ 2 with hm_def
  have hm_ge : (1 / 2 : ℝ) * (1 + k) ^ 2 ≤ m := by
    rw [hm_def, le_div_iff₀ (by positivity)]; linarith
  have hγ3 : 0 ≤ γ0 ^ 3 := by positivity
  have hmk : 0 ≤ m ^ 2 / k := by positivity
  have hS1_c1 : (159 / 100 : ℝ) * (k * γ0) ≤ S1 := by
    have hlkg0 : 0 ≤ (1 - lam) * (k * γ0) := mul_nonneg (by linarith) hkg0.le
    have hlkg : (1 - lam) * (k * γ0) ≤ 16 / 100 := by nlinarith only [hlam0, hkg, hkg0]
    have hsq : ((1 - lam) * (k * γ0)) ^ 2 ≤ (16 / 100 : ℝ) ^ 2 := by nlinarith only [hlkg, hlkg0]
    have h1 : (159 / 100 : ℝ) ≤ 2 * (1 - lam) * (1 - ((1 - lam) * (k * γ0)) ^ 2 / 6) := by nlinarith only [hlam20, hsq]
    have hS1' : 2 * (1 - lam) * (1 - ((1 - lam) * (k * γ0)) ^ 2 / 6) * (k * γ0) ≤ S1 := by
      convert hS1_lo using 1; ring
    nlinarith only [hS1', h1, hkg0]
  have hct_sq : (474 / 1000 : ℝ) ^ 2 * (XM + XM ^ 2 / S1 ^ 2) + 2 * (474 / 1000 : ℝ) ≤ 1 := by
    have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hXM_u : XM ≤ 93 / 1000 := by
      have h1 : k * γ0 / √3 ≤ 93 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hS1_pos : 0 < S1 := lt_of_lt_of_le (by positivity) hS1_c1
    have hfrac : XM ^ 2 / S1 ^ 2 ≤ 133 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : XM ^ 2 ≤ (k * γ0) ^ 2 / 3 := by
        have := mul_le_mul hXM_hi hXM_hi hXM_pos.le (by positivity)
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)] at this; linarith
      have h2 : (159 / 100 : ℝ) ^ 2 * (k * γ0) ^ 2 ≤ S1 ^ 2 := by nlinarith only [hS1_c1, hkg0]
      nlinarith only [h1, h2, sq_nonneg (k * γ0)]
    nlinarith only [hXM_u, hfrac]
  have hE := sub4A_E_bound hγ0_pos hγ0_le hk_pos hk_le hlam0 hlam_lt hlam20 hS1_lo hS1_hi hS2_lo hS2_hi
    hXM_pos hXM_hi hh0 hhM (by norm_num) (by norm_num) (by norm_num) hS1_c1 hct_sq
  dsimp only at hE; rw [← hθ_def, ← hm_def] at hE
  set R := √((3 / 4 : ℝ) ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) with hR_def
  have hR_sq : R ^ 2 = (3 / 4 : ℝ) ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have hR_lo : (5894 / 10000 : ℝ) < R := by rw [hR_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hR_hi : R < 5895 / 10000 := by rw [hR_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have htan := E_tangent_lb (θ := θ) (lam := 2 / 10) (θ0 := 3 / 4) (R := R) (by norm_num) (by norm_num) (by linarith) hR_sq
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : √3 < 1732051 / 1000000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hE_lin : (12135 / 10000 : ℝ) * (1 - θ) + (11077 / 10000 : ℝ) * θ ≤
      √3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) - 6 * (2 / 10 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2 := by
    have ha : (12135 / 10000 : ℝ) ≤ √3 + 12 * (2 / 10 : ℝ) ^ 2 / R - 6 * (2 / 10 : ℝ) - (236 / 1000 : ℝ) * (3 / 4 : ℝ) ^ 2 := by
      have hdiv : (48 / 100 : ℝ) / (5895 / 10000 : ℝ) ≤ 12 * (2 / 10 : ℝ) ^ 2 / R := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hR_lo])]; linarith only [hR_hi]
      linarith only [hrt3_lo, hdiv]
    have hb : √3 - (3 / 4 : ℝ) / R - (472 / 1000 : ℝ) * (3 / 4 : ℝ) ≤ 1058 / 10000 := by
      have hdiv : (3 / 4 : ℝ) / (5895 / 10000 : ℝ) ≤ (3 / 4 : ℝ) / R := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hR_lo])]; linarith only [hR_hi]
      linarith only [hrt3_hi, hdiv]
    nlinarith only [htan, ha, hb, hθ0, hθ1]
  have hEnd0 : (8 / 3 : ℝ) ≤ (12135 / 10000 : ℝ) * (m ^ 2 / k) - k ^ 3 / 3 := by
    have h1 : (256 / 27 : ℝ) ≤ (1 + k) ^ 4 / k := by
      rw [le_div_iff₀ hk_pos]
      have hid : (1 + k) ^ 4 - (256 / 27 : ℝ) * k = (k - 1 / 3) ^ 2 * (k ^ 2 + (14 / 3 : ℝ) * k + 9) := by ring
      have hpos : 0 ≤ (k - 1 / 3) ^ 2 * (k ^ 2 + (14 / 3 : ℝ) * k + 9) :=
        mul_nonneg (sq_nonneg _) (by nlinarith only [hk_pos, sq_nonneg k])
      linarith
    have hm2 : (1 / 4 : ℝ) * ((1 + k) ^ 4 / k) ≤ m ^ 2 / k := by
      rw [← mul_div_assoc, div_le_div_iff₀ hk_pos hk_pos]
      have hsq : (1 / 4 : ℝ) * (1 + k) ^ 4 ≤ m ^ 2 := by nlinarith only [hm_ge, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 by positivity]
      nlinarith only [hsq, hk_pos]
    have hk3_ub : k ^ 3 / 3 ≤ (48 / 100 : ℝ) ^ 3 / 3 := by
      have hsq : k ^ 2 ≤ (48 / 100 : ℝ) ^ 2 := by nlinarith only [hk_pos, hk_le]
      nlinarith only [hk_pos, hk_le, hsq]
    linarith only [h1, hm2, hk3_ub]
  have hEnd1 : (8 / 3 : ℝ) ≤ (11077 / 10000 : ℝ) * (m ^ 2 / k) + (474 / 1000 : ℝ) * (159 / 100 : ℝ) * k * m - k ^ 3 / 3 := by
    have hm2 : (1 / 4 : ℝ) * (1 + k) ^ 4 / k ≤ m ^ 2 / k := by
      rw [div_le_div_iff₀ hk_pos hk_pos]
      have hsq : (1 / 4 : ℝ) * (1 + k) ^ 4 ≤ m ^ 2 := by nlinarith only [hm_ge, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 by positivity]
      nlinarith only [hsq, hk_pos]
    suffices hmul : 0 ≤ k * ((11077 / 10000 : ℝ) * ((1 / 4 : ℝ) * (1 + k) ^ 4 / k) +
        (7536 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) - k ^ 3 / 3 - 8 / 3) by
      have h1 : (7536 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) ≤ (474 / 1000 : ℝ) * (159 / 100 : ℝ) * k * m := by
        nlinarith only [hm_ge, hk_pos]
      nlinarith only [hmul, hk_pos, hm2, h1]
    set d := k - 295 / 1000 with hd_def
    have hd_lo : -(295 / 1000 : ℝ) < d := by linarith
    have hid : k * ((11077 / 10000 : ℝ) * ((1 / 4 : ℝ) * (1 + k) ^ 4 / k) +
        (7536 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) - k ^ 3 / 3 - 8 / 3) =
        (2856171014389 / 64000000000000 : ℝ) + (12999967271 / 80000000000 : ℝ) * d +
        (3082314407 / 800000000 : ℝ) * d ^ 2 + (13436173 / 6000000 : ℝ) * d ^ 3 +
        (38447 / 120000 : ℝ) * d ^ 4 := by
      field_simp [ne_of_gt hk_pos]; rw [show k = 295 / 1000 + d by linarith]; ring
    rw [hid]
    have hpos1 : 0 ≤ (2856171014389 / 64000000000000 : ℝ) + (12999967271 / 80000000000 : ℝ) * d + d ^ 2 := by
      nlinarith only [sq_nonneg (d + 12999967271 / 160000000000)]
    have hpos2 : 0 ≤ d ^ 2 * ((2282314407 / 800000000 : ℝ) + (13436173 / 6000000 : ℝ) * d + (38447 / 120000 : ℝ) * d ^ 2) :=
      mul_nonneg (sq_nonneg d) (by nlinarith only [hd_lo, sq_nonneg d])
    linarith
  have hconv : (8 / 3 : ℝ) ≤ ((12135 / 10000 : ℝ) * (1 - θ) + (11077 / 10000 : ℝ) * θ) * (m ^ 2 / k) +
      (474 / 1000 : ℝ) * (159 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by
    have h1 : (1 - θ) * (8 / 3 : ℝ) + θ * (8 / 3 : ℝ) = 8 / 3 := by ring
    nlinarith only [hEnd0, hEnd1, hθ0, hθ1, h1]
  have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 8 / 3 := by nlinarith only [hξ_lo, hξ_lt]
  have hE1 : (8 / 3 : ℝ) ≤ (√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) - 6 * (2 / 10 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
      (474 / 1000 : ℝ) * (159 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by nlinarith only [hconv, hE_lin, hmk]
  have hE2 : (8 / 3 : ℝ) * γ0 ^ 3 ≤
      ((√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) - 6 * (2 / 10 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
      (474 / 1000 : ℝ) * (159 / 100 : ℝ) * θ * k * m - k ^ 3 / 3) * γ0 ^ 3 := by nlinarith only [hE1, hγ3]
  have hE3 : (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤ (8 / 3 : ℝ) * γ0 ^ 3 := by nlinarith only [hξ_ub, hγ3]
  have hE_rew : ((√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) - 6 * (2 / 10 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
      (474 / 1000 : ℝ) * (159 / 100 : ℝ) * θ * k * m - k ^ 3 / 3) * γ0 ^ 3 =
      (√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (2 / 10 : ℝ) ^ 2) - 6 * (2 / 10 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) * γ0 ^ 3 +
      (474 / 1000 : ℝ) * (159 / 100 : ℝ) * θ * k * m * γ0 ^ 3 - (k ^ 3 / 3) * γ0 ^ 3 := by ring
  linarith only [hE, hE2, hE3, hE_rew]

set_option maxHeartbeats 400000 in
/-- Subcase 4A(iv), `lam ∈ (0.20, 0.25)` branch. -/
private lemma sub4A_iv_mid_lam {γ0 k ξ0 lam S1 S2 XM h0 : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hk_le : k ≤ 48 / 100)
    (hξ_lo : (1 / 4 : ℝ) < ξ0) (hξ_lt : ξ0 < 1 / 3)
    (hlam20 : (2 / 10 : ℝ) < lam) (hlam_lt : lam < 1 / 4)
    (hS1_lo : 2 * (1 - lam) * k * γ0 * (1 - ((1 - lam) * k * γ0) ^ 2 / 6) ≤ S1)
    (hS1_hi : S1 ≤ 2 * (1 - lam) * k * γ0)
    (hS2_lo : 2 * lam * k * γ0 * (1 - (lam * k * γ0) ^ 2 / 6) ≤ S2)
    (hS2_hi : S2 ≤ 2 * lam * k * γ0)
    (hXM_lo : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 ≤ XM)
    (hXM_hi : XM ≤ k * γ0 / √3)
    (hXM_beta : ξ0 > 3 / 10 → (479 / 1000 : ℝ) * (13 / 10 + (4 / 10 : ℝ) * k) ^ 2 * γ0 ^ 2 ≤ XM)
    (hh0 : 0 ≤ h0) (hhM : h0 ≤ XM) :
    (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤
      √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) - 2 * k * γ0 := by
  have hlam0 : 0 ≤ lam := by linarith
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hkg : k * γ0 ≤ 16 / 100 := by nlinarith only [hk_pos, hk_le, hγ0_pos, hγ0_le]
  have hXM_pos : 0 < XM := lt_of_lt_of_le (by positivity) hXM_lo
  set θ := h0 / XM with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg hh0 hXM_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hXM_pos).mpr hhM
  set m := XM / γ0 ^ 2 with hm_def
  have hm_ge : (1 / 2 : ℝ) * (1 + k) ^ 2 ≤ m := by
    rw [hm_def, le_div_iff₀ (by positivity)]; linarith
  have hγ3 : 0 ≤ γ0 ^ 3 := by positivity
  have hmk : 0 ≤ m ^ 2 / k := by positivity
  have hS1_c1 : (149 / 100 : ℝ) * (k * γ0) ≤ S1 := by
    have hlkg0 : 0 ≤ (1 - lam) * (k * γ0) := mul_nonneg (by linarith) hkg0.le
    have hlkg : (1 - lam) * (k * γ0) ≤ 16 / 100 := by nlinarith only [hlam0, hkg, hkg0]
    have hsq : ((1 - lam) * (k * γ0)) ^ 2 ≤ (16 / 100 : ℝ) ^ 2 := by nlinarith only [hlkg, hlkg0]
    have h1 : (149 / 100 : ℝ) ≤ 2 * (1 - lam) * (1 - ((1 - lam) * (k * γ0)) ^ 2 / 6) := by nlinarith only [hlam_lt, hsq]
    have hS1' : 2 * (1 - lam) * (1 - ((1 - lam) * (k * γ0)) ^ 2 / 6) * (k * γ0) ≤ S1 := by
      convert hS1_lo using 1; ring
    nlinarith only [hS1', h1, hkg0]
  have hct_sq : (472 / 1000 : ℝ) ^ 2 * (XM + XM ^ 2 / S1 ^ 2) + 2 * (472 / 1000 : ℝ) ≤ 1 := by
    have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hXM_u : XM ≤ 93 / 1000 := by
      have h1 : k * γ0 / √3 ≤ 93 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hS1_pos : 0 < S1 := lt_of_lt_of_le (by positivity) hS1_c1
    have hfrac : XM ^ 2 / S1 ^ 2 ≤ 151 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : XM ^ 2 ≤ (k * γ0) ^ 2 / 3 := by
        have := mul_le_mul hXM_hi hXM_hi hXM_pos.le (by positivity)
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)] at this; linarith
      have h2 : (149 / 100 : ℝ) ^ 2 * (k * γ0) ^ 2 ≤ S1 ^ 2 := by nlinarith only [hS1_c1, hkg0]
      nlinarith only [h1, h2, sq_nonneg (k * γ0)]
    nlinarith only [hXM_u, hfrac]
  have hE := sub4A_E_bound hγ0_pos hγ0_le hk_pos hk_le hlam0 hlam_lt hlam_lt.le hS1_lo hS1_hi hS2_lo hS2_hi
    hXM_pos hXM_hi hh0 hhM (by norm_num) (by norm_num) (by norm_num) hS1_c1 hct_sq
  dsimp only at hE; rw [← hθ_def, ← hm_def] at hE
  set R := √((85 / 100 : ℝ) ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) with hR_def
  have hR_sq : R ^ 2 = (85 / 100 : ℝ) ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have hR_lo : (7005 / 10000 : ℝ) < R := by rw [hR_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hR_hi : R < 7006 / 10000 := by rw [hR_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have htan := E_tangent_lb (θ := θ) (lam := 1 / 4) (θ0 := 85 / 100) (R := R) (by norm_num) (by norm_num) (by linarith) hR_sq
  have hrt3_lo : (173205 / 100000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : √3 < 173206 / 100000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hE_lin : (11319 / 10000 : ℝ) * (1 - θ) + (10142 / 10000 : ℝ) * θ ≤
      √3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) - 6 * (1 / 4 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2 := by
    have ha : (11319 / 10000 : ℝ) ≤ √3 + 12 * (1 / 4 : ℝ) ^ 2 / R - 6 * (1 / 4 : ℝ) - (236 / 1000 : ℝ) * (85 / 100 : ℝ) ^ 2 := by
      have hdiv : (3 / 4 : ℝ) / (7006 / 10000 : ℝ) ≤ 12 * (1 / 4 : ℝ) ^ 2 / R := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hR_lo])]; linarith only [hR_hi]
      linarith only [hrt3_lo, hdiv]
    have hb : √3 - (85 / 100 : ℝ) / R - (472 / 1000 : ℝ) * (85 / 100 : ℝ) ≤ 1177 / 10000 := by
      have hdiv : (85 / 100 : ℝ) / (7006 / 10000 : ℝ) ≤ (85 / 100 : ℝ) / R := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hR_lo])]; linarith only [hR_hi]
      linarith only [hrt3_hi, hdiv]
    nlinarith only [htan, ha, hb, hθ0, hθ1]
  have hct_c1 : (7032 / 10000 : ℝ) ≤ (472 / 1000 : ℝ) * (149 / 100 : ℝ) := by norm_num
  have hfinish : ∀ B : ℝ, 2 + 6 * ξ0 ^ 2 ≤ B →
      B ≤ ((11319 / 10000 : ℝ) * (1 - θ) + (10142 / 10000 : ℝ) * θ) * (m ^ 2 / k) +
          (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 →
      (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤
        √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) - 2 * k * γ0 := by
    intro B hξB hconv
    have hE1 : B ≤ (√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) - 6 * (1 / 4 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
        (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by nlinarith only [hconv, hE_lin, hmk]
    have hE2 : B * γ0 ^ 3 ≤
        ((√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) - 6 * (1 / 4 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
        (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3) * γ0 ^ 3 := by nlinarith only [hE1, hγ3]
    have hE3 : (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤ B * γ0 ^ 3 := by nlinarith only [hξB, hγ3]
    have hE_rew : ((√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) - 6 * (1 / 4 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) +
        (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3) * γ0 ^ 3 =
        (√3 * (1 - θ) + 3 * √(θ ^ 2 / 3 + 4 * (1 / 4 : ℝ) ^ 2) - 6 * (1 / 4 : ℝ) + (236 / 1000 : ℝ) * θ ^ 2) * (m ^ 2 / k) * γ0 ^ 3 +
        (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m * γ0 ^ 3 - (k ^ 3 / 3) * γ0 ^ 3 := by ring
    linarith only [hE, hE2, hE3, hE_rew]
  rcases le_or_gt ξ0 (3 / 10 : ℝ) with hξ30 | hξ30
  · have hEnd0 : (254 / 100 : ℝ) ≤ (11319 / 10000 : ℝ) * (m ^ 2 / k) - k ^ 3 / 3 := by
      have h1 : (256 / 27 : ℝ) ≤ (1 + k) ^ 4 / k := by
        rw [le_div_iff₀ hk_pos]
        have hid : (1 + k) ^ 4 - (256 / 27 : ℝ) * k = (k - 1 / 3) ^ 2 * (k ^ 2 + (14 / 3 : ℝ) * k + 9) := by ring
        nlinarith only [hid, mul_nonneg (sq_nonneg (k - 1 / 3)) (show 0 ≤ k ^ 2 + (14 / 3 : ℝ) * k + 9 by nlinarith only [hk_pos, sq_nonneg k])]
      have hm2 : (1 / 4 : ℝ) * ((1 + k) ^ 4 / k) ≤ m ^ 2 / k := by
        rw [← mul_div_assoc, div_le_div_iff₀ hk_pos hk_pos]
        have hsq : (1 / 4 : ℝ) * (1 + k) ^ 4 ≤ m ^ 2 := by nlinarith only [hm_ge, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 by positivity]
        nlinarith only [hsq, hk_pos]
      have hk3_ub : k ^ 3 / 3 ≤ (48 / 100 : ℝ) ^ 3 / 3 := by
        have hsq : k ^ 2 ≤ (48 / 100 : ℝ) ^ 2 := by nlinarith only [hk_pos, hk_le]
        nlinarith only [hk_pos, hk_le, hsq]
      linarith only [h1, hm2, hk3_ub]
    have hEnd1 : (254 / 100 : ℝ) ≤ (10142 / 10000 : ℝ) * (m ^ 2 / k) + (472 / 1000 : ℝ) * (149 / 100 : ℝ) * k * m - k ^ 3 / 3 := by
      have hm2 : (1 / 4 : ℝ) * (1 + k) ^ 4 / k ≤ m ^ 2 / k := by
        rw [div_le_div_iff₀ hk_pos hk_pos]
        have hsq : (1 / 4 : ℝ) * (1 + k) ^ 4 ≤ m ^ 2 := by nlinarith only [hm_ge, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 by positivity]
        nlinarith only [hsq, hk_pos]
      suffices hmul : 0 ≤ k * ((10142 / 10000 : ℝ) * ((1 / 4 : ℝ) * (1 + k) ^ 4 / k) +
          (7032 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) - k ^ 3 / 3 - 254 / 100) by
        have h1 : (7032 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) ≤ (472 / 1000 : ℝ) * (149 / 100 : ℝ) * k * m := by
          nlinarith only [hm_ge, hk_pos, hct_c1]
        nlinarith only [hmul, hk_pos, hm2, h1]
      set d := k - 295 / 1000 with hd_def
      have hd_lo : -(295 / 1000 : ℝ) < d := by linarith
      have hid : k * ((10142 / 10000 : ℝ) * ((1 / 4 : ℝ) * (1 + k) ^ 4 / k) +
          (7032 / 10000 : ℝ) * k * ((1 / 2 : ℝ) * (1 + k) ^ 2) - k ^ 3 / 3 - 254 / 100) =
          (1207336535749 / 96000000000000 : ℝ) + (6659270711 / 120000000000 : ℝ) * d +
          (1413891229 / 400000000 : ℝ) * d ^ 2 + (6114431 / 3000000 : ℝ) * d ^ 3 +
          (16309 / 60000 : ℝ) * d ^ 4 := by
        field_simp [ne_of_gt hk_pos]; rw [show k = 295 / 1000 + d by linarith]; ring
      rw [hid]
      have hpos1 : 0 ≤ (1207336535749 / 96000000000000 : ℝ) + (6659270711 / 120000000000 : ℝ) * d + d ^ 2 := by
        nlinarith only [sq_nonneg (d + 6659270711 / 240000000000)]
      have hpos2 : 0 ≤ d ^ 2 * ((1013891229 / 400000000 : ℝ) + (6114431 / 3000000 : ℝ) * d + (16309 / 60000 : ℝ) * d ^ 2) :=
        mul_nonneg (sq_nonneg d) (by nlinarith only [hd_lo, sq_nonneg d])
      linarith
    have hconv : (254 / 100 : ℝ) ≤ ((11319 / 10000 : ℝ) * (1 - θ) + (10142 / 10000 : ℝ) * θ) * (m ^ 2 / k) +
        (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by
      have h1 : (1 - θ) * (254 / 100 : ℝ) + θ * (254 / 100 : ℝ) = 254 / 100 := by ring
      nlinarith only [hEnd0, hEnd1, hθ0, hθ1, h1]
    exact hfinish (254 / 100) (by nlinarith only [hξ_lo, hξ30]) hconv
  · have hξ_ub : 2 + 6 * ξ0 ^ 2 ≤ 8 / 3 := by nlinarith only [hξ_lo, hξ_lt]
    rcases le_or_gt (43 / 100 : ℝ) k with hk43 | hk43
    · have hm2k : (2431 / 1000 : ℝ) ≤ m ^ 2 / k := by
        rw [le_div_iff₀ hk_pos]
        have h1 : (1 / 4 : ℝ) * (1 + k) ^ 4 ≤ m ^ 2 := by nlinarith only [hm_ge, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 by positivity]
        set d := k - 43 / 100
        have hd0 : 0 ≤ d := sub_nonneg.mpr hk43
        have h2 : (2431 / 1000 : ℝ) * (43 / 100 + d) ≤ (1 / 4 : ℝ) * (143 / 100 + d) ^ 4 := by
          have hid : (1 / 4 : ℝ) * (143 / 100 + d) ^ 4 - (2431 / 1000 : ℝ) * (43 / 100 + d) =
              (29601 / 400000000 : ℝ) + (493207 / 1000000 : ℝ) * d +
              (61347 / 20000 : ℝ) * d ^ 2 + (143 / 100 : ℝ) * d ^ 3 + (1 / 4 : ℝ) * d ^ 4 := by ring
          have hpos : 0 ≤ (29601 / 400000000 : ℝ) + (493207 / 1000000 : ℝ) * d +
              (61347 / 20000 : ℝ) * d ^ 2 + (143 / 100 : ℝ) * d ^ 3 + (1 / 4 : ℝ) * d ^ 4 := by positivity
          linarith
        have hrew : 1 + k = 143 / 100 + d := by dsimp [d]; ring
        have hrew2 : k = 43 / 100 + d := by dsimp [d]; ring
        rw [hrew] at h1; rw [hrew2]; linarith
      have hkm : (4395 / 10000 : ℝ) ≤ k * m := by
        have h1 : (1 / 2 : ℝ) * (143 / 100 : ℝ) ^ 2 ≤ m := by nlinarith only [hm_ge, hk43]
        nlinarith only [h1, hk43]
      have hk3_ub : k ^ 3 / 3 ≤ 37 / 1000 := by
        have hsq : k ^ 2 ≤ (48 / 100 : ℝ) ^ 2 := by nlinarith only [hk_pos, hk_le]
        nlinarith only [hk_pos, hk_le, hsq]
      have hEnd0 : (8 / 3 : ℝ) ≤ (11319 / 10000 : ℝ) * (m ^ 2 / k) - k ^ 3 / 3 := by linarith
      have hEnd1 : (8 / 3 : ℝ) ≤ (10142 / 10000 : ℝ) * (m ^ 2 / k) + (472 / 1000 : ℝ) * (149 / 100 : ℝ) * k * m - k ^ 3 / 3 := by
        nlinarith only [hm2k, hkm, hk3_ub, hct_c1]
      have hconv : (8 / 3 : ℝ) ≤ ((11319 / 10000 : ℝ) * (1 - θ) + (10142 / 10000 : ℝ) * θ) * (m ^ 2 / k) +
          (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by
        have h1 : (1 - θ) * (8 / 3 : ℝ) + θ * (8 / 3 : ℝ) = 8 / 3 := by ring
        nlinarith only [hEnd0, hEnd1, hθ0, hθ1, h1]
      exact hfinish (8 / 3) hξ_ub hconv
    · have hm_lin : (8095 / 10000 : ℝ) + (4981 / 10000 : ℝ) * k ≤ m := by
        have hb := hXM_beta hξ30
        have hm_b : (479 / 1000 : ℝ) * (13 / 10 + (4 / 10 : ℝ) * k) ^ 2 ≤ m := by
          rw [hm_def, le_div_iff₀ (by positivity)]; linarith
        nlinarith only [hm_b, sq_nonneg k]
      set M := (8095 / 10000 : ℝ) + (4981 / 10000 : ℝ) * k
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have hm2_ge : M ^ 2 / k ≤ m ^ 2 / k := by
        rw [div_le_div_iff₀ hk_pos hk_pos]
        have : M ^ 2 ≤ m ^ 2 := by nlinarith only [hm_lin, hM_pos]
        nlinarith only [this, hk_pos]
      set d := 43 / 100 - k with hd_def
      have hd0 : 0 ≤ d := by linarith only [hd_def, hk43]
      have hd_lt : d < 43 / 100 := by linarith only [hd_def, hk_pos]
      have hEnd0 : (8 / 3 : ℝ) ≤ (11319 / 10000 : ℝ) * (m ^ 2 / k) - k ^ 3 / 3 := by
        suffices hmul : 0 ≤ k * ((11319 / 10000 : ℝ) * (M ^ 2 / k) - k ^ 3 / 3 - 8 / 3) by
          nlinarith only [hmul, hk_pos, hm2_ge]
        have hid : k * ((11319 / 10000 : ℝ) * (M ^ 2 / k) - k ^ 3 / 3 - 8 / 3) =
            (280857705530991 / 10000000000000000 : ℝ) +
            d * ((80918614904663 / 50000000000000 : ℝ) - (88971523841 / 1000000000000 : ℝ) * d - d ^ 3 / 3) +
            (43 / 75 : ℝ) * d ^ 3 := by
          dsimp [M]; field_simp [ne_of_gt hk_pos]; rw [show k = 43 / 100 - d by linarith only [hd_def]]; ring
        rw [hid]
        have hd2 : d ^ 2 ≤ 1 := by nlinarith only [hd0, hd_lt]
        have hq : 0 ≤ (80918614904663 / 50000000000000 : ℝ) - (88971523841 / 1000000000000 : ℝ) * d - d ^ 3 / 3 := by
          nlinarith only [hd0, hd_lt, hd2]
        have h1 := mul_nonneg hd0 hq
        have h2 : 0 ≤ (43 / 75 : ℝ) * d ^ 3 := by positivity
        linarith only [h1, h2]
      have hEnd1 : (8 / 3 : ℝ) ≤ (10142 / 10000 : ℝ) * (m ^ 2 / k) + (472 / 1000 : ℝ) * (149 / 100 : ℝ) * k * m - k ^ 3 / 3 := by
        suffices hmul : 0 ≤ k * ((10142 / 10000 : ℝ) * (M ^ 2 / k) + (7032 / 10000 : ℝ) * k * M - k ^ 3 / 3 - 8 / 3) by
          have h1 : (7032 / 10000 : ℝ) * k * M ≤ (472 / 1000 : ℝ) * (149 / 100 : ℝ) * k * m := by
            have hkm : 0 ≤ k * m := mul_nonneg hk_pos.le (le_trans hM_pos.le hm_lin)
            have hkm_le : k * M ≤ k * m := mul_le_mul_of_nonneg_left hm_lin hk_pos.le
            nlinarith only [hkm_le, hkm, hct_c1]
          nlinarith only [hmul, hk_pos, hm2_ge, h1]
        have hid : k * ((10142 / 10000 : ℝ) * (M ^ 2 / k) + (7032 / 10000 : ℝ) * k * M - k ^ 3 / 3 - 8 / 3) =
            (189228798480919 / 5000000000000000 : ℝ) + (26364094857767 / 25000000000000 : ℝ) * d +
            d ^ 2 * ((451453769031 / 500000000000 : ℝ) - d ^ 2 / 3) + (8365103 / 37500000 : ℝ) * d ^ 3 := by
          dsimp [M]; field_simp [ne_of_gt hk_pos]; rw [show k = 43 / 100 - d by linarith only [hd_def]]; ring
        rw [hid]
        have hq : 0 ≤ (451453769031 / 500000000000 : ℝ) - d ^ 2 / 3 := by nlinarith only [hd0, hd_lt]
        have h1 := mul_nonneg (sq_nonneg d) hq
        have h2 : 0 ≤ (189228798480919 / 5000000000000000 : ℝ) + (26364094857767 / 25000000000000 : ℝ) * d +
            (8365103 / 37500000 : ℝ) * d ^ 3 := by positivity
        linarith only [h1, h2]
      have hconv : (8 / 3 : ℝ) ≤ ((11319 / 10000 : ℝ) * (1 - θ) + (10142 / 10000 : ℝ) * θ) * (m ^ 2 / k) +
          (472 / 1000 : ℝ) * (149 / 100 : ℝ) * θ * k * m - k ^ 3 / 3 := by
        have h1 : (1 - θ) * (8 / 3 : ℝ) + θ * (8 / 3 : ℝ) = 8 / 3 := by ring
        nlinarith only [hEnd0, hEnd1, hθ0, hθ1, h1]
      exact hfinish (8 / 3) hξ_ub hconv

/-- Subcase 4A(iv): `k ∈ (0, 0.48]`, `ξ0 ∈ (0.25, 1/3)`, `λ ∈ [0, 0.25)` using direct `Q(θ X_M)`. -/
private lemma sub4A_case_iv {γ0 k ξ0 lam S1 S2 XM h0 : ℝ}
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 33 / 100) (hk_pos : 0 < k) (hk_le : k ≤ 48 / 100)
    (hξ_lo : (1 / 4 : ℝ) < ξ0) (hξ_lt : ξ0 < 1 / 3)
    (hlam0 : 0 ≤ lam) (hlam_lt : lam < 1 / 4)
    (hS1_lo : 2 * (1 - lam) * k * γ0 * (1 - ((1 - lam) * k * γ0) ^ 2 / 6) ≤ S1)
    (hS1_hi : S1 ≤ 2 * (1 - lam) * k * γ0)
    (hS2_lo : 2 * lam * k * γ0 * (1 - (lam * k * γ0) ^ 2 / 6) ≤ S2)
    (hS2_hi : S2 ≤ 2 * lam * k * γ0)
    (hXM_lo : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 ≤ XM)
    (hXM_hi : XM ≤ k * γ0 / √3)
    (hXM_beta : ξ0 > 3 / 10 → lam > 2 / 10 → (479 / 1000 : ℝ) * (13 / 10 + (4 / 10 : ℝ) * k) ^ 2 * γ0 ^ 2 ≤ XM)
    (hh0 : 0 ≤ h0) (hhM : h0 ≤ XM) :
    (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 ≤
      √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) - 2 * k * γ0 := by
  rcases le_or_gt lam (2 / 10 : ℝ) with hlam20 | hlam20
  · exact sub4A_iv_small_lam hγ0_pos hγ0_le hk_pos hk_le hξ_lo hξ_lt hlam0 hlam20
      hS1_lo hS1_hi hS2_lo hS2_hi hXM_lo hXM_hi hh0 hhM
  · exact sub4A_iv_mid_lam hγ0_pos hγ0_le hk_pos hk_le hξ_lo hξ_lt hlam20 hlam_lt
      hS1_lo hS1_hi hS2_lo hS2_hi hXM_lo hXM_hi (fun hξ30 => hXM_beta hξ30 hlam20) hh0 hhM

set_option maxHeartbeats 400000 in
/-- Complete **Subcase 4A** (`V`-tree regime) of Theorem 5.5 Part 2. -/
lemma pairing2_region4_sub4A {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ0 : 0 < Δ) (hΔ90 : Δ < 9 / 10)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hα26 : α < 26 / 100) (hβ40 : β < 4 / 10) (hα_half : β / 2 < α)
    (hU : InOtildeOne U) (hV : InOtildeOne V) (hU1 : 0 < U.2) (hU2 : U.2 < Δ)
    (hVtree : Mfunc (α + U.2) (β + (Δ - U.2)) ≤
      (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) *
        √(1 - (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) ^ 2 / 16) / (2 * √3) -
      (2 * Real.sin (U.2 / 2) + 2 * Real.sin ((Δ - U.2) / 2)) ^ 2 / 8) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  set Δ1 := U.2 with hΔ1_def
  set Δ2 := Δ - U.2 with hΔ2_def
  set γ0 := (α + β) / 2 with hγ0_def
  set σ := (β - α) / 2 with hσ_def
  have hγ0_pos : 0 < γ0 := by linarith
  have hγ0_le : γ0 ≤ 33 / 100 := by linarith
  set ξ0 := σ / γ0 with hξ0_def
  have hξ0 : 0 ≤ ξ0 := div_nonneg (by linarith) hγ0_pos.le
  have hξ_lt : ξ0 < 1 / 3 := by rw [hξ0_def, div_lt_div_iff₀ hγ0_pos (by norm_num)]; linarith
  have hα_eq : α = (1 - ξ0) * γ0 := by rw [hξ0_def]; field_simp [ne_of_gt hγ0_pos]; rw [hγ0_def, hσ_def]; ring
  have hβ_eq : β = (1 + ξ0) * γ0 := by rw [hξ0_def]; field_simp [ne_of_gt hγ0_pos]; rw [hγ0_def, hσ_def]; ring
  have hc_ub : c064 α + c064 β ≤ (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 := by
    have ha := c064_le_cube hα0 (by linarith)
    have hb := c064_le_cube (by linarith) hβ40.le
    conv_rhs at ha => rw [hα_eq]
    conv_rhs at hb => rw [hβ_eq]
    have hid : ((1 - ξ0) * γ0) ^ 3 + ((1 + ξ0) * γ0) ^ 3 = (2 + 6 * ξ0 ^ 2) * γ0 ^ 3 := by ring
    linarith only [ha, hb, hid]
  set k := Δ / (2 * γ0) with hk_def
  have hk_pos : 0 < k := div_pos hΔ0 (by positivity)
  have hkg0 : 0 < k * γ0 := mul_pos hk_pos hγ0_pos
  have hΔ_eq : Δ = 2 * k * γ0 := by rw [hk_def]; field_simp [ne_of_gt hγ0_pos]
  set lam := Δ2 / Δ with hlam_def
  have hlam0 : 0 < lam := div_pos (by linarith) hΔ0
  have hlam1 : lam < 1 := (div_lt_one hΔ0).mpr (by linarith)
  have hΔ1_eq : Δ1 = 2 * (1 - lam) * k * γ0 := by rw [hlam_def, hΔ2_def, hΔ_eq]; field_simp [ne_of_gt hΔ0]; ring
  have hΔ2_eq : Δ2 = 2 * lam * k * γ0 := by rw [hlam_def, hΔ_eq]; field_simp [ne_of_gt hΔ0]
  set S1 := 2 * Real.sin (Δ1 / 2) with hS1_def
  set S2 := 2 * Real.sin (Δ2 / 2) with hS2_def
  set S := S1 + S2 with hS_def
  set XM := Mfunc (α + Δ1) (β + Δ2) with hXM_def
  have hS1_nn : 0 ≤ S1 := by
    rw [hS1_def]; exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))
  have hS2_nn : 0 ≤ S2 := by
    rw [hS2_def]; exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))
  have hS1_abs : 2 * |Real.sin (Δ1 / 2)| = S1 := by
    rw [hS1_def, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
  have hS2_abs : 2 * |Real.sin (Δ2 / 2)| = S2 := by
    rw [hS2_def, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
  have h1ml_kg_nn : 0 ≤ (1 - lam) * k * γ0 := by
    have : 0 ≤ (1 - lam) * (k * γ0) := mul_nonneg (by linarith) hkg0.le; linarith
  have hS1_lo : 2 * (1 - lam) * k * γ0 * (1 - ((1 - lam) * k * γ0) ^ 2 / 6) ≤ S1 := by
    rw [hS1_def, hΔ1_eq, show 2 * (1 - lam) * k * γ0 / 2 = (1 - lam) * k * γ0 by ring]
    have h := sub_cube_le_sin (x := (1 - lam) * k * γ0) h1ml_kg_nn
    linarith
  have hS1_hi : S1 ≤ 2 * (1 - lam) * k * γ0 := by
    rw [hS1_def, hΔ1_eq, show 2 * (1 - lam) * k * γ0 / 2 = (1 - lam) * k * γ0 by ring]
    linarith [sin_le_self_nonneg (x := (1 - lam) * k * γ0) h1ml_kg_nn]
  have hS2_lo : 2 * lam * k * γ0 * (1 - (lam * k * γ0) ^ 2 / 6) ≤ S2 := by
    rw [hS2_def, hΔ2_eq, show 2 * lam * k * γ0 / 2 = lam * k * γ0 by ring]
    have h := sub_cube_le_sin (x := lam * k * γ0) (by positivity)
    linarith
  have hS2_hi : S2 ≤ 2 * lam * k * γ0 := by
    rw [hS2_def, hΔ2_eq, show 2 * lam * k * γ0 / 2 = lam * k * γ0 by ring]
    linarith [sin_le_self_nonneg (x := lam * k * γ0) (by positivity)]
  have hS_hi : S ≤ 2 * k * γ0 := by linarith
  have hS_lo : 2 * k * γ0 * (1 - k ^ 2 * γ0 ^ 2 / 6) ≤ S := by
    have htri : 2 * Real.sin (Δ / 2) ≤ S := by
      rw [hS_def, hS1_def, hS2_def, show Δ / 2 = Δ1 / 2 + Δ2 / 2 by linarith, Real.sin_add]
      have h1 : 0 ≤ Real.sin (Δ1 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
      have h2 : 0 ≤ Real.sin (Δ2 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
      nlinarith only [h1, h2, Real.cos_le_one (Δ1 / 2), Real.cos_le_one (Δ2 / 2)]
    have hs := sub_cube_le_sin (x := k * γ0) (by positivity)
    rw [hΔ_eq, show 2 * k * γ0 / 2 = k * γ0 by ring] at htri; linarith
  have hS_pos : 0 < S := by
    have hkg : k * γ0 < 45 / 100 := by linarith
    have h1 : 0 < 1 - (k * γ0) ^ 2 / 6 := by nlinarith only [hkg, hkg0]
    have hS' : 2 * (k * γ0) * (1 - (k * γ0) ^ 2 / 6) ≤ S := by
      convert hS_lo using 1; ring
    nlinarith only [hS', h1, hkg0]
  have hXM_hi : XM ≤ k * γ0 / √3 := by
    have h1 : √(1 - S ^ 2 / 16) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg S]
    have hrt3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : S * √(1 - S ^ 2 / 16) / (2 * √3) ≤ k * γ0 / √3 := by
      rw [div_le_div_iff₀ (by positivity) hrt3]
      have hprod : S * √(1 - S ^ 2 / 16) ≤ 2 * k * γ0 := by nlinarith only [h1, hS_hi, hS_pos]
      nlinarith only [hprod, hrt3]
    have h3 : 0 ≤ S ^ 2 / 8 := by positivity
    linarith [hVtree]
  have hXM_lo : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2) ≤ XM := by
    have hw_eq : (α + Δ1 + (β + Δ2)) / 2 = (1 + k) * γ0 := by
      have h1 : (α + Δ1 + (β + Δ2)) / 2 = (α + β) / 2 + Δ / 2 := by rw [hΔ1_def, hΔ2_def]; ring
      linarith only [h1, hγ0_def, hΔ_eq]
    have hw_le : (1 + k) * γ0 ≤ 78 / 100 := by linarith
    have hM_sec := (lem_B_1_M_dual.1 (α + Δ1) (β + Δ2) (by linarith) (by linarith [Real.pi_gt_three])
      (by linarith) (by linarith [Real.pi_gt_three])).2 (by rw [hw_eq]; linarith [Real.pi_gt_three])
    rw [hw_eq, ← hXM_def] at hM_sec
    have hrew : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 * (1 + (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2) =
        (1 / 2 : ℝ) * ((1 + k) * γ0) ^ 2 * (1 + (5 / 12 : ℝ) * ((1 + k) * γ0) ^ 2) := by ring
    rw [hrew]
    exact le_trans (sec_sub_one_ge_quartic (by positivity) hw_le) hM_sec
  have hQ_raw := pairing2_Q_bound (α := α) (β := β) hΔ0 hU hV hU1 hU2
  dsimp only at hQ_raw
  rw [← hΔ1_def, ← hΔ2_def, hS1_abs, hS2_abs, ← hXM_def] at hQ_raw
  set h0 := min (U.1 - 1) XM with hh0_def
  have hh0 : 0 ≤ h0 := le_min (sub_nonneg.mpr hU) (Mfunc_nonneg _ _)
  have hhM : h0 ≤ XM := min_le_right _ _
  have hQ0 : √(h0 ^ 2 + (1 + h0) * S1 ^ 2) + √(h0 ^ 2 + (1 + h0) * S2 ^ 2) + (XM - h0) ≤ pairing2Len Δ α β U V := by
    rcases le_or_gt (U.1 - 1) XM with hle | hgt
    · rw [hh0_def, min_eq_left hle]; rw [max_eq_right (by linarith)] at hQ_raw; exact hQ_raw
    · rw [hh0_def, min_eq_right hgt.le, sub_self, add_zero]
      have hs1 : √(XM ^ 2 + (1 + XM) * S1 ^ 2) ≤ √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * S1 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hgt, Mfunc_nonneg (α + Δ1) (β + Δ2), sq_nonneg S1])
      have hs2 : √(XM ^ 2 + (1 + XM) * S2 ^ 2) ≤ √((U.1 - 1) ^ 2 + (1 + (U.1 - 1)) * S2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hgt, Mfunc_nonneg (α + Δ1) (β + Δ2), sq_nonneg S2])
      have hmax0 : 0 ≤ max 0 (XM - (U.1 - 1)) := le_max_left _ _
      linarith
  have hmink0 : S * √(1 + XM + 4 * XM ^ 2 / S ^ 2) ≤ pairing2Len Δ α β U V := by
    have h1 := minkowski_sqrt_bound hh0 hS1_nn hS2_nn
    have h2 := vtree_min_at_XM hh0 hhM hS_pos (by linarith) hVtree
    rw [← hS_def] at h1; linarith
  -- Exhaust the 4 cases of Subcase 4A!
  rcases le_or_gt (48 / 100 : ℝ) k with hk48 | hk48
  · have h := sub4A_case_i_ii hγ0_pos hγ0_le hk_pos (by linarith) hξ0 hξ_lt hS_lo hS_hi hXM_lo hXM_hi (Or.inl hk48)
    linarith
  rcases le_or_gt ξ0 (1 / 4 : ℝ) with hξ25 | hξ25
  · have h := sub4A_case_i_ii hγ0_pos hγ0_le hk_pos (by linarith) hξ0 hξ_lt hS_lo hS_hi hXM_lo hXM_hi (Or.inr hξ25)
    linarith
  -- Now `k < 0.48` and `ξ0 ∈ (0.25, 1/3)`: helper bound `XM ≥ 1 - cos(β + Δ2) ≥ (479/1000) * (β + Δ2)²`!
  have hXM_cos : (479 / 1000 : ℝ) * (β + Δ2) ^ 2 ≤ XM := by
    have hdual : 1 - Real.cos (β + Δ2) ≤ XM := by
      simpa using Mfunc_ge_dual (α := α + Δ1) (β := β + Δ2) (lam := 0) (mu := 1)
        le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
    have hγ0_32 : γ0 < 32 / 100 := by nlinarith only [hβ_eq, hβ40, hξ25, hγ0_pos]
    have hbd_le : β + Δ2 ≤ 708 / 1000 := by
      have hkγ : k * γ0 < (48 / 100 : ℝ) * (32 / 100 : ℝ) := by nlinarith only [hk48, hk_pos, hγ0_pos, hγ0_32]
      have hΔ2_lt : Δ2 < 2 * (48 / 100 : ℝ) * (32 / 100 : ℝ) := by nlinarith only [hΔ2_eq, hlam1, hkγ, hkg0]
      linarith only [hβ40, hΔ2_lt]
    have h4 := cos_le_poly4 (x := β + Δ2) (by linarith only [hα0, hαβ, hU2, hΔ2_def])
    have hsq : (β + Δ2) ^ 2 ≤ (708 / 1000 : ℝ) ^ 2 := by nlinarith only [hbd_le, hα0, hαβ, hU2, hΔ2_def]
    nlinarith only [hdual, h4, hsq, sq_nonneg (β + Δ2)]
  rcases le_or_gt (1 / 4 : ℝ) lam with hlam25 | hlam25
  · have h := sub4A_case_iii hγ0_pos hγ0_le hk_pos hk48.le hξ25 hξ_lt hS_lo hS_hi hXM_hi (fun ξm hξm0 hξmle => by
      have h1 : (1 + ξm + k / 2) * γ0 ≤ β + Δ2 := by
        have hlk : k / 2 * γ0 ≤ 2 * lam * (k * γ0) := by nlinarith only [hlam25, hkg0]
        rw [hβ_eq, hΔ2_eq]; nlinarith only [hξmle, hγ0_pos, hlk]
      have hsq : ((1 + ξm + k / 2) * γ0) ^ 2 ≤ (β + Δ2) ^ 2 := by
        nlinarith only [h1, show 0 ≤ (1 + ξm + k / 2) * γ0 by positivity]
      nlinarith only [hXM_cos, hsq])
    linarith only [hc_ub, hmink0, h, hΔ_eq]
  · have hXM_lo_s : (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 ≤ XM := by
      have hnn : 0 ≤ (5 / 12 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 := by positivity
      nlinarith only [hXM_lo, hnn, show 0 ≤ (1 / 2 : ℝ) * (1 + k) ^ 2 * γ0 ^ 2 by positivity]
    have h := sub4A_case_iv hγ0_pos hγ0_le hk_pos hk48.le hξ25 hξ_lt hlam0.le hlam25
      hS1_lo hS1_hi hS2_lo hS2_hi hXM_lo_s hXM_hi (fun hξ30 hlam20 => by
        have h1 : (13 / 10 + (4 / 10 : ℝ) * k) * γ0 ≤ β + Δ2 := by
          have hlk : (4 / 10 : ℝ) * (k * γ0) ≤ 2 * lam * (k * γ0) := by nlinarith only [hlam20, hkg0]
          rw [hβ_eq, hΔ2_eq]; nlinarith only [hξ30, hγ0_pos, hlk]
        have hsq : ((13 / 10 + (4 / 10 : ℝ) * k) * γ0) ^ 2 ≤ (β + Δ2) ^ 2 := by
          nlinarith only [h1, show 0 ≤ (13 / 10 + (4 / 10 : ℝ) * k) * γ0 by positivity]
        nlinarith only [hXM_cos, hsq]) hh0 hhM
    linarith only [hc_ub, hQ0, h, hΔ_eq]

end MPSHorseshoe.Proofs
end
