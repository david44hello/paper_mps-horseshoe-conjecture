/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.Auxiliary
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic

/-!
# Radial maps
-/

@[expose] public section

namespace MPSHorseshoe.Planar

/-- Radial pushout: the disk of radius `t` is stretched to radius `ρ`, the ring between `t` and `ρ` goes to the circle
    of radius `ρ`, and nothing outside moves. -/
noncomputable def pushOut (ρ t : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ t then (ρ / t) • z else if ‖z‖ ≤ ρ then (ρ / ‖z‖) • z else z

/-- Coordinate expansion of the squared distance between two real scalar multiples. -/
private theorem radial_sq_norm_smul_sub (a b : ℝ) (u v : ℂ) :
    ‖a • u - b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 -
        2 * a * b * (u.re * v.re + u.im * v.im) := by
  simp [Complex.sq_norm, Complex.normSq_apply] <;> ring

/-- A radial map `z ↦ g(‖z‖) z / ‖z‖` with `g` `c`-Lipschitz and `0 ≤ g(r) ≤ c r` is `c`-Lipschitz. -/
theorem lipschitz_radial {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hgle : ∀ r, 0 ≤ r → g r ≤ c * r) (hgL : ∀ r s, 0 ≤ r → 0 ≤ s → |g r - g s| ≤ c * |r - s|) :
    LipschitzWith (Real.toNNReal c) (fun z : ℂ => (g ‖z‖ / ‖z‖) • z) := by
  have hbound : ∀ z : ℂ, ‖(g ‖z‖ / ‖z‖) • z‖ ≤ c * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp
    have hn : ‖z‖ ≠ 0 := by
      intro h
      exact hz (norm_eq_zero.mp h)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hg0 _ (norm_nonneg z)) (norm_nonneg z))]
    have hcancel : (g ‖z‖ / ‖z‖) * ‖z‖ = g ‖z‖ := by
      field_simp [hn]
    rw [hcancel]
    exact hgle _ (norm_nonneg z)
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  simp only [Real.coe_toNNReal c hc, dist_eq_norm]
  by_cases hx : x = 0
  · subst x
    simpa only [smul_zero, zero_sub, norm_neg] using hbound y
  by_cases hy : y = 0
  · subst y
    simpa only [smul_zero, sub_zero] using hbound x
  have hnx : ‖x‖ ≠ 0 := by
    intro h
    exact hx (norm_eq_zero.mp h)
  have hny : ‖y‖ ≠ 0 := by
    intro h
    exact hy (norm_eq_zero.mp h)
  let u : ℂ := ‖x‖⁻¹ • x
  let v : ℂ := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    field_simp [hnx]
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    field_simp [hny]
  have hxu : ‖x‖ • u = x := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnx, one_smul]
  have hyv : ‖y‖ • v = y := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hny, one_smul]
  have hfx : (g ‖x‖ / ‖x‖) • x = g ‖x‖ • u := by
    dsimp only [u]
    rw [smul_smul, div_eq_mul_inv]
  have hfy : (g ‖y‖ / ‖y‖) • y = g ‖y‖ • v := by
    dsimp only [v]
    rw [smul_smul, div_eq_mul_inv]
  let d : ℝ := 1 - (u.re * v.re + u.im * v.im)
  have hd : 0 ≤ d := by
    have h := radial_sq_norm_smul_sub 1 1 u v
    simp only [one_smul, hu, hv, one_pow, one_mul] at h
    dsimp only [d]
    nlinarith only [h, sq_nonneg ‖u - v‖]
  have hformula : ∀ a b : ℝ,
      ‖a • u - b • v‖ ^ 2 = (a - b) ^ 2 + 2 * (a * b) * d := by
    intro a b
    rw [radial_sq_norm_smul_sub, hu, hv]
    dsimp only [d]
    ring
  have hprod : g ‖x‖ * g ‖y‖ ≤ c ^ 2 * (‖x‖ * ‖y‖) := by
    calc
      g ‖x‖ * g ‖y‖ ≤ (c * ‖x‖) * (c * ‖y‖) :=
        mul_le_mul (hgle _ (norm_nonneg x)) (hgle _ (norm_nonneg y))
          (hg0 _ (norm_nonneg y)) (mul_nonneg hc (norm_nonneg x))
      _ = c ^ 2 * (‖x‖ * ‖y‖) := by ring
  have hdiff : (g ‖x‖ - g ‖y‖) ^ 2 ≤ c ^ 2 * (‖x‖ - ‖y‖) ^ 2 := by
    have h := hgL ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)
    have hm :
        0 ≤ (c * |‖x‖ - ‖y‖| - |g ‖x‖ - g ‖y‖|) *
          (c * |‖x‖ - ‖y‖| + |g ‖x‖ - g ‖y‖|) :=
      mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg (mul_nonneg hc (abs_nonneg _)) (abs_nonneg _))
    calc
      (g ‖x‖ - g ‖y‖) ^ 2 = |g ‖x‖ - g ‖y‖| ^ 2 :=
        (sq_abs _).symm
      _ ≤ (c * |‖x‖ - ‖y‖|) ^ 2 := by
        nlinarith only [hm]
      _ = c ^ 2 * (‖x‖ - ‖y‖) ^ 2 := by
        rw [mul_pow, sq_abs]
  have hsq :
      ‖g ‖x‖ • u - g ‖y‖ • v‖ ^ 2 ≤ c ^ 2 * ‖x - y‖ ^ 2 := by
    calc
      ‖g ‖x‖ • u - g ‖y‖ • v‖ ^ 2 =
          (g ‖x‖ - g ‖y‖) ^ 2 + 2 * (g ‖x‖ * g ‖y‖) * d :=
        hformula _ _
      _ ≤ c ^ 2 * (‖x‖ - ‖y‖) ^ 2 +
          2 * (c ^ 2 * (‖x‖ * ‖y‖)) * d :=
        add_le_add hdiff
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (by norm_num)) hd)
      _ = c ^ 2 * ‖‖x‖ • u - ‖y‖ • v‖ ^ 2 := by
        rw [hformula]
        ring
      _ = c ^ 2 * ‖x - y‖ ^ 2 := by
        rw [hxu, hyv]
  rw [hfx, hfy]
  by_contra hnot
  have hlt : c * ‖x - y‖ < ‖g ‖x‖ • u - g ‖y‖ • v‖ :=
    lt_of_not_ge hnot
  have hnonneg : 0 ≤ c * ‖x - y‖ :=
    mul_nonneg hc (norm_nonneg _)
  have hsum : 0 < ‖g ‖x‖ • u - g ‖y‖ • v‖ + c * ‖x - y‖ := by
    linarith only [hlt, hnonneg]
  have hm := mul_pos (sub_pos.mpr hlt) hsum
  nlinarith only [hm, hsq]

/-- Taking maxima preserves a common bound on absolute differences. -/
private theorem radial_abs_max_sub_max_le {a b d e L : ℝ}
    (hab : |a - b| ≤ L) (hde : |d - e| ≤ L) :
    |max a d - max b e| ≤ L := by
  rcases abs_le.mp hab with ⟨hab₁, hab₂⟩
  rcases abs_le.mp hde with ⟨hde₁, hde₂⟩
  apply abs_le.mpr
  constructor
  · have h : max b e ≤ max a d + L := by
      apply max_le
      · linarith [le_max_left a d]
      · linarith [le_max_right a d]
    linarith
  · have h : max a d ≤ max b e + L := by
      apply max_le
      · linarith [le_max_left b e]
      · linarith [le_max_right b e]
    linarith

/-- Taking minima preserves a common bound on absolute differences. -/
private theorem radial_abs_min_sub_min_le {a b d e L : ℝ}
    (hab : |a - b| ≤ L) (hde : |d - e| ≤ L) :
    |min a d - min b e| ≤ L := by
  rcases abs_le.mp hab with ⟨hab₁, hab₂⟩
  rcases abs_le.mp hde with ⟨hde₁, hde₂⟩
  apply abs_le.mpr
  constructor
  · have h : min b e - L ≤ min a d := by
      apply le_min
      · linarith [min_le_left b e]
      · linarith [min_le_right b e]
    linarith
  · have h : min a d - L ≤ min b e := by
      apply le_min
      · linarith [min_le_left a d]
      · linarith [min_le_right a d]
    linarith

theorem lipschitz_pushOut {ρ t : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) :
    LipschitzWith (Real.toNNReal (ρ / t)) (pushOut ρ t) := by
  let c : ℝ := ρ / t
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    exact (le_div_iff₀ ht).2 (by simpa using htρ)
  have hc : 0 ≤ c := le_trans zero_le_one hc1
  have hct : c * t = ρ := by
    dsimp only [c]
    field_simp [ne_of_gt ht]
  have hscale : ∀ r : ℝ, 0 ≤ r → r ≤ c * r := by
    intro r hr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hr
  let g : ℝ → ℝ := fun r => max (min (c * r) ρ) r
  have hg0 : ∀ r, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    dsimp only [g]
    exact hr.trans (le_max_right _ _)
  have hgle : ∀ r, 0 ≤ r → g r ≤ c * r := by
    intro r hr
    dsimp only [g]
    exact max_le (min_le_left _ _) (hscale r hr)
  have hgL : ∀ r s, 0 ≤ r → 0 ≤ s →
      |g r - g s| ≤ c * |r - s| := by
    intro r s _ _
    have hlin : |c * r - c * s| ≤ c * |r - s| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    have hconst : |ρ - ρ| ≤ c * |r - s| := by
      simpa only [sub_self, abs_zero] using
        mul_nonneg hc (abs_nonneg (r - s))
    have hid : |r - s| ≤ c * |r - s| :=
      hscale _ (abs_nonneg _)
    change |max (min (c * r) ρ) r - max (min (c * s) ρ) s| ≤
      c * |r - s|
    exact radial_abs_max_sub_max_le
      (radial_abs_min_sub_min_le hlin hconst) hid
  have hL : LipschitzWith (Real.toNNReal c)
      (fun z : ℂ => (g ‖z‖ / ‖z‖) • z) :=
    lipschitz_radial hc hg0 hgle hgL
  have hEq : (fun z : ℂ => (g ‖z‖ / ‖z‖) • z) = pushOut ρ t := by
    funext z
    by_cases hz0 : z = 0
    · subst z
      simp [pushOut]
    have hn : ‖z‖ ≠ 0 := by
      intro h
      exact hz0 (norm_eq_zero.mp h)
    have hnorm : ‖z‖ ≤ c * ‖z‖ :=
      hscale _ (norm_nonneg _)
    by_cases hzt : ‖z‖ ≤ t
    · have hcr : c * ‖z‖ ≤ ρ := by
        calc
          c * ‖z‖ ≤ c * t := mul_le_mul_of_nonneg_left hzt hc
          _ = ρ := hct
      have hg : g ‖z‖ = c * ‖z‖ := by
        dsimp only [g]
        rw [min_eq_left hcr, max_eq_left hnorm]
      have hdiv : c * ‖z‖ / ‖z‖ = c := by
        field_simp [hn]
      simpa only [hg, hdiv, pushOut, hzt, ite_true, c]
    · by_cases hzρ : ‖z‖ ≤ ρ
      · have hρcr : ρ ≤ c * ‖z‖ := by
          calc
            ρ = c * t := hct.symm
            _ ≤ c * ‖z‖ :=
              mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hzt)) hc
        have hg : g ‖z‖ = ρ := by
          dsimp only [g]
          rw [min_eq_right hρcr, max_eq_left hzρ]
        simpa only [hg, pushOut, hzt, hzρ, ite_false, ite_true]
      · have hρn : ρ ≤ ‖z‖ := le_of_lt (lt_of_not_ge hzρ)
        have hg : g ‖z‖ = ‖z‖ := by
          dsimp only [g]
          exact max_eq_right ((min_le_right _ _).trans hρn)
        simpa only [hg, div_self hn, one_smul, pushOut, hzt, hzρ, ite_false]
  rw [hEq] at hL
  exact hL

end MPSHorseshoe.Planar
end
