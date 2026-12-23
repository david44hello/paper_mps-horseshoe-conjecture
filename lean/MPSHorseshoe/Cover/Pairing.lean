/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Metric
public import MPSHorseshoe.Planar.NervePaths
public import MPSHorseshoe.Planar.Crossing
public import MPSHorseshoe.Proofs.EndDualBase
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The crossing pairing can be avoided (Lemma B.7)

A compact connected set of the cover contains `(1, 0)` and `(1, Δ)` and meets the half-planes at the angles `-α` and
`Δ + β`. Then it contains two branch points of a tree of type Pairing 1 or Pairing 2 that is not longer than the set. In
the crossing case the paths from `(1, 0)` to the right half-plane and from `(1, Δ)` to the left half-plane are continued by
outward normal rays, and the crossing lemma gives a common point.
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs

/-- On a bounded part of the cover, points with near coordinates have small distance. -/
theorem exists_dExt_small (M Φ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ X Y : ℝ × ℝ,
    1 ≤ X.1 → X.1 ≤ M → |X.2| ≤ Φ → 1 ≤ Y.1 → Y.1 ≤ M → |Y.2| ≤ Φ → dist X Y ≤ δ → dExt X Y ≤ η := by
  let Z : Set (ℝ × ℝ) := Set.Icc 1 M ×ˢ Set.Icc (-Φ) Φ
  have hZ : IsCompact Z := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun P : (ℝ × ℝ) × (ℝ × ℝ) => dExt P.1 P.2) (Z ×ˢ Z) := by
    refine continuousOn_dExt.mono ?_
    rintro ⟨X, Y⟩ ⟨hX, hY⟩
    exact ⟨hX.1.1, hY.1.1⟩
  have hunif := (hZ.prod hZ).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, h⟩ := hunif η hη
  refine ⟨δ / 2, half_pos hδ, fun X Y hX1 hX2 hX3 hY1 hY2 hY3 hXY => ?_⟩
  have hXZ : X ∈ Z := ⟨⟨hX1, hX2⟩, abs_le.mp hX3⟩
  have hYZ : Y ∈ Z := ⟨⟨hY1, hY2⟩, abs_le.mp hY3⟩
  have hd : dist ((X, Y) : (ℝ × ℝ) × (ℝ × ℝ)) (X, X) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_right dist_nonneg, dist_comm]
    linarith
  have h1 := h (X, Y) ⟨hXZ, hYZ⟩ (X, X) ⟨hXZ, hXZ⟩ hd
  simp only [dExt_self, Real.dist_eq, sub_zero] at h1
  exact (le_abs_self _).trans h1.le

/-- The outward normal ray from a point of a supporting half-plane, up to the radius `S`. -/
theorem exists_ray {θ : ℝ} {P : ℝ × ℝ} (hP : InHalfPlaneExt θ P) {S : ℝ} (hS : P.1 ≤ S) :
    ∃ T : Set (ℝ × ℝ), IsCompact T ∧ IsConnected T ∧ P ∈ T ∧
      (∀ X ∈ T, X.1 ≤ S ∧ InHalfPlaneExt θ X ∧ ∃ τ : ℝ, 0 ≤ τ ∧
        X.1 * Real.cos (X.2 - θ) = P.1 * Real.cos (P.2 - θ) + τ ∧
        X.1 * Real.sin (X.2 - θ) = P.1 * Real.sin (P.2 - θ)) ∧
      ∃ e : ℝ, (S, e) ∈ T ∧ |e - θ| ≤ Real.pi / 2 * (P.1 / S) := by
  obtain ⟨hP1, hPang, hPcos⟩ := hP
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = P.1 * Real.cos (P.2 - θ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = P.1 * Real.sin (P.2 - θ) := ⟨_, rfl⟩
  rw [← hx] at hPcos
  have hS1 : 1 ≤ S := hP1.trans hS
  have hP0 : 0 < P.1 := by linarith
  have hxy : x ^ 2 + y ^ 2 = P.1 ^ 2 := by
    rw [hx, hy]
    nlinarith [Real.sin_sq_add_cos_sq (P.2 - θ)]
  let f : ℝ → ℝ × ℝ := fun u => (Real.sqrt (u ^ 2 + y ^ 2), θ + Real.arctan (y / u))
  have hf1 : ∀ u : ℝ, 0 < u → Real.sqrt (u ^ 2 + y ^ 2) = u * Real.sqrt (1 + (y / u) ^ 2) := by
    intro u hu
    have h : u ^ 2 + y ^ 2 = u ^ 2 * (1 + (y / u) ^ 2) := by field_simp
    rw [h, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  have hpos : ∀ u : ℝ, 0 < Real.sqrt (1 + (y / u) ^ 2) := fun u => Real.sqrt_pos.mpr (by positivity)
  have hfcos : ∀ u : ℝ, 0 < u → (f u).1 * Real.cos ((f u).2 - θ) = u := by
    intro u hu
    simp only [f]
    rw [add_sub_cancel_left, Real.cos_arctan, hf1 u hu, mul_assoc, mul_one_div_cancel (hpos u).ne', mul_one]
  have hfsin : ∀ u : ℝ, 0 < u → (f u).1 * Real.sin ((f u).2 - θ) = y := by
    intro u hu
    simp only [f]
    rw [add_sub_cancel_left, Real.sin_arctan, hf1 u hu]
    have h := (hpos u).ne'
    field_simp
  have hfang : ∀ u : ℝ, |(f u).2 - θ| < Real.pi / 2 := by
    intro u
    simp only [f]
    rw [add_sub_cancel_left, abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hSy : 0 ≤ S ^ 2 - y ^ 2 := by nlinarith [sq_nonneg x]
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, u₁ = Real.sqrt (S ^ 2 - y ^ 2) := ⟨_, rfl⟩
  have hu₁sq : u₁ ^ 2 = S ^ 2 - y ^ 2 := by rw [hu₁, Real.sq_sqrt hSy]
  have hxu : x ≤ u₁ := by
    rw [hu₁]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hfcont : ContinuousOn f (Set.Icc x u₁) := by
    refine ContinuousOn.prodMk (by fun_prop) ?_
    refine continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun u hu => by
      have : 1 ≤ u := hPcos.trans hu.1
      exact (lt_of_lt_of_le zero_lt_one this).ne'
  have hfx : f x = P := by
    apply Prod.ext
    · simp only [f]
      rw [hxy, Real.sqrt_sq hP0.le]
    · simp only [f]
      have h1 : y / x = Real.tan (P.2 - θ) := by
        rw [hx, hy, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hP0.ne']
      rw [h1, Real.arctan_tan (abs_lt.mp hPang).1 (abs_lt.mp hPang).2]
      ring
  have hfu : (f u₁).1 = S := by
    simp only [f]
    rw [hu₁sq, sub_add_cancel, Real.sqrt_sq (by linarith)]
  refine ⟨f '' Set.Icc x u₁, isCompact_Icc.image_of_continuousOn hfcont,
    (isConnected_Icc hxu).image f hfcont, ⟨x, ⟨le_rfl, hxu⟩, hfx⟩, ?_, (f u₁).2, ?_, ?_⟩
  · rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hu : 0 < u := by linarith
    have hcos := hfcos u hu
    refine ⟨?_, ⟨?_, hfang u, by rw [hcos]; linarith⟩, u - x, by linarith, ?_, ?_⟩
    · simp only [f]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    · simp only [f]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg y]
    · rw [hcos, ← hx]
      ring
    · rw [hfsin u hu, hy]
  · exact ⟨u₁, ⟨hxu, le_rfl⟩, by rw [← hfu]⟩
  · have hu : 0 < u₁ := by linarith
    have h1 := hfsin u₁ hu
    rw [hfu] at h1
    have h2 := Real.mul_abs_le_abs_sin (hfang u₁).le
    have hS0 : 0 < S := by linarith
    have h3 : |Real.sin ((f u₁).2 - θ)| = |y| / S := by
      rw [← h1, abs_mul, abs_of_pos hS0, mul_div_cancel_left₀ _ hS0.ne']
    have h4 : |y| ≤ P.1 := by
      apply abs_le_of_sq_le_sq _ hP0.le
      nlinarith [sq_nonneg x]
    rw [h3] at h2
    have h5 : |y| / S ≤ P.1 / S := div_le_div_of_nonneg_right h4 hS0.le
    have hpi := Real.pi_pos
    have h6 : |(f u₁).2 - θ| = Real.pi / 2 * (2 / Real.pi * |(f u₁).2 - θ|) := by
      field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (h2.trans h5) (by positivity)

/-- If the normal rays from `P₁` and `P₂` meet, then one of the two points lies in the other half-plane. -/
theorem mem_other_halfPlane {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {P₁ P₂ W : ℝ × ℝ} (hP₁ : InHalfPlaneExt θ₁ P₁)
    (hP₂ : InHalfPlaneExt θ₂ P₂) (hW₁ : InHalfPlaneExt θ₁ W) (hW₂ : InHalfPlaneExt θ₂ W) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (h1c : W.1 * Real.cos (W.2 - θ₁) = P₁.1 * Real.cos (P₁.2 - θ₁) + τ₁)
    (h1s : W.1 * Real.sin (W.2 - θ₁) = P₁.1 * Real.sin (P₁.2 - θ₁))
    (h2c : W.1 * Real.cos (W.2 - θ₂) = P₂.1 * Real.cos (P₂.2 - θ₂) + τ₂)
    (h2s : W.1 * Real.sin (W.2 - θ₂) = P₂.1 * Real.sin (P₂.2 - θ₂)) :
    InHalfPlaneExt θ₂ P₁ ∨ InHalfPlaneExt θ₁ P₂ := by
  obtain ⟨hP₁1, hP₁a, hP₁c⟩ := hP₁
  obtain ⟨hP₂1, hP₂a, hP₂c⟩ := hP₂
  have ha1 := abs_lt.mp hW₁.2.1
  have ha2 := abs_lt.mp hW₂.2.1
  have hb1 := abs_lt.mp hP₁a
  have hb2 := abs_lt.mp hP₂a
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ₂ - θ₁ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hδpi : δ < Real.pi := by linarith [ha1.1, ha1.2, ha2.1, ha2.2]
  have hc1 := Real.cos_le_one δ
  rcases le_total τ₁ τ₂ with h | h
  · left
    have hW : W.1 * Real.cos (W.2 - θ₂) =
        W.1 * Real.cos (W.2 - θ₁) * Real.cos δ + W.1 * Real.sin (W.2 - θ₁) * Real.sin δ := by
      have : W.2 - θ₂ = (W.2 - θ₁) - δ := by rw [hδ]; ring
      rw [this, Real.cos_sub]
      ring
    have hP : P₁.1 * Real.cos (P₁.2 - θ₂) =
        P₁.1 * Real.cos (P₁.2 - θ₁) * Real.cos δ + P₁.1 * Real.sin (P₁.2 - θ₁) * Real.sin δ := by
      have : P₁.2 - θ₂ = (P₁.2 - θ₁) - δ := by rw [hδ]; ring
      rw [this, Real.cos_sub]
      ring
    rw [h1c, h1s, h2c] at hW
    have hkey : 1 ≤ P₁.1 * Real.cos (P₁.2 - θ₂) := by
      have : τ₁ * Real.cos δ ≤ τ₂ := by nlinarith
      rw [hP]
      linarith
    refine ⟨hP₁1, ?_, hkey⟩
    rw [abs_lt]
    refine ⟨?_, by linarith⟩
    by_contra hcon
    push Not at hcon
    have hneg : Real.cos (θ₂ - P₁.2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have heq : Real.cos (P₁.2 - θ₂) = Real.cos (θ₂ - P₁.2) := by rw [← Real.cos_neg]; ring_nf
    rw [heq] at hkey
    have hP₁1' : 1 ≤ P₁.1 := hP₁1
    nlinarith
  · right
    have hW : W.1 * Real.cos (W.2 - θ₁) =
        W.1 * Real.cos (W.2 - θ₂) * Real.cos δ - W.1 * Real.sin (W.2 - θ₂) * Real.sin δ := by
      have : W.2 - θ₁ = (W.2 - θ₂) + δ := by rw [hδ]; ring
      rw [this, Real.cos_add]
      ring
    have hP : P₂.1 * Real.cos (P₂.2 - θ₁) =
        P₂.1 * Real.cos (P₂.2 - θ₂) * Real.cos δ - P₂.1 * Real.sin (P₂.2 - θ₂) * Real.sin δ := by
      have : P₂.2 - θ₁ = (P₂.2 - θ₂) + δ := by rw [hδ]; ring
      rw [this, Real.cos_add]
      ring
    rw [h2c, h2s, h1c] at hW
    have hkey : 1 ≤ P₂.1 * Real.cos (P₂.2 - θ₁) := by
      have : τ₂ * Real.cos δ ≤ τ₁ := by nlinarith
      rw [hP]
      linarith
    refine ⟨hP₂1, ?_, hkey⟩
    rw [abs_lt]
    refine ⟨by linarith, ?_⟩
    by_contra hcon
    push Not at hcon
    have hneg : Real.cos (P₂.2 - θ₁) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have hP₂1' : 1 ≤ P₂.1 := hP₂1
    nlinarith

/-- The distance of a point to a half-plane that contains it is zero. -/
theorem distHalfPlaneExt_eq_zero {θ : ℝ} {P : ℝ × ℝ} (hP : InHalfPlaneExt θ P) : distHalfPlaneExt θ P = 0 := by
  refine le_antisymm ?_ (distHalfPlaneExt_nonneg hP.1)
  have h := distHalfPlaneExt_le_of_mem hP.1 hP
  rwa [dExt_self] at h

/-- A tree of type Pairing 1 or Pairing 2 with branch points in the set `K` and contacts in `K` near the two half-planes,
    at most `ε` longer than `K`. The lengths are measured by any distance function `d` on `K` that is at most `dExt` for
    points whose distance is at most `r`. -/
theorem exists_pairing_near_of {Δ α β L ε r : ℝ} (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) (hminus : ∃ P ∈ K, InHalfPlaneExt (-α) P)
    (hplus : ∃ P ∈ K, InHalfPlaneExt (Δ + β) P) (hε : 0 < ε)
    {d : ℝ × ℝ → ℝ × ℝ → ℝ} (hself : ∀ X, d X X = 0) (hsymm : ∀ X Y, d X Y = d Y X)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z) (hr : 0 < r)
    (hle : ∀ x ∈ K, ∀ y ∈ K, dExt x y ≤ r → d x y ≤ dExt x y) :
    ∃ Pm ∈ K, ∃ Pp ∈ K, ∃ Y ∈ K, ∃ X ∈ K, distHalfPlaneExt (-α) Pm ≤ ε ∧ distHalfPlaneExt (Δ + β) Pp ≤ ε ∧
      (d (1, 0) Y + d Y Pm + d Y X + d (1, Δ) X + d X Pp ≤ L + ε ∨
       d (1, 0) Y + d (1, Δ) Y + d Y X + d X Pm + d X Pp ≤ L + ε) := by
  classical
  obtain ⟨Pm, hPm, hPmH⟩ := hminus
  obtain ⟨Pp, hPp, hPpH⟩ := hplus
  -- a box that contains `K`
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (f := fun X : ℝ × ℝ => X.1) continuous_fst.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (f := fun X : ℝ × ℝ => X.2) continuous_snd.continuousOn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 1 C₁ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
  have hKM : ∀ X ∈ K, X.1 ≤ M := fun X hX =>
    ((le_abs_self _).trans (hC₁ X hX)).trans (hM ▸ le_max_right _ _)
  have hKΦ : ∀ X ∈ K, |X.2| ≤ C₂ := fun X hX => hC₂ X hX
  obtain ⟨η, hη0, hη, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ 2 * η ≤ r :=
    ⟨min (ε / 8) (r / 2), by positivity, min_le_left _ _, by linarith [min_le_right (ε / 8) (r / 2)]⟩
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_dExt_small M (C₂ + 1) hη0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min η 1) (δ₀ / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδη : δ ≤ η := hδ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδδ : δ ≤ δ₀ / 2 := hδ ▸ min_le_right _ _
  obtain ⟨n, U, w, hUc, hUne, hUK', hw, hwδ, hdiam, hsum⟩ := hcov δ hδ0
  have hUK : ∀ i, U i ⊆ K := fun i => hUK' ▸ Set.subset_iUnion U i
  have hG : (nerveGraph U).Connected :=
    nerveGraph_connected (fun i => (hUc i).isClosed) hUne (hUK'.symm ▸ hconn)
  choose c hc using hUne
  have hdiam' : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i := fun i x hx y hy =>
    (hle x (hUK i hx) y (hUK i hy) ((hdiam i x hx y hy).trans (by linarith [hwδ i]))).trans (hdiam i x hx y hy)
  -- small convex boxes around the pieces
  let V : Fin n → Set (ℝ × ℝ) := fun i => Metric.closedBall (c i) (w i) ∩ (Set.Icc 1 M ×ˢ Set.univ)
  have hUdist : ∀ i, ∀ X ∈ U i, ∀ Y ∈ U i, dist X Y ≤ w i := by
    intro i X hX Y hY
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · exact (abs_rad_sub_le_dExt (hIn X (hUK i hX)) (hIn Y (hUK i hY))).trans (hdiam i X hX Y hY)
    · rw [abs_sub_comm]
      exact (abs_angle_sub_le_dExt (hIn X (hUK i hX)) (hIn Y (hUK i hY))).trans (hdiam i X hX Y hY)
  have hUV : ∀ i, U i ⊆ V i := by
    intro i X hX
    exact ⟨Metric.mem_closedBall.mpr (hUdist i X hX (c i) (hc i)), ⟨hIn X (hUK i hX), hKM X (hUK i hX)⟩, trivial⟩
  have hVc : ∀ i, IsCompact (V i) := fun i =>
    (isCompact_closedBall (c i) (w i)).inter_right (isClosed_Icc.prod isClosed_univ)
  have hVconn : ∀ i, IsConnected (V i) := by
    intro i
    refine ⟨⟨c i, hUV i (hc i)⟩, Convex.isPreconnected ?_⟩
    exact (convex_closedBall (c i) (w i)).inter ((convex_Icc 1 M).prod convex_univ)
  have hVU : ∀ i, ∀ W ∈ V i, ∀ X ∈ U i, InOtildeOne W ∧ dExt X W ≤ η := by
    intro i W hW X hX
    have hXK := hUK i hX
    have hcK := hUK i (hc i)
    have hW1 : dist W (c i) ≤ w i := Metric.mem_closedBall.mp hW.1
    have hW2 : 1 ≤ W.1 ∧ W.1 ≤ M := hW.2.1
    refine ⟨hW2.1, hsmall X W (hIn X hXK) (hKM X hXK) ((hKΦ X hXK).trans (by linarith)) hW2.1 hW2.2 ?_ ?_⟩
    · have h2 : |W.2 - (c i).2| ≤ w i := by
        have := (le_max_right _ _).trans ((Prod.dist_eq (x := W) (y := c i)).symm.le.trans hW1)
        rwa [Real.dist_eq] at this
      have h3 := hKΦ (c i) hcK
      have h4 := hwδ i
      calc |W.2| = |(W.2 - (c i).2) + (c i).2| := by ring_nf
        _ ≤ |W.2 - (c i).2| + |(c i).2| := abs_add_le _ _
        _ ≤ C₂ + 1 := by linarith
    · have h3 := dist_triangle X (c i) W
      have h4 := hUdist i X hX (c i) (hc i)
      rw [dist_comm (c i) W] at h3
      have h5 := hwδ i
      linarith
  have hnear : ∀ {θ : ℝ} {i : Fin n} {W X : ℝ × ℝ}, W ∈ V i → X ∈ U i → InHalfPlaneExt θ W →
      distHalfPlaneExt θ X ≤ η := by
    intro θ i W X hW hX hWH
    exact (distHalfPlaneExt_le_of_mem (hIn X (hUK i hX)) hWH).trans (hVU i W hW X hX).2
  have hzero : ∀ {θ : ℝ} {P : ℝ × ℝ}, InHalfPlaneExt θ P → distHalfPlaneExt θ P ≤ ε := by
    intro θ P hP
    rw [distHalfPlaneExt_eq_zero hP]
    exact hε.le
  have hηε : η ≤ ε := by linarith
  have hget : ∀ X ∈ K, ∃ i, X ∈ U i := fun X hX => Set.mem_iUnion.mp (hUK'.symm ▸ hX)
  obtain ⟨ia, hia⟩ := hget _ h1
  obtain ⟨ib, hib⟩ := hget _ hd
  obtain ⟨ip, hip⟩ := hget _ hPm
  obtain ⟨iq, hiq⟩ := hget _ hPp
  have hsum' : ∑ i, w i + 4 * δ ≤ L + ε := by linarith
  -- every point near the path from `(1, Δ)` to `Pm` can be the right contact
  have hnewq : ∀ (B : (nerveGraph U).Walk ib ip), B.support.Nodup → ∀ v ∈ B.support, ∀ W ∈ U v,
      distHalfPlaneExt (Δ + β) W ≤ ε →
      ∃ Pm ∈ K, ∃ Pp ∈ K, ∃ Y ∈ K, ∃ X ∈ K, distHalfPlaneExt (-α) Pm ≤ ε ∧ distHalfPlaneExt (Δ + β) Pp ≤ ε ∧
      (d (1, 0) Y + d Y Pm + d Y X + d (1, Δ) X + d X Pp ≤ L + ε ∨
       d (1, 0) Y + d (1, Δ) Y + d Y X + d X Pm + d X Pp ≤ L + ε) := by
    intro B hB v hv W hW hWd
    obtain ⟨Y, hY, X, hX, h⟩ := exists_pairing_new_end hself hsymm htri hUK (fun i => ⟨c i, hc i⟩) hw hwδ hdiam' hG
      hia hib hip B hB hv hW
    exact ⟨Pm, hPm, W, hUK v hW, Y, hY, X, hX, hzero hPmH, hWd, h.imp (fun h => h.trans hsum') (fun h => h.trans hsum')⟩
  -- every point near the path from `(1, 0)` to `Pp` can be the left contact
  have hnewp : ∀ (A : (nerveGraph U).Walk ia iq), A.support.Nodup → ∀ v ∈ A.support, ∀ W ∈ U v,
      distHalfPlaneExt (-α) W ≤ ε →
      ∃ Pm ∈ K, ∃ Pp ∈ K, ∃ Y ∈ K, ∃ X ∈ K, distHalfPlaneExt (-α) Pm ≤ ε ∧ distHalfPlaneExt (Δ + β) Pp ≤ ε ∧
      (d (1, 0) Y + d Y Pm + d Y X + d (1, Δ) X + d X Pp ≤ L + ε ∨
       d (1, 0) Y + d (1, Δ) Y + d Y X + d X Pm + d X Pp ≤ L + ε) := by
    intro A hA v hv W hW hWd
    obtain ⟨Y, hY, X, hX, h⟩ := exists_pairing_new_end hself hsymm htri hUK (fun i => ⟨c i, hc i⟩) hw hwδ hdiam' hG
      hib hia hiq A hA hv hW
    rcases h with h | h
    · refine ⟨W, hUK v hW, Pp, hPp, X, hX, Y, hY, hWd, hzero hPpH, Or.inl ?_⟩
      rw [hsymm X Y]
      linarith
    · refine ⟨W, hUK v hW, Pp, hPp, Y, hY, X, hX, hWd, hzero hPpH, Or.inr ?_⟩
      linarith
  rcases exists_pairing_or_paths hsymm htri hUK (fun i => ⟨c i, hc i⟩) hw hwδ hdiam' hG hia hib hip hiq with
    ⟨Y, hY, X, hX, h⟩ | ⟨A, B, hA, hB, hAB⟩
  · exact ⟨Pm, hPm, Pp, hPp, Y, hY, X, hX, hzero hPmH, hzero hPpH,
      h.imp (fun h => h.trans hsum') (fun h => h.trans hsum')⟩
  -- the crossing case
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = M + 4 * M / Δ := ⟨_, rfl⟩
  have hMS : M ≤ S := by
    rw [hS]
    have : 0 ≤ 4 * M / Δ := by positivity
    linarith
  have hS0 : 0 < S := by linarith
  have hSΔ : 4 * M ≤ S * Δ := by
    rw [hS, add_mul, div_mul_cancel₀ _ hΔ.ne']
    nlinarith
  obtain ⟨T₁, hT₁c, hT₁conn, hPT₁, hT₁, e₁, he₁, he₁'⟩ := exists_ray hPmH ((hKM Pm hPm).trans hMS)
  obtain ⟨T₂, hT₂c, hT₂conn, hPT₂, hT₂, e₂, he₂, he₂'⟩ := exists_ray hPpH ((hKM Pp hPp).trans hMS)
  have hangle : ∀ P ∈ K, Real.pi / 2 * (P.1 / S) < Δ / 2 := by
    intro P hP
    have h2 : P.1 / S ≤ M / S := div_le_div_of_nonneg_right (hKM P hP) hS0.le
    have h3 : M / S ≤ Δ / 4 := by
      rw [div_le_iff₀ hS0]
      linarith
    have h4 := Real.pi_lt_four
    have h5 := Real.pi_pos
    calc Real.pi / 2 * (P.1 / S) ≤ Real.pi / 2 * (Δ / 4) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ < Δ / 2 := by nlinarith
  have hend : e₁ < e₂ := by
    have h2 := (abs_le.mp he₁').2
    have h3 := (abs_le.mp he₂').1
    have h4 := hangle Pm hPm
    have h5 := hangle Pp hPp
    linarith
  have hunion : ∀ {i j : Fin n} (p : (nerveGraph U).Walk i j), IsCompact (⋃ v ∈ p.support, V v) := fun p =>
    (Set.toFinite {v | v ∈ p.support}).isCompact_biUnion fun v _ => hVc v
  have hstrip : ∀ {i j : Fin n} (p : (nerveGraph U).Walk i j), ∀ X ∈ ⋃ v ∈ p.support, V v, 1 ≤ X.1 ∧ X.1 ≤ S := by
    intro i j p X hX
    obtain ⟨v, -, hX⟩ := Set.mem_iUnion₂.mp hX
    exact ⟨hX.2.1.1, hX.2.1.2.trans hMS⟩
  have hKc : IsConnected ((⋃ v ∈ B.support, V v) ∪ T₁) :=
    IsConnected.union ⟨Pm, Set.mem_iUnion₂.mpr ⟨ip, B.end_mem_support, hUV ip hip⟩, hPT₁⟩
      (isConnected_walk_iUnion hVconn hUV B) hT₁conn
  have hLc : IsConnected ((⋃ v ∈ A.support, V v) ∪ T₂) :=
    IsConnected.union ⟨Pp, Set.mem_iUnion₂.mpr ⟨iq, A.end_mem_support, hUV iq hiq⟩, hPT₂⟩
      (isConnected_walk_iUnion hVconn hUV A) hT₂conn
  obtain ⟨W, hWK, hWL⟩ := crossing (a := 1) (b := S) (p := Δ) (e := e₁) (p' := 0) (e' := e₂)
    ((hunion B).union hT₁c) hKc ((hunion A).union hT₂c) hLc
    (fun X hX => hX.elim (hstrip B X) fun h => ⟨(hT₁ X h).2.1.1, (hT₁ X h).1⟩)
    (fun X hX => hX.elim (hstrip A X) fun h => ⟨(hT₂ X h).2.1.1, (hT₂ X h).1⟩)
    (Or.inl (Set.mem_iUnion₂.mpr ⟨ib, B.start_mem_support, hUV ib hib⟩)) (Or.inr he₁)
    (Or.inl (Set.mem_iUnion₂.mpr ⟨ia, A.start_mem_support, hUV ia hia⟩)) (Or.inr he₂) hΔ hend
  rcases hWK with hWK | hWK
  · obtain ⟨v, hv, hWv⟩ := Set.mem_iUnion₂.mp hWK
    rcases hWL with hWL | hWL
    · -- the two paths meet
      obtain ⟨u, hu, hWu⟩ := Set.mem_iUnion₂.mp hWL
      have h2 := sum_dist_le_of_disjoint_paths hsymm htri hUK hw hwδ hdiam' hia hib hip hiq A B hA hB hAB hu hv
        (hc u) (hc v)
      have h3 := (hVU u W hWu (c u) (hc u)).2
      have h4 := (hVU v W hWv (c v) (hc v)).2
      have hWO := (hVU u W hWu (c u) (hc u)).1
      have huK := hUK u (hc u)
      have hvK := hUK v (hc v)
      have h5 : d (c v) (c u) ≤ 2 * η := by
        have h8 := dExt_triangle (hIn _ hvK) hWO (hIn _ huK)
        rw [dExt_symm W (c u)] at h8
        have h9 : dExt (c v) (c u) ≤ 2 * η := by linarith
        exact (hle _ hvK _ huK (h9.trans hηr)).trans h9
      have h6 := htri _ hd _ hvK _ huK
      have h7 := htri _ hPm _ hvK _ huK
      refine ⟨Pm, hPm, Pp, hPp, c u, huK, c u, huK, hzero hPmH, hzero hPpH, Or.inr ?_⟩
      rw [hself, hsymm (c u) Pm, hsymm (c u) Pp]
      linarith
    · exact hnewq B hB v hv (c v) (hc v) ((hnear hWv (hc v) (hT₂ W hWL).2.1).trans hηε)
  · rcases hWL with hWL | hWL
    · obtain ⟨u, hu, hWu⟩ := Set.mem_iUnion₂.mp hWL
      exact hnewp A hA u hu (c u) (hc u) ((hnear hWu (hc u) (hT₁ W hWK).2.1).trans hηε)
    · -- the two rays meet
      obtain ⟨-, hW₁, τ₁, hτ₁, h1c, h1s⟩ := hT₁ W hWK
      obtain ⟨-, hW₂, τ₂, hτ₂, h2c, h2s⟩ := hT₂ W hWL
      rcases mem_other_halfPlane (by linarith) hPmH hPpH hW₁ hW₂ hτ₁ hτ₂ h1c h1s h2c h2s with h | h
      · exact hnewq B hB ip B.end_mem_support Pm hip (hzero h)
      · exact hnewp A hA iq A.end_mem_support Pp hiq (hzero h)

/-- The same for the path metric itself. -/
theorem exists_pairing_near {Δ α β L ε : ℝ} (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) (hminus : ∃ P ∈ K, InHalfPlaneExt (-α) P)
    (hplus : ∃ P ∈ K, InHalfPlaneExt (Δ + β) P) (hε : 0 < ε) :
    ∃ Pm ∈ K, ∃ Pp ∈ K, ∃ Y ∈ K, ∃ X ∈ K, distHalfPlaneExt (-α) Pm ≤ ε ∧ distHalfPlaneExt (Δ + β) Pp ≤ ε ∧
      (dExt (1, 0) Y + dExt Y Pm + dExt Y X + dExt (1, Δ) X + dExt X Pp ≤ L + ε ∨
       dExt (1, 0) Y + dExt (1, Δ) Y + dExt Y X + dExt X Pm + dExt X Pp ≤ L + ε) :=
  exists_pairing_near_of hΔ hα0 hβ0 hK hIn hconn hcov h1 hd hminus hplus hε (fun _ => dExt_self) dExt_symm
    (fun x hx y hy z hz => dExt_triangle (hIn x hx) (hIn y hy) (hIn z hz)) one_pos fun _ _ _ _ _ => le_rfl

/-- The two branch points with free contacts in the half-planes. -/
theorem exists_pairing12 {Δ α β L ε : ℝ} (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) (hminus : ∃ P ∈ K, InHalfPlaneExt (-α) P)
    (hplus : ∃ P ∈ K, InHalfPlaneExt (Δ + β) P) (hε : 0 < ε) :
    ∃ Y ∈ K, ∃ X ∈ K, pairing1Len Δ α β Y X ≤ L + ε ∨ pairing2Len Δ α β Y X ≤ L + ε := by
  obtain ⟨Pm, hPm, Pp, hPp, Y, hY, X, hX, hm, hp, h⟩ :=
    exists_pairing_near hΔ hα0 hβ0 hK hIn hconn hcov h1 hd hminus hplus (ε := ε / 3) (by positivity)
  have hYm := distHalfPlaneExt_triangle (θ := -α) (hIn Y hY) (hIn Pm hPm)
  have hXm := distHalfPlaneExt_triangle (θ := -α) (hIn X hX) (hIn Pm hPm)
  have hXp := distHalfPlaneExt_triangle (θ := Δ + β) (hIn X hX) (hIn Pp hPp)
  refine ⟨Y, hY, X, hX, h.imp (fun h => ?_) (fun h => ?_)⟩
  · unfold pairing1Len
    linarith
  · unfold pairing2Len
    linarith

/-- The distance to a half-plane is continuous on the cover. -/
theorem continuousOn_distHalfPlaneExt (θ : ℝ) :
    ContinuousOn (fun X : ℝ × ℝ => distHalfPlaneExt θ X) {X | InOtildeOne X} := by
  intro X₀ hX₀
  have h1 : ContinuousWithinAt (fun X : ℝ × ℝ => dExt X₀ X) {X | InOtildeOne X} X₀ :=
    continuousOn_dExt_snd X₀ hX₀ X₀ hX₀
  rw [Metric.continuousWithinAt_iff] at h1 ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h1 ε hε
  refine ⟨δ, hδ, fun X hX hd => ?_⟩
  have h2 := h hX hd
  rw [dExt_self, Real.dist_eq, sub_zero] at h2
  have h3 := (le_abs_self _).trans_lt h2
  have h4 := distHalfPlaneExt_triangle (θ := θ) hX₀ hX
  have h5 := distHalfPlaneExt_triangle (θ := θ) hX hX₀
  rw [dExt_symm X X₀] at h5
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Half-planes are closed: a point at distance zero belongs to it. -/
theorem inHalfPlaneExt_of_dist_le_zero {θ : ℝ} {X : ℝ × ℝ} (hX : InOtildeOne X) (h : distHalfPlaneExt θ X ≤ 0) :
    InHalfPlaneExt θ X := by
  let H : Set (ℝ × ℝ) := {Q | |Q.2 - θ| ≤ Real.pi / 2 ∧ 1 ≤ Q.1 * Real.cos (Q.2 - θ)}
  have hHcl : IsClosed H := by
    exact IsClosed.inter (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
      (isClosed_le continuous_const (continuous_fst.mul (Real.continuous_cos.comp (continuous_snd.sub continuous_const))))
  have hXH : X ∈ H := by
    rw [← hHcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hne : ((fun Q => dExt X Q) '' {Q : ℝ × ℝ | InHalfPlaneExt θ Q}).Nonempty :=
      ⟨_, (1, θ), halfPlane_mem_base θ, rfl⟩
    have hlt : sInf ((fun Q => dExt X Q) '' {Q : ℝ × ℝ | InHalfPlaneExt θ Q}) < ε := h.trans_lt hε
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQε⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨Q, ⟨hQ.2.1.le, hQ.2.2⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ((abs_rad_sub_le_dExt hX hQ.1).trans_lt hQε) ?_
    rw [abs_sub_comm]
    exact (abs_angle_sub_le_dExt hX hQ.1).trans_lt hQε
  refine ⟨hX, lt_of_le_of_ne hXH.1 fun heq => ?_, hXH.2⟩
  have h2 := hXH.2
  rw [← Real.cos_abs, heq, Real.cos_pi_div_two, mul_zero] at h2
  linarith

end MPSHorseshoe.Cover
end
