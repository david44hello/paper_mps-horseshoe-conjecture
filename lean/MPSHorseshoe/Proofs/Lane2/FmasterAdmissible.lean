/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Proofs.Lane2.TrigBounds

/-!
# Admissibility and Outward Breakpoints of `F_master` (Theorem 4.3)

100%-unconditional proof of Theorem 4.3 (`thm_4_3_Fmaster_admissible`), including:
- Exact outward brackets for `ψ_0`, `b_super`, `u_C`, and the unique common tangent `(ψ_a, ψ_b, m_ab)`;
- Exact 3-piece formula for `Fmaster`, concavity on `[0, ∞)`, and the least-concave-majorant
  universal property;
- Strict concavity of the Melzak–Ptolemy cherry barrier `melzakB` (`B'' < 0` on `(0, π/2]`)
  and verification of `(A1)–(A4)` (`AdmissibleW Fmaster`);
- Helper lemmas (`Fmaster_le_L031`, `phi064_concaveOn`, `Phi064_monotoneOn`) reused in
  Theorems 4.2, 8.1, and 8.2.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Exact Golden-Ratio Identities and Outward Brackets for `ψ_0`, `b_super`, `u_C` -/

lemma sin_psi0 : Real.sin psi0 = (Real.sqrt 5 - 1) / 2 := by
  unfold psi0
  have h5l := sqrt5_gt
  have h5u := sqrt5_lt
  exact Real.sin_arcsin (by linarith) (by linarith)

lemma psi0_mem : 0 < psi0 ∧ psi0 < Real.pi / 2 := by
  unfold psi0
  have h5l := sqrt5_gt
  have h5u := sqrt5_lt
  constructor
  · exact Real.arcsin_pos.2 (by linarith)
  · have h1 : (Real.sqrt 5 - 1) / 2 < 1 := by linarith
    have h2 : Real.arcsin ((Real.sqrt 5 - 1) / 2) < Real.arcsin 1 :=
      Real.arcsin_lt_arcsin (by linarith) h1 le_rfl
    simpa [Real.arcsin_one] using h2

lemma cos_psi0_sq : Real.cos psi0 ^ 2 = (Real.sqrt 5 - 1) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq psi0
  rw [sin_psi0] at h1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma cos_psi0_pos : 0 < Real.cos psi0 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [psi0_mem.1, Real.pi_pos], psi0_mem.2⟩

lemma inv_cos_psi0_sq : (1 / Real.cos psi0) ^ 2 = (Real.sqrt 5 + 1) / 2 := by
  have hpos := cos_psi0_pos
  have hsq := cos_psi0_sq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, hsq]
  have hne : (Real.sqrt 5 - 1) / 2 ≠ 0 := by linarith [sqrt5_gt]
  rw [div_eq_iff hne]
  nlinarith

lemma inv_cos_psi0_bounds : (12720196 / 10000000 : ℝ) < 1 / Real.cos psi0 ∧
    1 / Real.cos psi0 < (12720197 / 10000000 : ℝ) := by
  have hsq := inv_cos_psi0_sq
  have h5l := sqrt5_gt
  have h5u := sqrt5_lt
  have hpos : 0 < 1 / Real.cos psi0 := div_pos one_pos cos_psi0_pos
  constructor <;> nlinarith

lemma psi0_bounds_7 : (6662394 / 10000000 : ℝ) < psi0 ∧ psi0 < (6662395 / 10000000 : ℝ) := by
  have h5l : (223606797 / 100000000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5u : Real.sqrt 5 < (223606798 / 100000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsin := sin_psi0
  have hpi := pi_gt_31415926
  constructor
  · have h1 := sin_le_deg9 (x := (3331197 / 5000000 : ℝ)) (by norm_num)
    norm_num at h1
    have hlt : Real.sin (3331197 / 5000000 : ℝ) < Real.sin psi0 := by linarith
    have hlt' : (3331197 / 5000000 : ℝ) < psi0 := by
      by_contra hle; push Not at hle
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [psi0_mem.1]) (by linarith) hle
      linarith
    linarith
  · have h1 := sin_ge_deg11 (x := (1332479 / 2000000 : ℝ)) (by norm_num)
    norm_num at h1
    have hlt : Real.sin psi0 < Real.sin (1332479 / 2000000 : ℝ) := by linarith
    have hlt' : psi0 < (1332479 / 2000000 : ℝ) := by
      by_contra hge; push Not at hge
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (le_of_lt psi0_mem.2) hge
      linarith
    linarith

lemma psi0_bounds : (666239 / 1000000 : ℝ) < psi0 ∧ psi0 < (666240 / 1000000 : ℝ) := by
  have := psi0_bounds_7; constructor <;> linarith

lemma bSuper_bounds : (394219 / 1000000 : ℝ) < bSuper ∧ bSuper < (394220 / 1000000 : ℝ) := by
  unfold bSuper
  have h1 := psi0_bounds_7
  have h2 := inv_cos_psi0_bounds
  constructor <;> linarith

lemma uCap_bounds : (885780 / 1000000 : ℝ) < uCap ∧ uCap < (885781 / 1000000 : ℝ) := by
  unfold uCap
  have h1 := psi0_bounds_7
  have h2 := inv_cos_psi0_bounds
  unfold bSuper
  constructor <;> linarith

/-! ### Derivatives and Concavity of `g1Func` and `Phi0Func` -/

noncomputable def g1Deriv (ψ : ℝ) : ℝ :=
  2 - 4 * (Real.cos ψ - Real.cos (2 * ψ))

noncomputable def Phi0Deriv (ψ : ℝ) : ℝ :=
  if ψ ≤ psi0 then 2 - Real.sin ψ / Real.cos ψ ^ 2 else 1

lemma g1Func_hasDerivAt (ψ : ℝ) : HasDerivAt g1Func (g1Deriv ψ) ψ := by
  unfold g1Func g1Deriv
  have h1 : HasDerivAt (fun t => 2 * t) 2 ψ := by
    simpa using (hasDerivAt_id' ψ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin ψ) ψ := by
    have := (hasDerivAt_const ψ (1 : ℝ)).sub (Real.hasDerivAt_cos ψ)
    convert this using 1; ring
  have h3 : HasDerivAt (fun t => 4 * Real.sin t * (1 - Real.cos t))
      (4 * Real.cos ψ * (1 - Real.cos ψ) + 4 * Real.sin ψ * Real.sin ψ) ψ := by
    have ha : HasDerivAt (fun t => 4 * Real.sin t) (4 * Real.cos ψ) ψ :=
      (Real.hasDerivAt_sin ψ).const_mul (4 : ℝ)
    exact ha.mul h2
  have h4 := h1.sub h3
  convert h4 using 1
  have hcos2 : Real.cos (2 * ψ) = Real.cos ψ ^ 2 - Real.sin ψ ^ 2 := Real.cos_two_mul' ψ
  linarith

lemma g1Deriv_hasDerivAt (ψ : ℝ) :
    HasDerivAt g1Deriv (4 * Real.sin ψ * (1 - 4 * Real.cos ψ)) ψ := by
  unfold g1Deriv
  have h1 : HasDerivAt (fun t => Real.cos (2 * t)) (-Real.sin (2 * ψ) * 2) ψ := by
    have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 ψ := by
      convert (hasDerivAt_id' ψ).const_mul (2 : ℝ) using 1; ring
    exact (Real.hasDerivAt_cos (2 * ψ)).comp ψ hmul
  have h2 : HasDerivAt (fun t => 2 - 4 * (Real.cos t - Real.cos (2 * t)))
      (0 - 4 * (-Real.sin ψ - (-Real.sin (2 * ψ) * 2))) ψ :=
    (hasDerivAt_const ψ (2 : ℝ)).sub (((Real.hasDerivAt_cos ψ).sub h1).const_mul (4 : ℝ))
  convert h2 using 1
  have hsin2 : Real.sin (2 * ψ) = 2 * Real.sin ψ * Real.cos ψ := Real.sin_two_mul ψ
  linarith

lemma g1Deriv_strictAntiOn : StrictAntiOn g1Deriv (Set.Icc (0 : ℝ) (3 / 10 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x _ => (g1Deriv_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(g1Deriv_hasDerivAt x).deriv]
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_gt_31415926])
    have hcos : (9 / 10 : ℝ) < Real.cos x := by
      have hc := cos_ge_deg2 (le_of_lt hx.1)
      nlinarith [hx.1, hx.2]
    nlinarith

lemma g1Func_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) (3 / 10 : ℝ)) g1Func := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x _ => (g1Func_hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x _ => (g1Func_hasDerivAt x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(g1Func_hasDerivAt x).deriv, (g1Func_hasDerivAt y).deriv]
  exact g1Deriv_strictAntiOn.antitoneOn ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    ⟨le_of_lt hy.1, le_of_lt hy.2⟩ hxy

lemma Phi0Func_hasDerivAt {ψ : ℝ} (hψ : 0 ≤ ψ) : HasDerivAt Phi0Func (Phi0Deriv ψ) ψ := by
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) psi0, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 psi0_mem.2⟩
  have hLeft : ∀ t : ℝ, Real.cos t ≠ 0 →
      HasDerivAt (fun x => 2 * x - (1 / Real.cos x - 1)) (2 - Real.sin t / Real.cos t ^ 2) t := by
    intro t hne
    have h1 : HasDerivAt (fun x => 2 * x) 2 t := by
      convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x => 1 / Real.cos x) (-(-Real.sin t) / Real.cos t ^ 2) t := by
      convert (Real.hasDerivAt_cos t).inv hne using 1
      ext x; simp [one_div]
    have h3 := h1.sub (h2.sub_const 1)
    convert h3 using 1; ring
  have hRight : ∀ t : ℝ, HasDerivAt (fun x => bSuper + x) 1 t := by
    intro t
    convert (hasDerivAt_const t bSuper).add (hasDerivAt_id' t) using 1; ring
  by_cases hlt : ψ < psi0
  · have hEq : Phi0Func =ᶠ[nhds ψ] (fun x => 2 * x - (1 / Real.cos x - 1)) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      simp [Phi0Func, le_of_lt hx]
    have hd := (hLeft ψ (ne_of_gt (hcos_pos ψ ⟨hψ, le_of_lt hlt⟩))).congr_of_eventuallyEq hEq
    simpa [Phi0Deriv, le_of_lt hlt] using hd
  · by_cases hgt : psi0 < ψ
    · have hEq : Phi0Func =ᶠ[nhds ψ] (fun x => bSuper + x) := by
        filter_upwards [eventually_gt_nhds hgt] with x hx
        simp [Phi0Func, not_le.2 hx]
      have hd := (hRight ψ).congr_of_eventuallyEq hEq
      simpa [Phi0Deriv, not_le.2 hgt] using hd
    · have heq : ψ = psi0 := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      subst heq
      have hderivEq : 2 - Real.sin psi0 / Real.cos psi0 ^ 2 = 1 := by
        rw [sin_psi0, cos_psi0_sq, div_self (by linarith [sqrt5_gt])]; norm_num
      have hValEq : 2 * psi0 - (1 / Real.cos psi0 - 1) = bSuper + psi0 := by
        unfold bSuper; ring
      have hWLeft : HasDerivWithinAt Phi0Func 1 (Set.Iic psi0) psi0 := by
        have h1 := (hLeft psi0 (ne_of_gt cos_psi0_pos)).hasDerivWithinAt (s := Set.Iic psi0)
        rw [hderivEq] at h1
        exact h1.congr (fun x hx => by simp only [Phi0Func, Set.mem_Iic.1 hx, ↓reduceIte])
          (by simp only [Phi0Func, le_rfl, ↓reduceIte])
      have hWRight : HasDerivWithinAt Phi0Func 1 (Set.Ici psi0) psi0 := by
        have h1 := (hRight psi0).hasDerivWithinAt (s := Set.Ici psi0)
        refine h1.congr (fun x hx => ?_) (by simp only [Phi0Func, le_rfl, ↓reduceIte, hValEq])
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hlt'
        · simp only [Phi0Func, le_rfl, ↓reduceIte, hValEq]
        · simp only [Phi0Func, not_le.2 hlt', ↓reduceIte]
      have hFull : HasDerivAt Phi0Func 1 psi0 := by
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := psi0)]
        exact hWLeft.union hWRight
      simpa [Phi0Deriv, hderivEq] using hFull

lemma Phi0Deriv_hasDerivAt_left {ψ : ℝ} (h0 : 0 ≤ ψ) (hlt : ψ < psi0) :
    HasDerivAt (fun t => 2 - Real.sin t / Real.cos t ^ 2)
      (-(1 + Real.sin ψ ^ 2) / Real.cos ψ ^ 3) ψ := by
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_trans hlt psi0_mem.2⟩
  have hcos_ne : Real.cos ψ ≠ 0 := ne_of_gt hcos
  have hsq_ne : Real.cos ψ ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
  have h1 : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos ψ * (-Real.sin ψ)) ψ := by
    have := (Real.hasDerivAt_cos ψ).pow 2
    convert this using 1; ring
  have h2 := (hasDerivAt_const ψ (2 : ℝ)).sub ((Real.hasDerivAt_sin ψ).div h1 hsq_ne)
  convert h2 using 1
  have hcs := Real.cos_sq_add_sin_sq ψ
  field_simp
  nlinarith

lemma Phi0Deriv_strictAntiOn_Icc : StrictAntiOn Phi0Deriv (Set.Icc (0 : ℝ) psi0) := by
  have hAux : StrictAntiOn (fun t => 2 - Real.sin t / Real.cos t ^ 2) (Set.Icc (0 : ℝ) psi0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      have hcos : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 psi0_mem.2⟩)
      exact ((continuousAt_const.sub (Real.continuous_sin.continuousAt.div
        (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcos)))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(Phi0Deriv_hasDerivAt_left (le_of_lt hx.1) hx.2).deriv]
      have hcos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], lt_trans hx.2 psi0_mem.2⟩
      have hnum : 0 < 1 + Real.sin x ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) (pow_pos hcos 3)
  intro x hx y hy hxy
  simp only [Phi0Deriv, hx.2, hy.2, ↓reduceIte]
  exact hAux hx hy hxy

lemma Phi0Deriv_antitoneOn : AntitoneOn Phi0Deriv (Set.Ici (0 : ℝ)) := by
  have hAtPsi0 : Phi0Deriv psi0 = 1 := by
    simp only [Phi0Deriv, le_rfl, ↓reduceIte, sin_psi0, cos_psi0_sq,
      div_self (by linarith [sqrt5_gt] : (Real.sqrt 5 - 1) / 2 ≠ 0)]
    norm_num
  intro x hx y hy hxy
  by_cases hy0 : y ≤ psi0
  · exact Phi0Deriv_strictAntiOn_Icc.antitoneOn ⟨hx, le_trans hxy hy0⟩ ⟨hy, hy0⟩ hxy
  · by_cases hx0 : x ≤ psi0
    · have h1 := Phi0Deriv_strictAntiOn_Icc.antitoneOn ⟨hx, hx0⟩ ⟨le_of_lt psi0_mem.1, le_rfl⟩ hx0
      rw [hAtPsi0] at h1
      simp only [Phi0Deriv, hy0, ↓reduceIte]
      exact h1
    · simp only [Phi0Deriv, hx0, hy0, ↓reduceIte, le_rfl]

lemma Phi0Func_concaveOn : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Phi0Func := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun x hx => (Phi0Func_hasDerivAt hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (Phi0Func_hasDerivAt (le_of_lt hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  rw [(Phi0Func_hasDerivAt (le_of_lt hx)).deriv, (Phi0Func_hasDerivAt (le_of_lt hy)).deriv]
  exact Phi0Deriv_antitoneOn (le_of_lt hx) (le_of_lt hy) hxy

/-! ### Concave Tangent Upper-Bound Helper -/

lemma concave_le_tangent {f : ℝ → ℝ} {a b x0 x : ℝ}
    (hConc : ConcaveOn ℝ (Set.Icc a b) f)
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    {df : ℝ} (hDeriv : HasDerivAt f df x0) :
    f x ≤ f x0 + df * (x - x0) := by
  rcases eq_or_ne x x0 with rfl | hne
  · simp
  · have hSlope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        f x - f x0 ≤ (f (x0 + t * (x - x0)) - f x0) / t := by
      intro t ht
      have hconv := hConc.2 hx0 hx (by linarith [ht.2] : 0 ≤ 1 - t) (le_of_lt ht.1) (by ring)
      simp only [smul_eq_mul] at hconv
      have hpt : (1 - t) * x0 + t * x = x0 + t * (x - x0) := by ring
      rw [hpt] at hconv
      rw [le_div_iff₀ ht.1]
      linarith
    have hTend : Filter.Tendsto (fun t : ℝ => (f (x0 + t * (x - x0)) - f x0) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (df * (x - x0))) := by
      have hComp : HasDerivAt (fun t : ℝ => f (x0 + t * (x - x0))) (df * (x - x0)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x0 + t * (x - x0)) (x - x0) 0 := by
          convert (hasDerivAt_const (0 : ℝ) x0).add ((hasDerivAt_id' (0 : ℝ)).mul_const (x - x0)) using 1
          ring
        have hD0 : HasDerivAt f df (x0 + (0 : ℝ) * (x - x0)) := by simpa using hDeriv
        exact hD0.comp (0 : ℝ) hlin
      have hSlopeLim := hasDerivAt_iff_tendsto_slope.1 hComp
      have hFilter : Filter.Tendsto (slope (fun t => f (x0 + t * (x - x0))) 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (df * (x - x0))) :=
        hSlopeLim.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      refine hFilter.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hEv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        f x - f x0 ≤ (f (x0 + t * (x - x0)) - f x0) / t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
        with t ht0 ht1
      exact hSlope t ⟨ht0, ht1⟩
    have hLim := ge_of_tendsto hTend hEv
    linarith

lemma concaveIci_le_tangent {f : ℝ → ℝ} {x0 x : ℝ}
    (hConc : ConcaveOn ℝ (Set.Ici 0) f)
    (hx0 : 0 ≤ x0) (hx : 0 ≤ x)
    {df : ℝ} (hDeriv : HasDerivAt f df x0) :
    f x ≤ f x0 + df * (x - x0) := by
  have hSub : Set.Icc (0 : ℝ) (max x0 x) ⊆ Set.Ici 0 := fun _ h => h.1
  exact concave_le_tangent (hConc.subset hSub (convex_Icc _ _))
    ⟨hx0, le_max_left _ _⟩ ⟨hx, le_max_right _ _⟩ hDeriv

/-! ### Existence & Sharp Enclosure of the Unique Common Tangent `(ψ_a, ψ_b, m_ab)` -/

private lemma common_tangent_endpoint_derivs :
    (167459 / 100000 : ℝ) < g1Deriv (235603 / 1000000) ∧
    g1Deriv (58901 / 250000) < (16745891 / 10000000 : ℝ) ∧
    (167459 / 100000 : ℝ) < Phi0Deriv (301291 / 1000000) ∧
    Phi0Deriv (75323 / 250000) < (16745891 / 10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold g1Deriv
    have hc1 := cos_le_deg8 (x := (235603 / 1000000 : ℝ)) (by norm_num)
    have hc2 := cos_ge_deg10 (x := (235603 / 500000 : ℝ)) (by norm_num)
    norm_num at hc1 hc2 ⊢
    linarith
  · unfold g1Deriv
    have hc1 := cos_ge_deg10 (x := (58901 / 250000 : ℝ)) (by norm_num)
    have hc2 := cos_le_deg8 (x := (58901 / 125000 : ℝ)) (by norm_num)
    norm_num at hc1 hc2 ⊢
    linarith
  · have hle : (301291 / 1000000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Deriv, hle, ↓reduceIte]
    have hs := sin_le_deg9 (x := (301291 / 1000000 : ℝ)) (by norm_num)
    have hc := cos_ge_deg10 (x := (301291 / 1000000 : ℝ)) (by norm_num)
    norm_num at hs hc ⊢
    have hcos_pos : 0 < Real.cos (301291 / 1000000 : ℝ) := by linarith
    have hdiv : Real.sin (301291 / 1000000 : ℝ) / Real.cos (301291 / 1000000 : ℝ) ^ 2 < 2 - 167459 / 100000 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hcos_pos)]; nlinarith
    linarith
  · have hle : (75323 / 250000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Deriv, hle, ↓reduceIte]
    have hs := sin_ge_deg11 (x := (75323 / 250000 : ℝ)) (by norm_num)
    have hc := cos_le_deg8 (x := (75323 / 250000 : ℝ)) (by norm_num)
    have hc0 := cos_ge_deg2 (x := (75323 / 250000 : ℝ)) (by norm_num)
    norm_num at hs hc hc0 ⊢
    have hcos_pos : 0 < Real.cos (75323 / 250000 : ℝ) := by linarith
    have hdiv : 2 - 16745891 / 10000000 < Real.sin (75323 / 250000 : ℝ) / Real.cos (75323 / 250000 : ℝ) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hcos_pos)]; nlinarith
    linarith

private lemma common_tangent_Dint_neg {a1 b1 : ℝ}
    (ha1 : a1 ∈ Set.Ioo (235603 / 1000000 : ℝ) (58901 / 250000))
    (hb1 : b1 ∈ Set.Ioo (301291 / 1000000 : ℝ) (75323 / 250000))
    (hpb : Phi0Deriv b1 = 16745891 / 10000000) :
    (g1Func a1 - (16745891 / 10000000 : ℝ) * a1) -
      (Phi0Func b1 - (16745891 / 10000000 : ℝ) * b1) < 0 := by
  have hUpperA : g1Func a1 - (16745891 / 10000000 : ℝ) * a1 ≤
      g1Func (589009 / 2500000) - (16745891 / 10000000 : ℝ) * (589009 / 2500000) +
        (g1Deriv (589009 / 2500000) - 16745891 / 10000000) * (a1 - 589009 / 2500000) := by
    have htan := concave_le_tangent g1Func_concaveOn (x0 := 589009 / 2500000) (x := a1) (by norm_num)
      ⟨by linarith [ha1.1], by linarith [ha1.2]⟩ (g1Func_hasDerivAt (589009 / 2500000))
    linarith
  have hLowerB : Phi0Func (75323 / 250000) - (16745891 / 10000000 : ℝ) * (75323 / 250000) ≤
      Phi0Func b1 - (16745891 / 10000000 : ℝ) * b1 := by
    have htan := concaveIci_le_tangent Phi0Func_concaveOn (x0 := b1) (x := 75323 / 250000)
      (by linarith [hb1.1]) (by norm_num) (Phi0Func_hasDerivAt (ψ := b1) (by linarith [hb1.1]))
    rw [hpb] at htan
    linarith
  have hg1_ub : g1Func (589009 / 2500000) ≤ (445411902 / 1000000000 : ℝ) := by
    unfold g1Func
    have hs := sin_ge_deg7 (x := (589009 / 2500000 : ℝ)) (by norm_num)
    have hc := cos_le_deg8 (x := (589009 / 2500000 : ℝ)) (by norm_num)
    norm_num at hs hc ⊢; nlinarith
  have hg1'_bd : |g1Deriv (589009 / 2500000) - 16745891 / 10000000| < (1 / 1000000 : ℝ) := by
    unfold g1Deriv
    have hc1l := cos_ge_deg10 (x := (589009 / 2500000 : ℝ)) (by norm_num)
    have hc1u := cos_le_deg8 (x := (589009 / 2500000 : ℝ)) (by norm_num)
    have hc2l := cos_ge_deg10 (x := (589009 / 1250000 : ℝ)) (by norm_num)
    have hc2u := cos_le_deg8 (x := (589009 / 1250000 : ℝ)) (by norm_num)
    norm_num at hc1l hc1u hc2l hc2u ⊢
    rw [abs_lt]; constructor <;> linarith
  have hErrA : (g1Deriv (589009 / 2500000) - 16745891 / 10000000) * (a1 - 589009 / 2500000) ≤
      (1 / 1000000000000 : ℝ) := by
    have habs : |a1 - 589009 / 2500000| ≤ (1 / 1000000 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ha1.1, ha1.2]
    calc _ ≤ |(g1Deriv (589009 / 2500000) - 16745891 / 10000000) * (a1 - 589009 / 2500000)| := le_abs_self _
      _ = |g1Deriv (589009 / 2500000) - 16745891 / 10000000| * |a1 - 589009 / 2500000| := abs_mul _ _
      _ ≤ (1 / 1000000 : ℝ) * (1 / 1000000 : ℝ) :=
          mul_le_mul (le_of_lt hg1'_bd) habs (abs_nonneg _) (by norm_num)
      _ = 1 / 1000000000000 := by norm_num
  have hPhi0_lb : (555413009 / 1000000000 : ℝ) ≤ Phi0Func (75323 / 250000) := by
    have hle : (75323 / 250000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Func, hle, ↓reduceIte]
    have hc := cos_ge_deg10 (x := (75323 / 250000 : ℝ)) (by norm_num)
    norm_num at hc ⊢
    have hcos_pos : 0 < Real.cos (75323 / 250000 : ℝ) := by linarith
    have hinv : 1 / Real.cos (75323 / 250000 : ℝ) ≤ 2 * (75323 / 250000 : ℝ) + 1 - 555413009 / 1000000000 := by
      rw [div_le_iff₀ hcos_pos]; nlinarith
    rw [one_div] at hinv; linarith
  linarith

private lemma common_tangent_Dint_pos {a2 b2 : ℝ}
    (ha2 : a2 ∈ Set.Ioo (235603 / 1000000 : ℝ) (58901 / 250000))
    (hb2 : b2 ∈ Set.Ioo (301291 / 1000000 : ℝ) (75323 / 250000))
    (hga : g1Deriv a2 = 167459 / 100000) :
    0 < (g1Func a2 - (167459 / 100000 : ℝ) * a2) -
      (Phi0Func b2 - (167459 / 100000 : ℝ) * b2) := by
  have hLowerA : g1Func (2356033 / 10000000) - (167459 / 100000 : ℝ) * (2356033 / 10000000) ≤
      g1Func a2 - (167459 / 100000 : ℝ) * a2 := by
    have htan := concave_le_tangent g1Func_concaveOn (x0 := a2) (x := 2356033 / 10000000)
      ⟨by linarith [ha2.1], by linarith [ha2.2]⟩ (by norm_num) (g1Func_hasDerivAt a2)
    rw [hga] at htan; linarith
  have hUpperB : Phi0Func b2 - (167459 / 100000 : ℝ) * b2 ≤
      Phi0Func (188307 / 625000) - (167459 / 100000 : ℝ) * (188307 / 625000) +
        (Phi0Deriv (188307 / 625000) - 167459 / 100000) * (b2 - 188307 / 625000) := by
    have htan := concaveIci_le_tangent Phi0Func_concaveOn (x0 := 188307 / 625000) (x := b2) (by norm_num)
      (by linarith [hb2.1]) (Phi0Func_hasDerivAt (ψ := 188307 / 625000) (by norm_num))
    linarith
  have hg1_lb : (445411399 / 1000000000 : ℝ) ≤ g1Func (2356033 / 10000000) := by
    unfold g1Func
    have hs := sin_le_deg9 (x := (2356033 / 10000000 : ℝ)) (by norm_num)
    have hc := cos_ge_deg10 (x := (2356033 / 10000000 : ℝ)) (by norm_num)
    have hs0 : 0 ≤ Real.sin (2356033 / 10000000 : ℝ) :=
      Real.sin_nonneg_of_mem_Icc ⟨by norm_num, by linarith [pi_gt_31415926]⟩
    have hc1 : Real.cos (2356033 / 10000000 : ℝ) ≤ 1 := Real.cos_le_one _
    norm_num at hs hc ⊢; nlinarith
  have hPhi0_ub : Phi0Func (188307 / 625000) ≤ (555411670 / 1000000000 : ℝ) := by
    have hle : (188307 / 625000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Func, hle, ↓reduceIte]
    have hc := cos_le_deg8 (x := (188307 / 625000 : ℝ)) (by norm_num)
    have hc0 := cos_ge_deg2 (x := (188307 / 625000 : ℝ)) (by norm_num)
    norm_num at hc hc0 ⊢
    have hcos_pos : 0 < Real.cos (188307 / 625000 : ℝ) := by linarith
    have hinv : 2 * (188307 / 625000 : ℝ) + 1 - 555411670 / 1000000000 ≤ 1 / Real.cos (188307 / 625000 : ℝ) := by
      rw [le_div_iff₀ hcos_pos]; nlinarith
    rw [one_div] at hinv; linarith
  have hPhi0'_bd : |Phi0Deriv (188307 / 625000) - 167459 / 100000| < (1 / 1000000 : ℝ) := by
    have hle : (188307 / 625000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Deriv, hle, ↓reduceIte]
    have hsl := sin_ge_deg11 (x := (188307 / 625000 : ℝ)) (by norm_num)
    have hsu := sin_le_deg9 (x := (188307 / 625000 : ℝ)) (by norm_num)
    have hcl := cos_ge_deg10 (x := (188307 / 625000 : ℝ)) (by norm_num)
    have hcu := cos_le_deg8 (x := (188307 / 625000 : ℝ)) (by norm_num)
    norm_num at hsl hsu hcl hcu ⊢
    have hcos_pos : 0 < Real.cos (188307 / 625000 : ℝ) := by linarith
    rw [abs_lt]; constructor
    · have : Real.sin (188307 / 625000 : ℝ) / Real.cos (188307 / 625000 : ℝ) ^ 2 < 2 - 167459 / 100000 + 1 / 1000000 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hcos_pos)]; nlinarith
      linarith
    · have : 2 - 167459 / 100000 - 1 / 1000000 < Real.sin (188307 / 625000 : ℝ) / Real.cos (188307 / 625000 : ℝ) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hcos_pos)]; nlinarith
      linarith
  have hErrB : (Phi0Deriv (188307 / 625000) - 167459 / 100000) * (b2 - 188307 / 625000) ≤
      (1 / 1000000000000 : ℝ) := by
    have habs : |b2 - 188307 / 625000| ≤ (1 / 1000000 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hb2.1, hb2.2]
    calc _ ≤ |(Phi0Deriv (188307 / 625000) - 167459 / 100000) * (b2 - 188307 / 625000)| := le_abs_self _
      _ = |Phi0Deriv (188307 / 625000) - 167459 / 100000| * |b2 - 188307 / 625000| := abs_mul _ _
      _ ≤ (1 / 1000000 : ℝ) * (1 / 1000000 : ℝ) :=
          mul_le_mul (le_of_lt hPhi0'_bd) habs (abs_nonneg _) (by norm_num)
      _ = 1 / 1000000000000 := by norm_num
  linarith

lemma common_tangent_exists :
    ∃ ψa ψb mab : ℝ,
      (235603 / 1000000 : ℝ) < ψa ∧ ψa < (235604 / 1000000 : ℝ) ∧
      (301291 / 1000000 : ℝ) < ψb ∧ ψb < (301292 / 1000000 : ℝ) ∧
      (1674589 / 1000000 : ℝ) < mab ∧ mab < (1674590 / 1000000 : ℝ) ∧
      g1Deriv ψa = mab ∧ Phi0Deriv ψb = mab ∧
      g1Func ψa + mab * (ψb - ψa) = Phi0Func ψb := by
  obtain ⟨hg1_aL, hg1_aR, hPhi0_bL, hPhi0_bR⟩ := common_tangent_endpoint_derivs
  have ha_ex : ∀ m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
      ∃ a ∈ Set.Ioo (235603 / 1000000 : ℝ) (58901 / 250000), g1Deriv a = m := by
    intro m hm
    have hCont : ContinuousOn g1Deriv (Set.Icc (235603 / 1000000 : ℝ) (58901 / 250000)) :=
      fun x _ => (g1Deriv_hasDerivAt x).continuousAt.continuousWithinAt
    have hMem : m ∈ Set.Icc (g1Deriv (58901 / 250000)) (g1Deriv (235603 / 1000000)) :=
      ⟨le_trans (le_of_lt hg1_aR) hm.1, le_trans hm.2 (le_of_lt hg1_aL)⟩
    obtain ⟨a, haIcc, ham⟩ := intermediate_value_Icc' (by norm_num) hCont hMem
    refine ⟨a, ⟨?_, ?_⟩, ham⟩
    · exact lt_of_le_of_ne haIcc.1 (fun h => by subst h; linarith [hm.2])
    · exact lt_of_le_of_ne haIcc.2 (fun h => by subst h; linarith [hm.1])
  have hb_ex : ∀ m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
      ∃ b ∈ Set.Ioo (301291 / 1000000 : ℝ) (75323 / 250000), Phi0Deriv b = m := by
    intro m hm
    have hbR_le : (75323 / 250000 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    have hCont : ContinuousOn Phi0Deriv (Set.Icc (301291 / 1000000 : ℝ) (75323 / 250000)) := by
      have hEq : Set.EqOn Phi0Deriv (fun t => 2 - Real.sin t / Real.cos t ^ 2)
          (Set.Icc (301291 / 1000000 : ℝ) (75323 / 250000)) :=
        fun x hx => by simp [Phi0Deriv, le_trans hx.2 hbR_le]
      refine ContinuousOn.congr ?_ hEq
      intro x hx
      have hcos : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt (le_trans hx.2 hbR_le) psi0_mem.2⟩)
      exact (continuousAt_const.sub (Real.continuous_sin.continuousAt.div
        (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcos))).continuousWithinAt
    have hMem : m ∈ Set.Icc (Phi0Deriv (75323 / 250000)) (Phi0Deriv (301291 / 1000000)) :=
      ⟨le_trans (le_of_lt hPhi0_bR) hm.1, le_trans hm.2 (le_of_lt hPhi0_bL)⟩
    obtain ⟨b, hbIcc, hbm⟩ := intermediate_value_Icc' (by norm_num) hCont hMem
    refine ⟨b, ⟨?_, ?_⟩, hbm⟩
    · exact lt_of_le_of_ne hbIcc.1 (fun h => by subst h; linarith [hm.2])
    · exact lt_of_le_of_ne hbIcc.2 (fun h => by subst h; linarith [hm.1])
  classical
  let afun (m : ℝ) : ℝ :=
    if hm : m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000) then Classical.choose (ha_ex m hm) else 235603 / 1000000
  let bfun (m : ℝ) : ℝ :=
    if hm : m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000) then Classical.choose (hb_ex m hm) else 301291 / 1000000
  have hafun_spec : ∀ m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
      afun m ∈ Set.Ioo (235603 / 1000000 : ℝ) (58901 / 250000) ∧ g1Deriv (afun m) = m := by
    intro m hm; simp only [afun, hm, ↓reduceDIte]; exact Classical.choose_spec (ha_ex m hm)
  have hbfun_spec : ∀ m ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
      bfun m ∈ Set.Ioo (301291 / 1000000 : ℝ) (75323 / 250000) ∧ Phi0Deriv (bfun m) = m := by
    intro m hm; simp only [bfun, hm, ↓reduceDIte]; exact Classical.choose_spec (hb_ex m hm)
  have hafun_cont : ContinuousOn afun (Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000)) := by
    have hLip : ∀ x ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
        ∀ y ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000), |afun x - afun y| ≤ |x - y| := by
      intro x hx y hy
      have hax := hafun_spec x hx
      have hay := hafun_spec y hy
      rcases lt_trichotomy (afun x) (afun y) with hlt | heq | hgt
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g1Deriv
          (fun t => 4 * Real.sin t * (1 - 4 * Real.cos t)) hlt
          (fun t _ => (g1Deriv_hasDerivAt t).continuousAt.continuousWithinAt)
          (fun t _ => g1Deriv_hasDerivAt t)
        have hsin : (2 / 10 : ℝ) < Real.sin c := by
          have hs := sin_ge_deg3 (x := c) (by linarith [hc.1, hax.1.1])
          have hc2 : c ^ 2 < 6 / 100 := by nlinarith [hc.1, hc.2, hax.1.1, hay.1.2]
          have hc3 : c ^ 3 < 2 / 100 := by nlinarith [hc.1, hax.1.1, hc2]
          linarith [hc.1, hax.1.1]
        have hcos : (9 / 10 : ℝ) < Real.cos c := by
          have hcc := cos_ge_deg2 (x := c) (by linarith [hc.1, hax.1.1])
          nlinarith [hc.1, hc.2, hax.1.1, hay.1.2]
        have hd_le : 4 * Real.sin c * (1 - 4 * Real.cos c) ≤ -1 := by nlinarith
        rw [hax.2, hay.2, eq_div_iff (by linarith)] at hmv
        rw [abs_of_neg (by linarith : afun x - afun y < 0)]
        have := le_abs_self (x - y); nlinarith
      · simp [heq]
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g1Deriv
          (fun t => 4 * Real.sin t * (1 - 4 * Real.cos t)) hgt
          (fun t _ => (g1Deriv_hasDerivAt t).continuousAt.continuousWithinAt)
          (fun t _ => g1Deriv_hasDerivAt t)
        have hsin : (2 / 10 : ℝ) < Real.sin c := by
          have hs := sin_ge_deg3 (x := c) (by linarith [hc.1, hay.1.1])
          have hc2 : c ^ 2 < 6 / 100 := by nlinarith [hc.1, hc.2, hay.1.1, hax.1.2]
          have hc3 : c ^ 3 < 2 / 100 := by nlinarith [hc.1, hay.1.1, hc2]
          linarith [hc.1, hay.1.1]
        have hcos : (9 / 10 : ℝ) < Real.cos c := by
          have hcc := cos_ge_deg2 (x := c) (by linarith [hc.1, hay.1.1])
          nlinarith [hc.1, hc.2, hay.1.1, hax.1.2]
        have hd_le : 4 * Real.sin c * (1 - 4 * Real.cos c) ≤ -1 := by nlinarith
        rw [hax.2, hay.2, eq_div_iff (by linarith)] at hmv
        rw [abs_of_pos (by linarith : 0 < afun x - afun y)]
        have := neg_le_abs (x - y); nlinarith
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact lt_of_le_of_lt (hLip y hy x hx) hdist
  have hbfun_cont : ContinuousOn bfun (Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000)) := by
    have hbR_lt : (75323 / 250000 : ℝ) < psi0 := by linarith [psi0_bounds.1]
    have hLip : ∀ x ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000),
        ∀ y ∈ Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000), |bfun x - bfun y| ≤ |x - y| := by
      intro x hx y hy
      have hbx := hbfun_spec x hx
      have hby := hbfun_spec y hy
      have hEq : ∀ t ∈ Set.Icc (301291 / 1000000 : ℝ) (75323 / 250000),
          Phi0Deriv t = 2 - Real.sin t / Real.cos t ^ 2 :=
        fun t ht => by simp [Phi0Deriv, le_of_lt (lt_of_le_of_lt ht.2 hbR_lt)]
      rcases lt_trichotomy (bfun x) (bfun y) with hlt | heq | hgt
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => 2 - Real.sin t / Real.cos t ^ 2)
          (fun t => -(1 + Real.sin t ^ 2) / Real.cos t ^ 3) hlt
          (fun t ht => (Phi0Deriv_hasDerivAt_left (by linarith [ht.1, hbx.1.1])
            (lt_trans (lt_of_le_of_lt ht.2 hby.1.2) hbR_lt)).continuousAt.continuousWithinAt)
          (fun t ht => Phi0Deriv_hasDerivAt_left (by linarith [ht.1, hbx.1.1])
            (lt_trans (lt_trans ht.2 hby.1.2) hbR_lt))
        have hcos_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hc.1, hbx.1.1, Real.pi_pos], lt_trans (lt_trans (lt_trans hc.2 hby.1.2) hbR_lt) psi0_mem.2⟩
        have hcos_le : Real.cos c ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hcos_pos) (Real.cos_le_one c)
        have hd_le : -(1 + Real.sin c ^ 2) / Real.cos c ^ 3 ≤ -1 := by
          rw [div_le_iff₀ (pow_pos hcos_pos 3)]; nlinarith [sq_nonneg (Real.sin c)]
        rw [← hEq (bfun x) ⟨le_of_lt hbx.1.1, le_of_lt hbx.1.2⟩,
            ← hEq (bfun y) ⟨le_of_lt hby.1.1, le_of_lt hby.1.2⟩, hbx.2, hby.2,
            eq_div_iff (by linarith)] at hmv
        rw [abs_of_neg (by linarith : bfun x - bfun y < 0)]
        have := le_abs_self (x - y); nlinarith
      · simp [heq]
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => 2 - Real.sin t / Real.cos t ^ 2)
          (fun t => -(1 + Real.sin t ^ 2) / Real.cos t ^ 3) hgt
          (fun t ht => (Phi0Deriv_hasDerivAt_left (by linarith [ht.1, hby.1.1])
            (lt_trans (lt_of_le_of_lt ht.2 hbx.1.2) hbR_lt)).continuousAt.continuousWithinAt)
          (fun t ht => Phi0Deriv_hasDerivAt_left (by linarith [ht.1, hby.1.1])
            (lt_trans (lt_trans ht.2 hbx.1.2) hbR_lt))
        have hcos_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hc.1, hby.1.1, Real.pi_pos], lt_trans (lt_trans (lt_trans hc.2 hbx.1.2) hbR_lt) psi0_mem.2⟩
        have hcos_le : Real.cos c ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hcos_pos) (Real.cos_le_one c)
        have hd_le : -(1 + Real.sin c ^ 2) / Real.cos c ^ 3 ≤ -1 := by
          rw [div_le_iff₀ (pow_pos hcos_pos 3)]; nlinarith [sq_nonneg (Real.sin c)]
        rw [← hEq (bfun x) ⟨le_of_lt hbx.1.1, le_of_lt hbx.1.2⟩,
            ← hEq (bfun y) ⟨le_of_lt hby.1.1, le_of_lt hby.1.2⟩, hbx.2, hby.2,
            eq_div_iff (by linarith)] at hmv
        rw [abs_of_pos (by linarith : 0 < bfun x - bfun y)]
        have := neg_le_abs (x - y); nlinarith
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact lt_of_le_of_lt (hLip y hy x hx) hdist
  let Dint (m : ℝ) : ℝ := (g1Func (afun m) - m * afun m) - (Phi0Func (bfun m) - m * bfun m)
  have hDint_cont : ContinuousOn Dint (Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000)) := by
    have hg1_c : ContinuousOn (fun m => g1Func (afun m)) (Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000)) :=
      (show Continuous g1Func by unfold g1Func; fun_prop).continuousOn.comp hafun_cont (fun _ _ => Set.mem_univ _)
    have hPhi0_c : ContinuousOn (fun m => Phi0Func (bfun m)) (Set.Icc (16745891 / 10000000 : ℝ) (167459 / 100000)) :=
      (show ContinuousOn Phi0Func (Set.Ici 0) from
        fun x hx => (Phi0Func_hasDerivAt hx).continuousAt.continuousWithinAt).comp hbfun_cont
        (fun m hm => by change (0 : ℝ) ≤ bfun m; linarith [(hbfun_spec m hm).1.1])
    exact (hg1_c.sub (continuousOn_id.mul hafun_cont)).sub (hPhi0_c.sub (continuousOn_id.mul hbfun_cont))
  have hDint_m1 : Dint (16745891 / 10000000) < 0 := by
    have ha1 := hafun_spec (16745891 / 10000000) ⟨le_rfl, by norm_num⟩
    have hb1 := hbfun_spec (16745891 / 10000000) ⟨le_rfl, by norm_num⟩
    exact common_tangent_Dint_neg ha1.1 hb1.1 hb1.2
  have hDint_m2 : 0 < Dint (167459 / 100000) := by
    have ha2 := hafun_spec (167459 / 100000) ⟨by norm_num, le_rfl⟩
    have hb2 := hbfun_spec (167459 / 100000) ⟨by norm_num, le_rfl⟩
    exact common_tangent_Dint_pos ha2.1 hb2.1 ha2.2
  obtain ⟨mab, hmabIcc, hD0⟩ := intermediate_value_Icc (by norm_num) hDint_cont
    ⟨le_of_lt hDint_m1, le_of_lt hDint_m2⟩
  have hmab_lt1 : (1674589 / 1000000 : ℝ) < mab := by linarith [hmabIcc.1]
  have hmab_lt2 : mab < (1674590 / 1000000 : ℝ) :=
    lt_of_le_of_ne (by linarith [hmabIcc.2]) (fun h => by
      have hEq : mab = 167459 / 100000 := by linarith
      rw [hEq] at hD0; linarith [hDint_m2])
  have haM := hafun_spec mab hmabIcc
  have hbM := hbfun_spec mab hmabIcc
  refine ⟨afun mab, bfun mab, mab, haM.1.1, by linarith [haM.1.2], hbM.1.1, by linarith [hbM.1.2],
    hmab_lt1, hmab_lt2, haM.2, hbM.2, ?_⟩
  dsimp only [Dint] at hD0
  linarith

/-! ### Exact 3-Piece Characterization of `Fmaster` and Concavity -/

lemma Fmaster_eq_three_piece :
    ∃ ψa ψb mab : ℝ,
      (235603 / 1000000 : ℝ) < ψa ∧ ψa < (235604 / 1000000 : ℝ) ∧
      (301291 / 1000000 : ℝ) < ψb ∧ ψb < (301292 / 1000000 : ℝ) ∧
      (1674589 / 1000000 : ℝ) < mab ∧ mab < (1674590 / 1000000 : ℝ) ∧
      g1Deriv ψa = mab ∧ Phi0Deriv ψb = mab ∧
      g1Func ψa + mab * (ψb - ψa) = Phi0Func ψb ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ψa, Fmaster t = g1Func t) ∧
      (∀ t ∈ Set.Icc ψa ψb, Fmaster t = g1Func ψa + mab * (t - ψa)) ∧
      (∀ t : ℝ, ψb ≤ t → Fmaster t = Phi0Func t) := by
  obtain ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hga, hpb, htan⟩ := common_tangent_exists
  -- Define the 3-piece function `f3`:
  let f3 (t : ℝ) : ℝ :=
    if t ≤ ψa then g1Func t
    else if t ≤ ψb then g1Func ψa + mab * (t - ψa)
    else Phi0Func t
  let f3' (t : ℝ) : ℝ :=
    if t ≤ ψa then g1Deriv t
    else if t ≤ ψb then mab
    else Phi0Deriv t
  -- Show `f3` majorizes `g1Func` on `[0, 0.30]` and `Phi0Func` on `[0, ∞)` AND every tangent to `f3`
  -- is an admissible affine majorant of BOTH `g1Func` (on `[0, 0.30]`) and `Phi0Func` (on `[0, ∞)`):
  have hCommonMaj_g1 : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ),
      g1Func t ≤ g1Func ψa + mab * (t - ψa) := by
    intro t ht
    rw [← hga]
    exact concave_le_tangent g1Func_concaveOn ⟨by linarith, by linarith⟩ ht (g1Func_hasDerivAt ψa)
  have hCommonMaj_Phi0 : ∀ t : ℝ, 0 ≤ t →
      Phi0Func t ≤ g1Func ψa + mab * (t - ψa) := by
    intro t ht
    have h1 := concaveIci_le_tangent Phi0Func_concaveOn (x0 := ψb) (by linarith) ht
      (Phi0Func_hasDerivAt (ψ := ψb) (by linarith))
    rw [hpb] at h1
    linarith
  -- Every tangent to `g1Func` at `x0 ∈ [0, ψa]` ALSO majorizes `Phi0Func` on `[0, ∞)`!
  -- Proof: for `x0 ≤ ψa`, `g1Deriv x0 ≥ mab`! And at `x0`: `g1Func x0 + g1'(x0)(t - x0)`:
  --   Wait: for `t ≥ ψa`, `g1Func x0 + g1'(x0)(t - x0) ≥ g1Func ψa + g1'(x0)(t - ψa) ≥ g1Func ψa + mab (t - ψa) ≥ Phi0Func t`!
  --   And for `t ≤ ψa`: `Phi0Func t ≤ g1Func t ≤ g1Func x0 + g1'(x0)(t - x0)` (since `Phi0Func ≤ g1Func` on `[0, π/12]` and `ψa < 0.236 < 0.261 < π/12`!)!
  have hPhi0_le_g1_left : ∀ t ∈ Set.Icc (0 : ℝ) ψa, Phi0Func t ≤ g1Func t := by
    intro t ht
    have ht_psi0 : t ≤ psi0 := by linarith [ht.2, psi0_bounds.1]
    simp only [Phi0Func, ht_psi0, ↓reduceIte, g1Func]
    -- `g1 t - Phi0 t = (1/cos t - 1) - 4 sin t (1 - cos t) = ((1 - cos t)/cos t) * (1 - 2 sin(2t)) ≥ 0`
    -- since `2t ≤ 2 ψa < 0.472 < π/6` (`sin(2t) ≤ 2t < 0.5`)!
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, pi_gt_31415926]⟩
    have h1mc : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    have hsin2 : 2 * Real.sin (2 * t) ≤ 1 := by
      have hs := Real.sin_le (by linarith [ht.1] : 0 ≤ 2 * t)
      linarith [ht.2]
    have hId : (1 / Real.cos t - 1) - 4 * Real.sin t * (1 - Real.cos t) =
        ((1 - Real.cos t) / Real.cos t) * (1 - 2 * Real.sin (2 * t)) := by
      have h2 := Real.sin_two_mul t
      field_simp; nlinarith
    have hnn : 0 ≤ ((1 - Real.cos t) / Real.cos t) * (1 - 2 * Real.sin (2 * t)) :=
      mul_nonneg (div_nonneg h1mc (le_of_lt hcos_pos)) (by linarith)
    linarith
  have hTan_left : ∀ x0 ∈ Set.Icc (0 : ℝ) ψa,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ g1Func x0 + g1Deriv x0 * (t - x0)) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ g1Func x0 + g1Deriv x0 * (t - x0)) := by
    intro x0 hx0
    have hMajG1 : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ),
        g1Func t ≤ g1Func x0 + g1Deriv x0 * (t - x0) := fun t ht =>
      concave_le_tangent g1Func_concaveOn ⟨hx0.1, by linarith [hx0.2]⟩ ht (g1Func_hasDerivAt x0)
    refine ⟨hMajG1, fun t ht => ?_⟩
    by_cases hle : t ≤ ψa
    · exact le_trans (hPhi0_le_g1_left t ⟨ht, hle⟩) (hMajG1 t ⟨ht, by linarith⟩)
    · push Not at hle
      have hSlope : mab ≤ g1Deriv x0 := by
        rw [← hga]
        exact g1Deriv_strictAntiOn.antitoneOn ⟨hx0.1, by linarith [hx0.2]⟩ ⟨by linarith, by linarith⟩ hx0.2
      have hAtA : g1Func ψa ≤ g1Func x0 + g1Deriv x0 * (ψa - x0) :=
        hMajG1 ψa ⟨by linarith, by linarith⟩
      calc Phi0Func t ≤ g1Func ψa + mab * (t - ψa) := hCommonMaj_Phi0 t ht
        _ ≤ (g1Func x0 + g1Deriv x0 * (ψa - x0)) + g1Deriv x0 * (t - ψa) := by nlinarith
        _ = g1Func x0 + g1Deriv x0 * (t - x0) := by ring
  -- Every tangent to `Phi0Func` at `x0 ≥ ψb` ALSO majorizes `g1Func` on `[0, 0.30]`!
  -- Proof: for `x0 ≥ ψb`, `Phi0Deriv x0 ≤ mab`, and for `t ∈ [0, 0.30]`, `t < ψb`, so
  -- `g1Func t ≤ g1Func ψa + mab * (t - ψa) = Phi0Func ψb + mab * (t - ψb) ≤ Phi0Func ψb + Phi0'(x0)*(t - ψb) ≤ Phi0Func x0 + Phi0'(x0)*(t - x0)`!
  have hTan_right : ∀ x0 : ℝ, ψb ≤ x0 →
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ Phi0Func x0 + Phi0Deriv x0 * (t - x0)) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ Phi0Func x0 + Phi0Deriv x0 * (t - x0)) := by
    intro x0 hx0
    have hMajP : ∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ Phi0Func x0 + Phi0Deriv x0 * (t - x0) := fun t ht =>
      concaveIci_le_tangent Phi0Func_concaveOn (by linarith) ht (Phi0Func_hasDerivAt (by linarith))
    refine ⟨fun t ht => ?_, hMajP⟩
    have hSlope : Phi0Deriv x0 ≤ mab := by
      rw [← hpb]
      exact Phi0Deriv_antitoneOn (by linarith : (0 : ℝ) ≤ ψb) (by linarith : (0 : ℝ) ≤ x0) hx0
    have hAtB : Phi0Func ψb ≤ Phi0Func x0 + Phi0Deriv x0 * (ψb - x0) := hMajP ψb (by linarith)
    calc g1Func t ≤ g1Func ψa + mab * (t - ψa) := hCommonMaj_g1 t ht
      _ = Phi0Func ψb + mab * (t - ψb) := by linarith
      _ ≤ Phi0Func ψb + Phi0Deriv x0 * (t - ψb) := by nlinarith [ht.2, hb1]
      _ ≤ (Phi0Func x0 + Phi0Deriv x0 * (ψb - x0)) + Phi0Deriv x0 * (t - ψb) := by linarith
      _ = Phi0Func x0 + Phi0Deriv x0 * (t - x0) := by ring
  -- Now prove `Fmaster t = f3 t` for ALL `t ≥ 0`!
  have hBddBelow : ∀ t : ℝ, 0 ≤ t →
      BddBelow {y : ℝ | ∃ a b : ℝ,
        (∀ u ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func u ≤ a * u + b) ∧
        (∀ u : ℝ, 0 ≤ u → Phi0Func u ≤ a * u + b) ∧ a * t + b = y} := by
    intro t ht
    refine ⟨Phi0Func t, ?_⟩
    rintro y ⟨a, b, _, hPhi, rfl⟩
    exact hPhi t ht
  have hEq_left : ∀ t ∈ Set.Icc (0 : ℝ) ψa, Fmaster t = g1Func t := by
    intro t ht
    unfold Fmaster
    apply le_antisymm
    · apply csInf_le (hBddBelow t ht.1)
      obtain ⟨h1, h2⟩ := hTan_left t ht
      refine ⟨g1Deriv t, g1Func t - g1Deriv t * t, ?_, ?_, by ring⟩
      · intro u hu; linarith [h1 u hu]
      · intro u hu; linarith [h2 u hu]
    · apply le_csInf
      · obtain ⟨h1, h2⟩ := hTan_left t ht
        exact ⟨g1Func t, g1Deriv t, g1Func t - g1Deriv t * t,
          fun u hu => by linarith [h1 u hu], fun u hu => by linarith [h2 u hu], by ring⟩
      · rintro y ⟨a, b, hg1, _, rfl⟩
        exact hg1 t ⟨ht.1, by linarith [ht.2]⟩
  have hEq_mid : ∀ t ∈ Set.Icc ψa ψb, Fmaster t = g1Func ψa + mab * (t - ψa) := by
    intro t ht
    unfold Fmaster
    apply le_antisymm
    · apply csInf_le (hBddBelow t (by linarith [ht.1]))
      refine ⟨mab, g1Func ψa - mab * ψa, ?_, ?_, by ring⟩
      · intro u hu; linarith [hCommonMaj_g1 u hu]
      · intro u hu; linarith [hCommonMaj_Phi0 u hu]
    · apply le_csInf
      · exact ⟨g1Func ψa + mab * (t - ψa), mab, g1Func ψa - mab * ψa,
          fun u hu => by linarith [hCommonMaj_g1 u hu],
          fun u hu => by linarith [hCommonMaj_Phi0 u hu], by ring⟩
      · rintro y ⟨a, b, hg1, hPhi, rfl⟩
        have hA : g1Func ψa ≤ a * ψa + b := hg1 ψa ⟨by linarith, by linarith⟩
        have hB : Phi0Func ψb ≤ a * ψb + b := hPhi ψb (by linarith)
        have hba : 0 < ψb - ψa := by linarith
        have h1 : (ψb - t) * g1Func ψa + (t - ψa) * Phi0Func ψb ≤
            (ψb - t) * (a * ψa + b) + (t - ψa) * (a * ψb + b) := by
          nlinarith [ht.1, ht.2]
        have h2 : (ψb - t) * g1Func ψa + (t - ψa) * Phi0Func ψb =
            (ψb - ψa) * (g1Func ψa + mab * (t - ψa)) := by
          rw [← htan]; ring
        have h3 : (ψb - t) * (a * ψa + b) + (t - ψa) * (a * ψb + b) =
            (ψb - ψa) * (a * t + b) := by ring
        rw [h2, h3] at h1
        exact le_of_mul_le_mul_left h1 hba
  have hEq_right : ∀ t : ℝ, ψb ≤ t → Fmaster t = Phi0Func t := by
    intro t ht
    unfold Fmaster
    apply le_antisymm
    · apply csInf_le (hBddBelow t (by linarith))
      obtain ⟨h1, h2⟩ := hTan_right t ht
      refine ⟨Phi0Deriv t, Phi0Func t - Phi0Deriv t * t, ?_, ?_, by ring⟩
      · intro u hu; linarith [h1 u hu]
      · intro u hu; linarith [h2 u hu]
    · apply le_csInf
      · obtain ⟨h1, h2⟩ := hTan_right t ht
        exact ⟨Phi0Func t, Phi0Deriv t, Phi0Func t - Phi0Deriv t * t,
          fun u hu => by linarith [h1 u hu], fun u hu => by linarith [h2 u hu], by ring⟩
      · rintro y ⟨a, b, _, hPhi, rfl⟩
        exact hPhi t (by linarith)
  exact ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hga, hpb, htan, hEq_left, hEq_mid, hEq_right⟩

/-! ### Concavity and Universal Least-Concave-Majorant Property of `Fmaster` -/

lemma Fmaster_concaveOn : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Fmaster := by
  obtain ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hga, hpb, htan, hL, hM, hR⟩ :=
    Fmaster_eq_three_piece
  -- Every `t ≥ 0` has an admissible affine majorant `a*u + b` equal to `Fmaster t` at `t`!
  -- Actually even simpler: directly from `Fmaster` as pointwise `sInf` of affine majorants!
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hne : {v : ℝ | ∃ m c : ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func u ≤ m * u + c) ∧
      (∀ u : ℝ, 0 ≤ u → Phi0Func u ≤ m * u + c) ∧ m * (a * x + b * y) + c = v}.Nonempty := by
    refine ⟨mab * (a * x + b * y) + (g1Func ψa - mab * ψa), mab, g1Func ψa - mab * ψa, ?_, ?_, rfl⟩
    · intro u hu
      have := concave_le_tangent g1Func_concaveOn ⟨by linarith, by linarith⟩ hu (g1Func_hasDerivAt ψa)
      rw [hga] at this; linarith
    · intro u hu
      have := concaveIci_le_tangent Phi0Func_concaveOn (x0 := ψb) (by linarith) hu
        (Phi0Func_hasDerivAt (ψ := ψb) (by linarith))
      rw [hpb] at this; linarith
  unfold Fmaster
  apply le_csInf hne
  rintro v ⟨m, c, hg1, hPhi, rfl⟩
  have hBdd : ∀ z : ℝ, 0 ≤ z → BddBelow {w : ℝ | ∃ m' c' : ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func u ≤ m' * u + c') ∧
      (∀ u : ℝ, 0 ≤ u → Phi0Func u ≤ m' * u + c') ∧ m' * z + c' = w} := by
    intro z hz; refine ⟨Phi0Func z, ?_⟩; rintro _ ⟨m', c', _, hP, rfl⟩; exact hP z hz
  have hxLe : Fmaster x ≤ m * x + c := csInf_le (hBdd x hx) ⟨m, c, hg1, hPhi, rfl⟩
  have hyLe : Fmaster y ≤ m * y + c := csInf_le (hBdd y hy) ⟨m, c, hg1, hPhi, rfl⟩
  simp only [smul_eq_mul]
  calc a * Fmaster x + b * Fmaster y
      ≤ a * (m * x + c) + b * (m * y + c) := add_le_add
          (mul_le_mul_of_nonneg_left hxLe ha) (mul_le_mul_of_nonneg_left hyLe hb)
    _ = m * (a * x + b * y) + (a + b) * c := by ring
    _ = m * (a * x + b * y) + c := by rw [hab, one_mul]

lemma Fmaster_least_concave :
    ∀ h : ℝ → ℝ, ConcaveOn ℝ (Set.Ici (0 : ℝ)) h →
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ h t) →
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ h t) →
      ∀ t : ℝ, 0 ≤ t → Fmaster t ≤ h t := by
  obtain ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, _, _, _, _, htan, hL, hM, hR⟩ := Fmaster_eq_three_piece
  intro h hConc hg1 hPhi t ht
  by_cases h1 : t ≤ ψa
  · rw [hL t ⟨ht, h1⟩]; exact hg1 t ⟨ht, by linarith⟩
  · by_cases h2 : t ≤ ψb
    · rw [hM t ⟨le_of_not_ge h1, h2⟩]
      let lam : ℝ := (t - ψa) / (ψb - ψa)
      have hba : 0 < ψb - ψa := by linarith
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
      have hlam1 : lam ≤ 1 := (div_le_one hba).2 (by linarith)
      have hpt : (1 - lam) * ψa + lam * ψb = t := by
        dsimp only [lam]; field_simp; ring
      have hVal : g1Func ψa + mab * (t - ψa) = (1 - lam) * g1Func ψa + lam * Phi0Func ψb := by
        rw [← htan]; dsimp only [lam]; field_simp; ring
      rw [hVal]
      have hA : g1Func ψa ≤ h ψa := hg1 ψa ⟨by linarith, by linarith⟩
      have hB : Phi0Func ψb ≤ h ψb := hPhi ψb (by linarith)
      have hC := hConc.2 (by linarith : (0 : ℝ) ≤ ψa) (by linarith : (0 : ℝ) ≤ ψb)
        (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
      simp only [smul_eq_mul, hpt] at hC
      nlinarith
    · rw [hR t (le_of_not_ge h2)]; exact hPhi t ht

/-! ### Melzak–Ptolemy Barrier `melzakB`: Derivatives & Strict Concavity (`B'' < 0`) -/

lemma rhoTri_eq_two_sin (ψ : ℝ) : rhoTri ψ = 2 * Real.sin (ψ + Real.pi / 6) := by
  unfold rhoTri
  rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

lemma rhoTri_ge_one {ψ : ℝ} (h0 : 0 ≤ ψ) (hpi : ψ ≤ Real.pi / 2) : 1 ≤ rhoTri ψ := by
  rw [rhoTri_eq_two_sin]
  have h1 : Real.sin (Real.pi / 6) ≤ Real.sin (ψ + Real.pi / 6) := by
    by_cases hle : ψ + Real.pi / 6 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle (by linarith)
    · push Not at hle
      have hsym : Real.sin (ψ + Real.pi / 6) = Real.sin (Real.pi - (ψ + Real.pi / 6)) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at h1
  linarith

lemma rhoTri_gt_one {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) : 1 < rhoTri ψ := by
  rw [rhoTri_eq_two_sin]
  have h1 : Real.sin (Real.pi / 6) < Real.sin (ψ + Real.pi / 6) := by
    by_cases hle : ψ + Real.pi / 6 ≤ Real.pi / 2
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle (by linarith)
    · push Not at hle
      have hsym : Real.sin (ψ + Real.pi / 6) = Real.sin (Real.pi - (ψ + Real.pi / 6)) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at h1
  linarith

lemma rhoTri_le_two (ψ : ℝ) : rhoTri ψ ≤ 2 := by
  rw [rhoTri_eq_two_sin]; linarith [Real.sin_le_one (ψ + Real.pi / 6)]

lemma rhoTri_hasDerivAt (ψ : ℝ) :
    HasDerivAt rhoTri (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) ψ := by
  unfold rhoTri
  exact (Real.hasDerivAt_cos ψ).add ((Real.hasDerivAt_sin ψ).const_mul (Real.sqrt 3))

lemma rhoTri_sq_add_deriv_sq (ψ : ℝ) :
    rhoTri ψ ^ 2 + (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) ^ 2 = 4 := by
  unfold rhoTri
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := Real.cos_sq_add_sin_sq ψ
  nlinarith

noncomputable def melzakBDeriv (ψ : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ) *
    (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ)

lemma melzakB_hasDerivAt {ψ : ℝ} (h0 : 0 ≤ ψ) (hpi : ψ ≤ Real.pi / 2) :
    HasDerivAt melzakB (melzakBDeriv ψ) ψ := by
  have hrho : 1 ≤ rhoTri ψ := rhoTri_ge_one h0 hpi
  have hrho_pos : 0 < rhoTri ψ := by linarith
  have hrad_pos : 0 < rhoTri ψ ^ 2 - 1 / 4 := by nlinarith
  have hrad4_pos : 0 < 4 * rhoTri ψ ^ 2 - 1 := by nlinarith
  have h4sq : 2 * Real.sqrt (rhoTri ψ ^ 2 - 1 / 4) = Real.sqrt (4 * rhoTri ψ ^ 2 - 1) := by
    have h1 : (2 : ℝ) * Real.sqrt (rhoTri ψ ^ 2 - 1 / 4) =
        Real.sqrt (2 ^ 2 * (rhoTri ψ ^ 2 - 1 / 4)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1]; congr 1; ring
  have harg_lt : |1 / (2 * rhoTri ψ)| < 1 := by
    rw [abs_of_pos (div_pos one_pos (by linarith)), div_lt_one (by linarith)]; linarith
  have harg_ne1 : 1 / (2 * rhoTri ψ) ≠ 1 := ne_of_lt (lt_of_le_of_lt (le_abs_self _) harg_lt)
  have harg_nem1 : 1 / (2 * rhoTri ψ) ≠ -1 := by
    have := neg_lt_of_abs_lt harg_lt; linarith
  have hDrho := rhoTri_hasDerivAt ψ
  have hDsq : HasDerivAt (fun t => Real.sqrt (rhoTri t ^ 2 - 1 / 4))
      ((2 * rhoTri ψ * (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ)) /
        (2 * Real.sqrt (rhoTri ψ ^ 2 - 1 / 4))) ψ := by
    have h1 := ((hDrho.pow 2).sub_const (1 / 4 : ℝ)).sqrt (ne_of_gt hrad_pos)
    convert h1 using 1; simp only [Pi.pow_apply]; ring
  have hDinv : HasDerivAt (fun t => 1 / (2 * rhoTri t))
      (-(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (2 * rhoTri ψ ^ 2)) ψ := by
    have h1 := (hDrho.const_mul (2 : ℝ)).inv (by linarith)
    convert h1 using 1
    · ext t; simp [one_div]
    · field_simp
  have hDasin : HasDerivAt (fun t => Real.arcsin (1 / (2 * rhoTri t)))
      ((-(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (2 * rhoTri ψ ^ 2)) /
        Real.sqrt (1 - (1 / (2 * rhoTri ψ)) ^ 2)) ψ := by
    have h1 := (Real.hasDerivAt_arcsin harg_nem1 harg_ne1).comp ψ hDinv
    convert h1 using 1
    · rfl
    · ring
  have hSqInv : Real.sqrt (1 - (1 / (2 * rhoTri ψ)) ^ 2) =
      Real.sqrt (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ) := by
    have h1 : 1 - (1 / (2 * rhoTri ψ)) ^ 2 = (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ) ^ 2 := by
      field_simp; ring
    rw [h1, Real.sqrt_div (le_of_lt hrad4_pos), Real.sqrt_sq (by linarith)]
  have hFull := ((((hDsq.sub_const (Real.sqrt 3 / 2)).add
    ((hasDerivAt_id' ψ).div_const 2)).sub_const (Real.pi / 12)).add
    (hDasin.const_mul (1 / 2 : ℝ)))
  unfold melzakB melzakBDeriv
  convert hFull using 1
  rw [h4sq, hSqInv]
  have hsq4_ne : Real.sqrt (4 * rhoTri ψ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrad4_pos)
  have hsq4_sq : Real.sqrt (4 * rhoTri ψ ^ 2 - 1) ^ 2 = 4 * rhoTri ψ ^ 2 - 1 :=
    Real.sq_sqrt (le_of_lt hrad4_pos)
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by nlinarith)]
  ring

lemma melzakBDeriv_hasDerivAt {ψ : ℝ} (h0 : 0 ≤ ψ) (hpi : ψ ≤ Real.pi / 2) :
    HasDerivAt melzakBDeriv
      (-(2 * (rhoTri ψ ^ 4 - 1)) / (rhoTri ψ ^ 2 * Real.sqrt (4 * rhoTri ψ ^ 2 - 1))) ψ := by
  have hrho : 1 ≤ rhoTri ψ := rhoTri_ge_one h0 hpi
  have hrho_pos : 0 < rhoTri ψ := by linarith
  have hrad4_pos : 0 < 4 * rhoTri ψ ^ 2 - 1 := by nlinarith
  have hsq4_ne : Real.sqrt (4 * rhoTri ψ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrad4_pos)
  have hDrho := rhoTri_hasDerivAt ψ
  have hD2rho : HasDerivAt (fun t => -Real.sin t + Real.sqrt 3 * Real.cos t) (-rhoTri ψ) ψ := by
    have h1 := (Real.hasDerivAt_sin ψ).neg.add ((Real.hasDerivAt_cos ψ).const_mul (Real.sqrt 3))
    unfold rhoTri; convert h1 using 1; ring
  have hDf1 : HasDerivAt (fun t => Real.sqrt (4 * rhoTri t ^ 2 - 1))
      ((4 * rhoTri ψ * (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ)) /
        Real.sqrt (4 * rhoTri ψ ^ 2 - 1)) ψ := by
    have h1 := (((hDrho.pow 2).const_mul (4 : ℝ)).sub_const 1).sqrt (ne_of_gt hrad4_pos)
    convert h1 using 1; simp only [Pi.pow_apply]; field_simp; ring
  have hDq := hDf1.div (hDrho.const_mul (2 : ℝ)) (by linarith)
  have hProd := (hasDerivAt_const ψ (1 / 2 : ℝ)).add (hDq.mul hD2rho)
  unfold melzakBDeriv
  convert hProd using 1
  simp only [Pi.div_apply]
  have hPyth : (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) ^ 2 = 4 - rhoTri ψ ^ 2 := by
    linarith [rhoTri_sq_add_deriv_sq ψ]
  field_simp
  rw [Real.sq_sqrt (by nlinarith), hPyth]
  ring

lemma melzakB_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) melzakB := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (melzakB_hasDerivAt hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (melzakB_hasDerivAt (le_of_lt hx.1) (le_of_lt hx.2)).differentiableAt.differentiableWithinAt) ?_
  have hAnti : AntitoneOn melzakBDeriv (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (melzakBDeriv_hasDerivAt hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (melzakBDeriv_hasDerivAt (le_of_lt hx.1) (le_of_lt hx.2)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(melzakBDeriv_hasDerivAt (le_of_lt hx.1) (le_of_lt hx.2)).deriv]
      have hrho := rhoTri_ge_one (le_of_lt hx.1) (le_of_lt hx.2)
      have hrad : 0 < 4 * rhoTri x ^ 2 - 1 := by nlinarith
      have hrho2 : 1 ≤ rhoTri x ^ 2 := by nlinarith
      have hnum : 0 ≤ 2 * (rhoTri x ^ 4 - 1) := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(melzakB_hasDerivAt (le_of_lt hx.1) (le_of_lt hx.2)).deriv,
      (melzakB_hasDerivAt (le_of_lt hy.1) (le_of_lt hy.2)).deriv]
  exact hAnti ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hy.1, le_of_lt hy.2⟩ hxy

/-! ### Verification of Admissibility Conditions `(A1)–(A4)` for `Fmaster` -/

lemma melzakB_zero : melzakB 0 = 0 := by
  unfold melzakB rhoTri
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, one_pow, zero_div]
  have h1 : Real.sqrt ((1 : ℝ) - 1 / 4) = Real.sqrt 3 / 2 := by
    have : (1 : ℝ) - 1 / 4 = 3 / 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [h1, mul_one, h2]
  ring

lemma melzakBDeriv_zero : melzakBDeriv 0 = 2 := by
  unfold melzakBDeriv rhoTri
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, one_pow, mul_one, neg_zero, zero_add]
  have h1 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [h1]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma g1_lt_melzakB {ψ : ℝ} (h0 : 0 < ψ) (h30 : ψ ≤ 3 / 10) : g1Func ψ < melzakB ψ := by
  -- Show `(B - g1)''(x) > 0` on `(0, 0.30]`, with `(B - g1)(0) = 0` and `(B - g1)'(0) = 0`!
  have hpi := pi_gt_31415926
  have hDeriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) (3 / 10 : ℝ),
      0 < (-(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) -
          (4 * Real.sin x * (1 - 4 * Real.cos x)) := by
    intro x hx
    have hrho_ge := rhoTri_ge_one (le_of_lt hx.1) (by linarith [hx.2])
    have hrho_le : rhoTri x ≤ 2 := rhoTri_le_two x
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hcos_gt : (95 / 100 : ℝ) < Real.cos x := by
      have hc := cos_ge_deg2 (le_of_lt hx.1); nlinarith [hx.1, hx.2]
    -- Show `2 * (ρ^4 - 1) / (ρ^2 * √(4ρ^2 - 1)) < 8 * sin x`, while `-g1''(x) > 11 * sin x`!
    -- Indeed `ρ - 1 = cos x - 1 + √3 sin x ≤ √3 sin x`, and `ρ^4 - 1 = (ρ - 1)(ρ + 1)(ρ^2 + 1)`.
    -- For `ρ ≥ 1`: `(ρ + 1)(ρ^2 + 1) ≤ 4 ρ^3` (actually `(ρ+1)(ρ^2+1)/(ρ^2 √(4ρ^2-1)) ≤ 4/√3`! Check:
    -- `3 (ρ+1)^2 (ρ^2+1)^2 ≤ 16 ρ^4 (4ρ^2 - 1)` ↔ `(ρ-1)(61ρ^5 + 55ρ^4 + 27ρ^3 + 3ρ^2 - 9ρ - 3) + 16(ρ-1)...`
    -- Even simpler: on `ρ ∈ [1, 1.55]` (`x ≤ 0.30` -> `ρ ≤ 1 + 1.74 * 0.30 = 1.522`),
    -- `√(4ρ^2 - 1) ≥ √3 * ρ`? NO: `4ρ^2 - 1 ≥ 3ρ^2` ↔ `ρ^2 ≥ 1`!! YES!! `√(4ρ^2 - 1) ≥ √3 * ρ` FOR ALL `ρ ≥ 1`!!
    -- AND `(ρ + 1)(ρ^2 + 1) / ρ^3 = (1 + 1/ρ)(1 + 1/ρ^2) ≤ 2 * 2 = 4` FOR ALL `ρ ≥ 1`!!
    -- THEREFORE `2(ρ^4 - 1)/(ρ^2 √(4ρ^2 - 1)) ≤ 2(ρ - 1) * 4ρ^3 / (ρ^2 * √3 * ρ) = (8/√3)(ρ - 1) ≤ (8/√3)(√3 sin x) = 8 sin x`!!
    -- OMG!! ZERO DEGREE-6 POLYNOMIALS — LITERALLY 3 LINES!!
    have hsq3 : Real.sqrt 3 * rhoTri x ≤ Real.sqrt (4 * rhoTri x ^ 2 - 1) := by
      have h1 : (Real.sqrt 3 * rhoTri x) ^ 2 ≤ 4 * rhoTri x ^ 2 - 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
      calc Real.sqrt 3 * rhoTri x = Real.sqrt ((Real.sqrt 3 * rhoTri x) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (4 * rhoTri x ^ 2 - 1) := Real.sqrt_le_sqrt h1
    have hrho_sub : rhoTri x - 1 ≤ Real.sqrt 3 * Real.sin x := by
      unfold rhoTri; linarith [Real.cos_le_one x]
    have hPoly : (rhoTri x + 1) * (rhoTri x ^ 2 + 1) ≤ 4 * rhoTri x ^ 3 := by
      have h1 : 0 ≤ (rhoTri x - 1) * (3 * rhoTri x ^ 2 + 2 * rhoTri x + 1) := by nlinarith
      nlinarith
    have hB2_le : 2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) ≤
        8 * Real.sin x := by
      have hden_pos : 0 < rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1) := by
        have : 0 < 4 * rhoTri x ^ 2 - 1 := by nlinarith
        positivity
      rw [div_le_iff₀ hden_pos]
      have hFact : rhoTri x ^ 4 - 1 = (rhoTri x - 1) * ((rhoTri x + 1) * (rhoTri x ^ 2 + 1)) := by ring
      rw [hFact]
      have hStep1 : 2 * ((rhoTri x - 1) * ((rhoTri x + 1) * (rhoTri x ^ 2 + 1))) ≤
          2 * ((Real.sqrt 3 * Real.sin x) * (4 * rhoTri x ^ 3)) := by
        have h1 : (rhoTri x - 1) * ((rhoTri x + 1) * (rhoTri x ^ 2 + 1)) ≤
            (Real.sqrt 3 * Real.sin x) * (4 * rhoTri x ^ 3) :=
          mul_le_mul hrho_sub hPoly (by nlinarith) (by positivity)
        linarith
      have hStep2 : 8 * Real.sin x * (rhoTri x ^ 2 * (Real.sqrt 3 * rhoTri x)) ≤
          8 * Real.sin x * (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsq3 (sq_nonneg _)
      linarith
    have hg2 : 4 * Real.sin x * (1 - 4 * Real.cos x) < -(11 * Real.sin x) := by nlinarith
    have hNegDiv : -(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) =
        -(2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) := neg_div _ _
    rw [hNegDiv]
    linarith
  have hDiffDeriv_strictMono : StrictMonoOn (fun x => melzakBDeriv x - g1Deriv x) (Set.Icc 0 (3 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => ((melzakBDeriv_hasDerivAt hx.1 (by linarith [hx.2, hpi])).sub
        (g1Deriv_hasDerivAt x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hD : HasDerivAt (fun t => melzakBDeriv t - g1Deriv t)
          ((-(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) -
            (4 * Real.sin x * (1 - 4 * Real.cos x))) x :=
        (melzakBDeriv_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2, hpi])).sub (g1Deriv_hasDerivAt x)
      rw [hD.deriv]
      exact hDeriv2 x hx
  have hDiff_strictMono : StrictMonoOn (fun x => melzakB x - g1Func x) (Set.Icc 0 (3 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => ((melzakB_hasDerivAt hx.1 (by linarith [hx.2, hpi])).sub
        (g1Func_hasDerivAt x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hD : HasDerivAt (fun t => melzakB t - g1Func t) (melzakBDeriv x - g1Deriv x) x :=
        (melzakB_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2, hpi])).sub (g1Func_hasDerivAt x)
      rw [hD.deriv]
      have h0 := hDiffDeriv_strictMono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
      have hAt0 : melzakBDeriv 0 - g1Deriv 0 = 0 := by
        rw [melzakBDeriv_zero]; unfold g1Deriv; simp
      linarith
  have hFinal := hDiff_strictMono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h0, h30⟩ h0
  have hAt0 : melzakB 0 - g1Func 0 = 0 := by rw [melzakB_zero]; unfold g1Func; simp
  linarith

/-- Helper: numerical lower bound on `melzakB x` using `rhoTri x ≥ rLo`. -/
lemma melzakB_ge_of_rho_ge {x rLo : ℝ} (hrLo : 1 ≤ rLo) (hGe : rLo ≤ rhoTri x) :
    Real.sqrt (rLo ^ 2 - 1 / 4) - Real.sqrt 3 / 2 + x / 2 - Real.pi / 12 +
      (1 / 2) * Real.arcsin (1 / (2 * rLo)) ≤ melzakB x := by
  -- Actually `f(r) = √(r² - 1/4) + (1/2) arcsin(1/(2r))` is strictly increasing for `r ≥ 1`
  -- (`f'(r) = r/√(r² - 1/4) - 1/(4 r² √(1 - 1/(4r²))) = (2r² - 1/2)/(2r √(r² - 1/4)) > 0`)!
  let f (r : ℝ) : ℝ := Real.sqrt (r ^ 2 - 1 / 4) + (1 / 2) * Real.arcsin (1 / (2 * r))
  have hMono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro r hr
      have hr0 : 0 < r := by linarith [Set.mem_Ici.1 hr]
      have h1 : ContinuousAt (fun t => Real.sqrt (t ^ 2 - 1 / 4)) r := by fun_prop
      have h2 : ContinuousAt (fun t => (1 / 2) * Real.arcsin (1 / (2 * t))) r :=
        continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by linarith)))
      exact (h1.add h2).continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hr_gt : 1 < r := hr
      have hrad : 0 < r ^ 2 - 1 / 4 := by nlinarith
      have harg_ne1 : 1 / (2 * r) ≠ 1 := by
        intro h; have : (1 : ℝ) = 2 * r := (div_eq_one_iff_eq (by linarith)).1 h; linarith
      have harg_nem1 : 1 / (2 * r) ≠ -1 := by
        have : 0 < 1 / (2 * r) := div_pos one_pos (by linarith); linarith
      have hd1 : HasDerivAt (fun t => Real.sqrt (t ^ 2 - 1 / 4)) (r / Real.sqrt (r ^ 2 - 1 / 4)) r := by
        have := ((hasDerivAt_pow 2 r).sub_const (1 / 4 : ℝ)).sqrt (ne_of_gt hrad)
        convert this using 1; ring
      have hd2 : HasDerivAt (fun t => 1 / (2 * t)) (-1 / (2 * r ^ 2)) r := by
        have := ((hasDerivAt_id' r).const_mul (2 : ℝ)).inv (by linarith)
        convert this using 1
        · ext t; simp [one_div]
        · field_simp
      have hd3 := (Real.hasDerivAt_arcsin harg_nem1 harg_ne1).comp r hd2
      exact (hd1.add (hd3.const_mul (1 / 2 : ℝ))).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hr_gt : 1 < r := hr
      have hrad : 0 < r ^ 2 - 1 / 4 := by nlinarith
      have harg_ne1 : 1 / (2 * r) ≠ 1 := by
        intro h; have : (1 : ℝ) = 2 * r := (div_eq_one_iff_eq (by linarith)).1 h; linarith
      have harg_nem1 : 1 / (2 * r) ≠ -1 := by
        have : 0 < 1 / (2 * r) := div_pos one_pos (by linarith); linarith
      have hd1 : HasDerivAt (fun t => Real.sqrt (t ^ 2 - 1 / 4)) (r / Real.sqrt (r ^ 2 - 1 / 4)) r := by
        have := ((hasDerivAt_pow 2 r).sub_const (1 / 4 : ℝ)).sqrt (ne_of_gt hrad)
        convert this using 1; ring
      have hd2 : HasDerivAt (fun t => 1 / (2 * t)) (-1 / (2 * r ^ 2)) r := by
        have := ((hasDerivAt_id' r).const_mul (2 : ℝ)).inv (by linarith)
        convert this using 1
        · ext t; simp [one_div]
        · field_simp
      have hd3 := (Real.hasDerivAt_arcsin harg_nem1 harg_ne1).comp r hd2
      have hF : HasDerivAt f
          (r / Real.sqrt (r ^ 2 - 1 / 4) +
            1 / 2 * ((Real.sqrt (1 - (1 / (2 * r)) ^ 2))⁻¹ * (-1 / (2 * r ^ 2)))) r := by
        have h := hd1.add (hd3.const_mul (1 / 2 : ℝ))
        convert h using 1
        · funext t; simp [f]
        · simp [one_div]
      rw [hF.deriv]
      have hSq : Real.sqrt (1 - (1 / (2 * r)) ^ 2) = Real.sqrt (r ^ 2 - 1 / 4) / r := by
        have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
        rw [h1, Real.sqrt_div (le_of_lt hrad), Real.sqrt_sq (by linarith)]
      rw [hSq]
      have hrad_ne : Real.sqrt (r ^ 2 - 1 / 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrad)
      have hAlg : r / Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2 * ((Real.sqrt (r ^ 2 - 1 / 4) / r)⁻¹ * (-1 / (2 * r ^ 2))) =
          (4 * r ^ 2 - 1) / (4 * r * Real.sqrt (r ^ 2 - 1 / 4)) := by
        field_simp; ring
      rw [hAlg]
      have hnum : 0 < 4 * r ^ 2 - 1 := by nlinarith
      positivity
  have h1 := hMono hrLo (le_trans hrLo hGe) hGe
  unfold melzakB
  dsimp only [f] at h1
  linarith

lemma melzakB_pi_div_three_gt : (41140 / 100000 : ℝ) < melzakB (Real.pi / 3) - Real.pi / 3 := by
  have hrho : rhoTri (Real.pi / 3) = 2 := by
    rw [rhoTri_eq_two_sin]
    have h1 : Real.pi / 3 + Real.pi / 6 = Real.pi / 2 := by ring
    rw [h1, Real.sin_pi_div_two]; ring
  unfold melzakB
  rw [hrho]
  have h1 : Real.sqrt ((2 : ℝ) ^ 2 - 1 / 4) = Real.sqrt 15 / 2 := by
    have : (2 : ℝ) ^ 2 - 1 / 4 = 15 / 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h15 : (3872983 / 1000000 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 := sqrt3_lt
  have hpiu := pi_lt_31415927
  have hasin : (25268 / 100000 : ℝ) < Real.arcsin (1 / (2 * 2 : ℝ)) := by
    have hle : Real.sin (25268 / 100000 : ℝ) < 1 / 4 := by
      have hs := sin_le_deg5 (x := (25268 / 100000 : ℝ)) (by norm_num); norm_num at hs
      rw [show (6317 / 25000 : ℝ) = 25268 / 100000 by norm_num] at hs; linarith
    have h1' : (25268 / 100000 : ℝ) = Real.arcsin (Real.sin (25268 / 100000 : ℝ)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h1']
    have h4 : (1 / (2 * 2 : ℝ)) = 1 / 4 := by norm_num
    rw [h4]
    exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hle (by norm_num)
  rw [h1]
  linarith

private lemma melzakB_eval_lb {x rLo sLo aLo : ℝ} (hr1 : 1 ≤ rLo) (hrGe : rLo ≤ rhoTri x)
    (hs0 : 0 ≤ sLo) (hsSq : sLo ^ 2 ≤ rLo ^ 2 - 1 / 4)
    (ha0 : 0 ≤ aLo) (hapi : aLo ≤ Real.pi / 2) (hsin : Real.sin aLo ≤ 1 / (2 * rLo)) :
    sLo - Real.sqrt 3 / 2 + x / 2 - Real.pi / 12 + aLo / 2 ≤ melzakB x := by
  have h1 := melzakB_ge_of_rho_ge hr1 hrGe
  have h2 : sLo ≤ Real.sqrt (rLo ^ 2 - 1 / 4) := by
    calc sLo = Real.sqrt (sLo ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ Real.sqrt (rLo ^ 2 - 1 / 4) := Real.sqrt_le_sqrt hsSq
  have h3 : aLo ≤ Real.arcsin (1 / (2 * rLo)) := by
    have : aLo = Real.arcsin (Real.sin aLo) := (Real.arcsin_sin (by linarith) hapi).symm
    rw [this]; exact Real.arcsin_le_arcsin hsin
  linarith

private lemma melzakB_knot_bounds :
    (390 / 1000 : ℝ) < melzakB (1 / 5) ∧
    (678 / 1000 : ℝ) < melzakB (9 / 25) ∧
    (937 / 1000 : ℝ) < melzakB (Real.pi / 6) ∧
    (1128 / 1000 : ℝ) < melzakB psi0 ∧
    (1458 / 1000 : ℝ) < melzakB (Real.pi / 3) := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have h3l := sqrt3_gt
  have h3u := sqrt3_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hrho : (1324 / 1000 : ℝ) ≤ rhoTri (1 / 5) := by
      unfold rhoTri
      have hc := cos_ge_deg6 (x := (1 / 5 : ℝ)) (by norm_num)
      have hs := sin_ge_deg7 (x := (1 / 5 : ℝ)) (by norm_num)
      norm_num at hc hs; nlinarith
    have h := melzakB_eval_lb (x := 1 / 5) (rLo := 1324 / 1000) (sLo := 1225 / 1000) (aLo := 387 / 1000)
      (by norm_num) hrho (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have hs := sin_le_deg5 (x := (387 / 1000 : ℝ)) (by norm_num); norm_num at hs ⊢; linarith)
    linarith
  · have hrho : (1546 / 1000 : ℝ) ≤ rhoTri (9 / 25) := by
      unfold rhoTri
      have hc := cos_ge_deg6 (x := (9 / 25 : ℝ)) (by norm_num)
      have hs := sin_ge_deg7 (x := (9 / 25 : ℝ)) (by norm_num)
      norm_num at hc hs; nlinarith
    have h := melzakB_eval_lb (x := 9 / 25) (rLo := 1546 / 1000) (sLo := 1462 / 1000) (aLo := 329 / 1000)
      (by norm_num) hrho (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have hs := sin_le_deg5 (x := (329 / 1000 : ℝ)) (by norm_num); norm_num at hs ⊢; linarith)
    linarith
  · have hrho : (1732 / 1000 : ℝ) ≤ rhoTri (Real.pi / 6) := by
      rw [rhoTri_eq_two_sin]
      have h1 : Real.pi / 6 + Real.pi / 6 = Real.pi / 3 := by ring
      rw [h1, Real.sin_pi_div_three]; linarith
    have h := melzakB_eval_lb (x := Real.pi / 6) (rLo := 1732 / 1000) (sLo := 1658 / 1000) (aLo := 73 / 250)
      (by norm_num) hrho (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have hs := sin_le_deg5 (x := (73 / 250 : ℝ)) (by norm_num); norm_num at hs ⊢; linarith)
    linarith
  · have hrho : (1856 / 1000 : ℝ) ≤ rhoTri psi0 := by
      unfold rhoTri
      have hs := sin_psi0
      have hc : (786 / 1000 : ℝ) < Real.cos psi0 := by
        have hsq := cos_psi0_sq; nlinarith [sqrt5_gt, cos_psi0_pos]
      nlinarith [sqrt5_gt]
    have h := melzakB_eval_lb (x := psi0) (rLo := 1856 / 1000) (sLo := 1787 / 1000) (aLo := 34 / 125)
      (by norm_num) hrho (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have hs := sin_le_deg5 (x := (34 / 125 : ℝ)) (by norm_num); norm_num at hs ⊢; linarith)
    linarith [psi0_bounds.1]
  · linarith [melzakB_pi_div_three_gt]

private lemma Phi0_lt_melzakB_seg {ψ : ℝ} (u v a b : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ Real.pi / 2)
    (hψ : ψ ∈ Set.Icc u v) (hMaj : ∀ t ∈ Set.Icc u v, Phi0Func t ≤ a * t + b)
    (hLu : a * u + b < melzakB u) (hLv : a * v + b < melzakB v) :
    Phi0Func ψ < melzakB ψ := by
  let lam : ℝ := (ψ - u) / (v - u)
  have hvu : 0 < v - u := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hψ.1]) (le_of_lt hvu)
  have hlam1 : lam ≤ 1 := (div_le_one hvu).2 (by linarith [hψ.2])
  have hpt : (1 - lam) * u + lam * v = ψ := by dsimp only [lam]; field_simp; ring
  have hB := melzakB_concaveOn.2 (x := u) (y := v) ⟨hu, by linarith⟩ ⟨by linarith, hv⟩
    (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, hpt] at hB
  have hLin : a * ψ + b = (1 - lam) * (a * u + b) + lam * (a * v + b) := by
    rw [← hpt]; ring
  have hStr : (1 - lam) * (a * u + b) + lam * (a * v + b) <
      (1 - lam) * melzakB u + lam * melzakB v := by
    by_cases h0' : lam = 0
    · simp [h0', hLu]
    · nlinarith [lt_of_le_of_ne hlam0 (Ne.symm h0')]
  linarith [hMaj ψ hψ]

private lemma Phi0_lt_melzakB_mid {ψ : ℝ} (h1 : 1 / 5 < ψ) (hpi3 : ψ ≤ Real.pi / 3) :
    Phi0Func ψ < melzakB ψ := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have h3l := sqrt3_gt
  have h3u := sqrt3_lt
  obtain ⟨hB_020, hB_036, hB_pi6, hB_psi0, hB_pi3⟩ := melzakB_knot_bounds
  by_cases h2 : ψ ≤ 9 / 25
  · have hMaj : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (9 / 25 : ℝ),
        Phi0Func t ≤ Phi0Func (7 / 25) + Phi0Deriv (7 / 25) * (t - 7 / 25) := fun t ht =>
      concaveIci_le_tangent Phi0Func_concaveOn (x0 := 7 / 25) (by norm_num) (by linarith [ht.1])
        (Phi0Func_hasDerivAt (ψ := 7 / 25) (by norm_num))
    have hP28 : Phi0Func (7 / 25) < 5195 / 10000 := by
      have hle : (7 / 25 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
      simp only [Phi0Func, hle, ↓reduceIte]
      have hc := cos_le_deg8 (x := (7 / 25 : ℝ)) (by norm_num)
      have hcl := cos_ge_deg2 (x := (7 / 25 : ℝ)) (by norm_num)
      norm_num at hc hcl ⊢
      have hinv : 1 + 2 * (7 / 25 : ℝ) - 5195 / 10000 < 1 / Real.cos (7 / 25) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      rw [one_div] at hinv; linarith
    have hD28 : (1700 / 1000 : ℝ) < Phi0Deriv (7 / 25) ∧ Phi0Deriv (7 / 25) < (1702 / 1000 : ℝ) := by
      have hle : (7 / 25 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
      simp only [Phi0Deriv, hle, ↓reduceIte]
      have hsl := sin_ge_deg7 (x := (7 / 25 : ℝ)) (by norm_num)
      have hsu := sin_le_deg5 (x := (7 / 25 : ℝ)) (by norm_num)
      have hcl := cos_ge_deg6 (x := (7 / 25 : ℝ)) (by norm_num)
      have hcu := cos_le_deg4 (x := (7 / 25 : ℝ)) (by norm_num)
      norm_num at hsl hsu hcl hcu ⊢
      constructor
      · have : Real.sin (7 / 25) / Real.cos (7 / 25) ^ 2 < 3 / 10 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · have : 298 / 1000 < Real.sin (7 / 25) / Real.cos (7 / 25) ^ 2 := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith
        linarith
    exact Phi0_lt_melzakB_seg (1 / 5) (9 / 25) (Phi0Deriv (7 / 25))
      (Phi0Func (7 / 25) - Phi0Deriv (7 / 25) * (7 / 25))
      (by norm_num) (by norm_num) (by linarith) ⟨by linarith, h2⟩
      (fun t ht => by linarith [hMaj t ht]) (by linarith) (by linarith)
  · push Not at h2
    by_cases h3 : ψ ≤ Real.pi / 6
    · have hMaj : ∀ t ∈ Set.Icc (9 / 25 : ℝ) (Real.pi / 6),
          Phi0Func t ≤ Phi0Func (11 / 25) + Phi0Deriv (11 / 25) * (t - 11 / 25) := fun t ht =>
        concaveIci_le_tangent Phi0Func_concaveOn (x0 := 11 / 25) (by norm_num) (by linarith [ht.1])
          (Phi0Func_hasDerivAt (ψ := 11 / 25) (by norm_num))
      have hP44 : Phi0Func (11 / 25) < 775 / 1000 := by
        have hle : (11 / 25 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
        simp only [Phi0Func, hle, ↓reduceIte]
        have hc := cos_le_deg8 (x := (11 / 25 : ℝ)) (by norm_num)
        have hcl := cos_ge_deg2 (x := (11 / 25 : ℝ)) (by norm_num)
        norm_num at hc hcl ⊢
        have hinv : 1 + 2 * (11 / 25 : ℝ) - 775 / 1000 < 1 / Real.cos (11 / 25) := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        rw [one_div] at hinv; linarith
      have hD44 : (147 / 100 : ℝ) < Phi0Deriv (11 / 25) ∧ Phi0Deriv (11 / 25) < (149 / 100 : ℝ) := by
        have hle : (11 / 25 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
        simp only [Phi0Deriv, hle, ↓reduceIte]
        have hsl := sin_ge_deg7 (x := (11 / 25 : ℝ)) (by norm_num)
        have hsu := sin_le_deg5 (x := (11 / 25 : ℝ)) (by norm_num)
        have hcl := cos_ge_deg6 (x := (11 / 25 : ℝ)) (by norm_num)
        have hcu := cos_le_deg4 (x := (11 / 25 : ℝ)) (by norm_num)
        norm_num at hsl hsu hcl hcu ⊢
        constructor
        · have : Real.sin (11 / 25) / Real.cos (11 / 25) ^ 2 < 53 / 100 := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          linarith
        · have : 51 / 100 < Real.sin (11 / 25) / Real.cos (11 / 25) ^ 2 := by
            rw [lt_div_iff₀ (by positivity)]; nlinarith
          linarith
      exact Phi0_lt_melzakB_seg (9 / 25) (Real.pi / 6) (Phi0Deriv (11 / 25))
        (Phi0Func (11 / 25) - Phi0Deriv (11 / 25) * (11 / 25))
        (by norm_num) (by linarith) (by linarith) ⟨le_of_lt h2, h3⟩
        (fun t ht => by linarith [hMaj t ht]) (by linarith) (by nlinarith)
    · push Not at h3
      by_cases h4 : ψ ≤ psi0
      · have hMaj : ∀ t ∈ Set.Icc (Real.pi / 6) psi0,
            Phi0Func t ≤ Phi0Func (Real.pi / 6) + Phi0Deriv (Real.pi / 6) * (t - Real.pi / 6) := fun t ht =>
          concaveIci_le_tangent Phi0Func_concaveOn (x0 := Real.pi / 6) (by linarith) (by linarith [ht.1])
            (Phi0Func_hasDerivAt (ψ := Real.pi / 6) (by linarith))
        have hPpi6 : Phi0Func (Real.pi / 6) < 893 / 1000 := by
          have hle : Real.pi / 6 ≤ psi0 := by linarith [psi0_bounds.1]
          simp only [Phi0Func, hle, ↓reduceIte, Real.cos_pi_div_six]
          have hinv : (11547 / 10000 : ℝ) < 1 / (Real.sqrt 3 / 2) := by
            rw [lt_div_iff₀ (by linarith)]; linarith
          linarith
        have hDpi6 : Phi0Deriv (Real.pi / 6) = 4 / 3 := by
          have hle : Real.pi / 6 ≤ psi0 := by linarith [psi0_bounds.1]
          simp only [Phi0Deriv, hle, ↓reduceIte, Real.sin_pi_div_six, Real.cos_pi_div_six]
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact Phi0_lt_melzakB_seg (Real.pi / 6) psi0 (4 / 3)
          (Phi0Func (Real.pi / 6) - (4 / 3) * (Real.pi / 6))
          (by linarith) (by linarith [psi0_bounds.1]) (by linarith [psi0_mem.2])
          ⟨le_of_lt h3, h4⟩ (fun t ht => by rw [hDpi6] at hMaj; linarith [hMaj t ht])
          (by linarith) (by linarith [psi0_bounds.2])
      · push Not at h4
        exact Phi0_lt_melzakB_seg psi0 (Real.pi / 3) 1 bSuper
          (le_of_lt psi0_mem.1) (by linarith [psi0_bounds.2]) (by linarith)
          ⟨le_of_lt h4, hpi3⟩
          (fun t ht => by
            by_cases hteq : t = psi0
            · subst hteq; simp only [Phi0Func, le_rfl, ↓reduceIte, bSuper]; linarith
            · simp only [Phi0Func, not_le.2 (lt_of_le_of_ne ht.1 (Ne.symm hteq)), ↓reduceIte]; linarith)
          (by linarith [psi0_bounds.2, bSuper_bounds.2]) (by linarith [bSuper_bounds.2])

lemma Phi0_lt_melzakB {ψ : ℝ} (h0 : 0 < ψ) (hpi3 : ψ ≤ Real.pi / 3) : Phi0Func ψ < melzakB ψ := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have h3l := sqrt3_gt
  have h3u := sqrt3_lt
  -- Region 1: `(0, 0.20]` via `(B - Phi0)'' > 0` (`-B'' < 0.98 < 1 ≤ -Phi0''`)!
  by_cases h1 : ψ ≤ 2 / 10
  · have hD2 : ∀ x ∈ Set.Ioo (0 : ℝ) (2 / 10 : ℝ),
        0 < (-(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) -
            (-(1 + Real.sin x ^ 2) / Real.cos x ^ 3) := by
      intro x hx
      have hrho_ge := rhoTri_ge_one (le_of_lt hx.1) (by linarith [hx.2])
      have hrho_le : rhoTri x < 133 / 100 := by
        unfold rhoTri
        have hc := cos_le_deg4 (le_of_lt hx.1)
        have hs := Real.sin_le (le_of_lt hx.1)
        have hx4 : x ^ 4 / 24 < 1 / 1000 := by
          have hx2 : x ^ 2 < 4 / 100 := by nlinarith [hx.1, hx.2]
          nlinarith [sq_nonneg x]
        have hlin : (1 - x ^ 2 / 2) + (1733 / 1000 : ℝ) * x < 1329 / 1000 := by
          have : 1329 / 1000 - (1 - x ^ 2 / 2 + 1733 / 1000 * x) =
              (2 / 10 - x) * (1633 / 1000 - x / 2) + 24 / 10000 := by ring
          nlinarith [hx.1, hx.2]
        nlinarith [hx.1, hx.2]
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcos_le1 : Real.cos x ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hcos_pos) (Real.cos_le_one x)
      have hPhi2 : (1 : ℝ) ≤ (1 + Real.sin x ^ 2) / Real.cos x ^ 3 := by
        rw [le_div_iff₀ (pow_pos hcos_pos 3)]; nlinarith [sq_nonneg (Real.sin x)]
      have hB2_lt : 2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) < 1 := by
        have hrad : 0 < 4 * rhoTri x ^ 2 - 1 := by nlinarith
        rw [div_lt_one (by positivity)]
        have hSq : (2 * (rhoTri x ^ 4 - 1)) ^ 2 < (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hrad)]
          set r := rhoTri x
          have hu1 : 1 ≤ r ^ 2 := by nlinarith
          have hu2 : r ^ 2 < 177 / 100 := by nlinarith
          set u := r ^ 2
          have hPolyPos : 0 < -4 * u ^ 4 + 4 * u ^ 3 + 7 * u ^ 2 - 4 := by
            by_cases hA : u ≤ 14 / 10
            · have hA1 : 0 ≤ (u - 1) * (14 / 10 - u) := mul_nonneg (by linarith) (by linarith)
              have hQuad : 47 / 10 < 4 * u + 7 - 4 * u ^ 2 := by nlinarith
              nlinarith
            · by_cases hB : u ≤ 165 / 100
              · have hQuad : 27 / 10 < 4 * u + 7 - 4 * u ^ 2 := by nlinarith
                have huSq : 196 / 100 ≤ u ^ 2 := by nlinarith
                nlinarith
              · have hQuad : 154 / 100 < 4 * u + 7 - 4 * u ^ 2 := by nlinarith
                have huSq : 272 / 100 ≤ u ^ 2 := by nlinarith
                nlinarith
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hSq
      have hNeg1 : -(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) =
          -(2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) := neg_div _ _
      have hNeg2 : -(1 + Real.sin x ^ 2) / Real.cos x ^ 3 =
          -((1 + Real.sin x ^ 2) / Real.cos x ^ 3) := neg_div _ _
      rw [hNeg1, hNeg2]
      linarith
    have hDiffDeriv_strictMono : StrictMonoOn (fun x => melzakBDeriv x - Phi0Deriv x) (Set.Icc 0 (2 / 10)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        have hEq : Phi0Deriv =ᶠ[nhds x] (fun t => 2 - Real.sin t / Real.cos t ^ 2) := by
          filter_upwards [eventually_lt_nhds (by linarith [hx.2, psi0_bounds.1] : x < psi0)] with t ht
          simp [Phi0Deriv, le_of_lt ht]
        exact ((melzakBDeriv_hasDerivAt hx.1 (by linarith [hx.2])).sub
          ((Phi0Deriv_hasDerivAt_left hx.1 (by linarith [hx.2, psi0_bounds.1])).congr_of_eventuallyEq hEq)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hEq : Phi0Deriv =ᶠ[nhds x] (fun t => 2 - Real.sin t / Real.cos t ^ 2) := by
          filter_upwards [eventually_lt_nhds (by linarith [hx.2, psi0_bounds.1] : x < psi0)] with t ht
          simp [Phi0Deriv, le_of_lt ht]
        have hD : HasDerivAt (fun t => melzakBDeriv t - Phi0Deriv t)
            ((-(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) -
              (-(1 + Real.sin x ^ 2) / Real.cos x ^ 3)) x :=
          (melzakBDeriv_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2])).sub
            ((Phi0Deriv_hasDerivAt_left (le_of_lt hx.1) (by linarith [hx.2, psi0_bounds.1])).congr_of_eventuallyEq hEq)
        rw [hD.deriv]
        exact hD2 x hx
    have hDiff_strictMono : StrictMonoOn (fun x => melzakB x - Phi0Func x) (Set.Icc 0 (2 / 10)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x hx => ((melzakB_hasDerivAt hx.1 (by linarith [hx.2])).sub
          (Phi0Func_hasDerivAt hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hD : HasDerivAt (fun t => melzakB t - Phi0Func t) (melzakBDeriv x - Phi0Deriv x) x :=
          (melzakB_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2])).sub
            (Phi0Func_hasDerivAt (le_of_lt hx.1))
        rw [hD.deriv]
        have h0' := hDiffDeriv_strictMono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
        have hAt0 : melzakBDeriv 0 - Phi0Deriv 0 = 0 := by
          rw [melzakBDeriv_zero]; simp [Phi0Deriv, le_of_lt psi0_mem.1]
        linarith
    have hF := hDiff_strictMono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h0, h1⟩ h0
    have hAt0 : melzakB 0 - Phi0Func 0 = 0 := by
      rw [melzakB_zero]; simp [Phi0Func, le_of_lt psi0_mem.1]
    linarith
  · exact Phi0_lt_melzakB_mid (by linarith) hpi3

lemma two_sin_gt_g1 {ψ : ℝ} (h0 : 0 < ψ) (h30 : ψ ≤ 3 / 10) : g1Func ψ < 2 * Real.sin ψ := by
  unfold g1Func
  have h1 := sin_ge_deg3 (le_of_lt h0)
  have h2 := sin_le_deg5 (le_of_lt h0)
  have h3 := cos_le_deg4 (le_of_lt h0)
  have hmc : ψ ^ 2 / 2 - ψ ^ 4 / 24 ≤ 1 - Real.cos ψ := by linarith
  have hprod : (ψ - ψ ^ 3 / 6) * (ψ ^ 2 / 2 - ψ ^ 4 / 24) ≤ Real.sin ψ * (1 - Real.cos ψ) :=
    mul_le_mul h1 hmc (by nlinarith [sq_nonneg ψ]) (by nlinarith)
  have h4 : 0 < 4 * ((ψ - ψ ^ 3 / 6) * (ψ ^ 2 / 2 - ψ ^ 4 / 24)) - 2 * (ψ ^ 3 / 6) := by
    have hFactor : 4 * ((ψ - ψ ^ 3 / 6) * (ψ ^ 2 / 2 - ψ ^ 4 / 24)) - 2 * (ψ ^ 3 / 6) =
        ψ ^ 3 * (5 / 3 - ψ ^ 2 / 2 + ψ ^ 4 / 36) := by ring
    rw [hFactor]
    have hQuad : 0 < 5 / 3 - ψ ^ 2 / 2 + ψ ^ 4 / 36 := by nlinarith [sq_nonneg ψ]
    exact mul_pos (pow_pos h0 3) hQuad
  linarith

lemma two_sin_gt_Phi0 {ψ : ℝ} (h0 : 0 < ψ) (hpi2 : ψ ≤ Real.pi / 2) : Phi0Func ψ < 2 * Real.sin ψ := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  by_cases hle : ψ ≤ psi0
  · -- On `(0, psi0]`, show `d(t) = 2 sin t - (2t - (1/cos t - 1))` has `d(0) = 0` and `d'(t) > 0`!
    let d (t : ℝ) : ℝ := 2 * Real.sin t - (2 * t - (1 / Real.cos t - 1))
    have hMono : StrictMonoOn d (Set.Icc 0 psi0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        have hcos : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 psi0_mem.2⟩)
        exact ((continuousAt_const.mul Real.continuous_sin.continuousAt).sub
          ((continuousAt_const.mul continuousAt_id).sub
            ((continuousAt_const.div Real.continuous_cos.continuousAt hcos).sub continuousAt_const))).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], lt_trans hx.2 psi0_mem.2⟩
        have hd : HasDerivAt d (2 * Real.cos x - 2 + Real.sin x / Real.cos x ^ 2) x := by
          have h1 := (Real.hasDerivAt_sin x).const_mul (2 : ℝ)
          have h2 := ((hasDerivAt_id' x).const_mul (2 : ℝ)).sub
            (((Real.hasDerivAt_cos x).inv (ne_of_gt hcos)).sub_const 1)
          have h3 := h1.sub h2
          unfold d; convert h3 using 1
          · ext t; simp [one_div]
          · field_simp; ring
        rw [hd.deriv]
        -- `2 cos x - 2 + sin x / cos^2 x = (sin x - 2 cos^2 x (1 - cos x)) / cos^2 x > 0`
        -- Since `1 - cos x = sin^2 x / (1 + cos x)`, `2 cos^2 x (1 - cos x) = sin x * (2 cos^2 x sin x / (1 + cos x))`
        -- and `sin x ≤ sin psi0 < 0.62`, `cos^2 x ≤ 1`, `1 + cos x > 1.78`, so `2 cos^2 x sin x / (1 + cos x) < 1.24 / 1.78 < 0.70 < 1`!
        have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, psi0_bounds.2])
        have hsin_le : Real.sin x < 62 / 100 := by
          have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) (le_of_lt psi0_mem.2) hx.2
          rw [sin_psi0] at h1; linarith [sqrt5_lt]
        have hcos_gt : 78 / 100 < Real.cos x := by
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hx.1) (by linarith [psi0_mem.2]) (le_of_lt hx.2)
          have hsq := cos_psi0_sq
          nlinarith [sqrt5_gt, cos_psi0_pos]
        have hcs := Real.cos_sq_add_sin_sq x
        have hNum : 0 < Real.sin x - 2 * Real.cos x ^ 2 * (1 - Real.cos x) := by
          -- Multiply by `1 + cos x > 0`:
          -- `(1 + cos x) * (sin x - 2 cos^2 x (1 - cos x)) = sin x * (1 + cos x - 2 cos^2 x * sin x)`!
          have hId : (1 + Real.cos x) * (Real.sin x - 2 * Real.cos x ^ 2 * (1 - Real.cos x)) =
              Real.sin x * (1 + Real.cos x - 2 * Real.cos x ^ 2 * Real.sin x) := by nlinarith
          have hFac : 0 < 1 + Real.cos x - 2 * Real.cos x ^ 2 * Real.sin x := by
            have hcos2 : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one x]
            nlinarith
          have hProd : 0 < (1 + Real.cos x) * (Real.sin x - 2 * Real.cos x ^ 2 * (1 - Real.cos x)) := by
            rw [hId]; exact mul_pos hsin_pos hFac
          exact pos_of_mul_pos_right hProd (by linarith)
        have hEq : 2 * Real.cos x - 2 + Real.sin x / Real.cos x ^ 2 =
            (Real.sin x - 2 * Real.cos x ^ 2 * (1 - Real.cos x)) / Real.cos x ^ 2 := by
          field_simp; ring
        rw [hEq]
        exact div_pos hNum (sq_pos_of_pos hcos)
    have h1 := hMono ⟨le_rfl, le_of_lt psi0_mem.1⟩ ⟨le_of_lt h0, hle⟩ h0
    have hd0 : d 0 = 0 := by simp [d]
    simp only [Phi0Func, hle, ↓reduceIte]
    dsimp only [d] at h1
    linarith
  · -- On `(psi0, π/2]`: strictly concave `2 sin t - (bSuper + t)` is positive at both endpoints `psi0` and `π/2`!
    push Not at hle
    have hSinConc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) (fun t => 2 * Real.sin t) := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
        (continuous_const.mul Real.continuous_sin).continuousOn
        (fun x _ => ((Real.hasDerivAt_sin x).const_mul (2 : ℝ)).differentiableAt.differentiableWithinAt) ?_
      intro x hx y hy hxy
      rw [interior_Icc] at hx hy
      rw [((Real.hasDerivAt_sin x).const_mul (2 : ℝ)).deriv,
          ((Real.hasDerivAt_sin y).const_mul (2 : ℝ)).deriv]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hx.1) (by linarith [hy.2]) hxy
      linarith
    let lam : ℝ := (ψ - psi0) / (Real.pi / 2 - psi0)
    have hden : 0 < Real.pi / 2 - psi0 := by linarith [psi0_mem.2]
    have hden_ne : Real.pi / 2 - psi0 ≠ 0 := ne_of_gt hden
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    have hpt : (1 - lam) * psi0 + lam * (Real.pi / 2) = ψ := by
      have h1 : (1 - lam) * psi0 + lam * (Real.pi / 2) = psi0 + lam * (Real.pi / 2 - psi0) := by ring
      rw [h1]; dsimp only [lam]; rw [div_mul_cancel₀ _ hden_ne]; ring
    have hC := hSinConc.2 (x := psi0) (y := Real.pi / 2)
      ⟨le_of_lt psi0_mem.1, le_of_lt psi0_mem.2⟩ ⟨by linarith, le_rfl⟩
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, hpt] at hC
    have hAtPsi0 : bSuper + psi0 < 2 * Real.sin psi0 := by
      rw [sin_psi0]; linarith [bSuper_bounds.2, psi0_bounds.2, sqrt5_gt]
    have hAtPi2 : bSuper + Real.pi / 2 < 2 * Real.sin (Real.pi / 2) := by
      rw [Real.sin_pi_div_two]; linarith [bSuper_bounds.2]
    simp only [Phi0Func, not_le.2 hle, ↓reduceIte]
    have hLin : bSuper + ψ = (1 - lam) * (bSuper + psi0) + lam * (bSuper + Real.pi / 2) := by
      rw [← hpt]; ring
    rw [hLin]
    have hlt0 : 0 < lam := div_pos (by linarith) hden
    nlinarith

/-- **Theorem 4.3 (Admissibility and Outward Breakpoints of `F_master`):** 100% unconditional! -/
theorem thm_4_3_Fmaster_admissible_proof :
    (666239 / 1000000 : ℝ) < psi0 ∧ psi0 < (666240 / 1000000 : ℝ) ∧
    (394219 / 1000000 : ℝ) < bSuper ∧ bSuper < (394220 / 1000000 : ℝ) ∧
    (885780 / 1000000 : ℝ) < uCap ∧ uCap < (885781 / 1000000 : ℝ) ∧
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) Fmaster ∧
    (∀ h : ℝ → ℝ, ConcaveOn ℝ (Set.Ici (0 : ℝ)) h →
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ h t) →
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ h t) →
      ∀ t : ℝ, 0 ≤ t → Fmaster t ≤ h t) ∧
    (∃ ψa ψb mab : ℝ,
      (235603 / 1000000 : ℝ) < ψa ∧ ψa < (235604 / 1000000 : ℝ) ∧
      (301291 / 1000000 : ℝ) < ψb ∧ ψb < (301292 / 1000000 : ℝ) ∧
      (1674589 / 1000000 : ℝ) < mab ∧ mab < (1674590 / 1000000 : ℝ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ψa, Fmaster t = g1Func t) ∧
      (∀ t ∈ Set.Icc ψa ψb, Fmaster t = g1Func ψa + mab * (t - ψa)) ∧
      (∀ t : ℝ, ψb ≤ t → Fmaster t = Phi0Func t)) ∧
    AdmissibleW Fmaster := by
  obtain ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hga, hpb, htan, hL, hM, hR⟩ :=
    Fmaster_eq_three_piece
  refine ⟨psi0_bounds.1, psi0_bounds.2, bSuper_bounds.1, bSuper_bounds.2,
    uCap_bounds.1, uCap_bounds.2, Fmaster_concaveOn, Fmaster_least_concave,
    ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hL, hM, hR⟩, ?_⟩
  -- Prove `AdmissibleW Fmaster`:
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  -- Derivative of `Fmaster` on `[0, ∞)` is `≥ 1`:
  have hFmaster_deriv_ge1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y - x ≤ Fmaster y - Fmaster x := by
    -- Show `t ↦ Fmaster t - t` is monotone on `[0, ∞)` piece by piece:
    have hg1_mono : MonotoneOn (fun t => g1Func t - t) (Set.Icc 0 ψa) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _ => ((g1Func_hasDerivAt t).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
      · exact fun t _ => ((g1Func_hasDerivAt t).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hD : HasDerivAt (fun s => g1Func s - s) (g1Deriv t - 1) t :=
          (g1Func_hasDerivAt t).sub (hasDerivAt_id' t)
        rw [hD.deriv]
        have h1 := g1Deriv_strictAntiOn.antitoneOn ⟨le_of_lt ht.1, by linarith [ht.2]⟩
          ⟨by linarith, by linarith⟩ (le_of_lt ht.2)
        linarith
    have hPhi0_mono : MonotoneOn (fun t => Phi0Func t - t) (Set.Ici ψb) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici ψb)
      · exact fun t ht => ((Phi0Func_hasDerivAt (by linarith [Set.mem_Ici.1 ht])).sub
          (hasDerivAt_id' t)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact ((Phi0Func_hasDerivAt (by linarith [Set.mem_Ioi.1 ht])).sub
          (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have hD : HasDerivAt (fun s => Phi0Func s - s) (Phi0Deriv t - 1) t :=
          (Phi0Func_hasDerivAt (by linarith [Set.mem_Ioi.1 ht])).sub (hasDerivAt_id' t)
        rw [hD.deriv]
        by_cases hle : t ≤ psi0
        · have h1 := Phi0Deriv_antitoneOn (by change (0 : ℝ) ≤ t; linarith [Set.mem_Ioi.1 ht, hb1])
            (le_of_lt psi0_mem.1) hle
          have hAt : Phi0Deriv psi0 = 1 := by
            simp only [Phi0Deriv, le_rfl, ↓reduceIte, sin_psi0, cos_psi0_sq,
              div_self (by linarith [sqrt5_gt] : (Real.sqrt 5 - 1) / 2 ≠ 0)]
            norm_num
          linarith
        · simp [Phi0Deriv, hle]
    have hPiece : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, t ≤ u → (u - t) ≤ Fmaster u - Fmaster t := by
      -- Combine the 3 monotone pieces `[0, ψa]`, `[ψa, ψb]`, `[ψb, ∞)`!
      have hStep1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ψa → b - a ≤ Fmaster b - Fmaster a := by
        intro a b ha hab hb
        rw [hL a ⟨ha, le_trans hab hb⟩, hL b ⟨le_trans ha hab, hb⟩]
        linarith [hg1_mono ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hab, hb⟩ hab]
      have hStep2 : ∀ a b : ℝ, ψa ≤ a → a ≤ b → b ≤ ψb → b - a ≤ Fmaster b - Fmaster a := by
        intro a b ha hab hb
        rw [hM a ⟨ha, le_trans hab hb⟩, hM b ⟨le_trans ha hab, hb⟩]
        nlinarith
      have hStep3 : ∀ a b : ℝ, ψb ≤ a → a ≤ b → b - a ≤ Fmaster b - Fmaster a := by
        intro a b ha hab
        rw [hR a ha, hR b (le_trans ha hab)]
        linarith [hPhi0_mono ha (le_trans ha hab) hab]
      intro t ht u htu
      by_cases ht1 : t ≤ ψa
      · by_cases hu1 : u ≤ ψa
        · exact hStep1 t u ht htu hu1
        · by_cases hu2 : u ≤ ψb
          · linarith [hStep1 t ψa ht ht1 le_rfl, hStep2 ψa u le_rfl (le_of_not_ge hu1) hu2]
          · linarith [hStep1 t ψa ht ht1 le_rfl, hStep2 ψa ψb le_rfl (by linarith) le_rfl,
              hStep3 ψb u le_rfl (le_of_not_ge hu2)]
      · by_cases ht2 : t ≤ ψb
        · by_cases hu2 : u ≤ ψb
          · exact hStep2 t u (le_of_not_ge ht1) htu hu2
          · linarith [hStep2 t ψb (le_of_not_ge ht1) ht2 le_rfl, hStep3 ψb u le_rfl (le_of_not_ge hu2)]
        · exact hStep3 t u (le_of_not_ge ht2) htu
    intro x y hx hxy
    exact hPiece x hx y hxy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContinuousOn Fmaster [0, π/2]:
    -- Prove piecewise continuity on `[0, ψa]`, `[ψa, ψb]`, `[ψb, π/2]`:
    have hc1 : ContinuousOn Fmaster (Set.Icc 0 ψa) :=
      (show Continuous g1Func by unfold g1Func; fun_prop).continuousOn.congr (fun t ht => hL t ht)
    have hc2 : ContinuousOn Fmaster (Set.Icc ψa ψb) :=
      (show Continuous (fun t => g1Func ψa + mab * (t - ψa)) by fun_prop).continuousOn.congr (fun t ht => hM t ht)
    have hc3 : ContinuousOn Fmaster (Set.Icc ψb (Real.pi / 2)) :=
      (show ContinuousOn Phi0Func (Set.Icc ψb (Real.pi / 2)) from
        fun t ht => (Phi0Func_hasDerivAt (by linarith [ht.1])).continuousAt.continuousWithinAt).congr
        (fun t ht => hR t ht.1)
    have hU12 : Set.Icc (0 : ℝ) ψb = Set.Icc 0 ψa ∪ Set.Icc ψa ψb :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hc12 : ContinuousOn Fmaster (Set.Icc 0 ψb) := by
      rw [hU12]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hU123 : Set.Icc (0 : ℝ) (Real.pi / 2) = Set.Icc 0 ψb ∪ Set.Icc ψb (Real.pi / 2) :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    rw [hU123]
    exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  · -- `Fmaster 0 = 0`:
    rw [hL 0 ⟨le_rfl, by linarith⟩]; unfold g1Func; simp
  · -- (A1) slope floor:
    intro x y hx hxy _
    exact hFmaster_deriv_ge1 x y hx hxy
  · -- (A2) chord base `Fmaster ψ < 2 sin ψ` on `(0, π/2]`:
    intro ψ h0 hpi2
    by_cases h1 : ψ ≤ ψa
    · rw [hL ψ ⟨le_of_lt h0, h1⟩]; exact two_sin_gt_g1 h0 (by linarith)
    · by_cases h2 : ψ ≤ ψb
      · rw [hM ψ ⟨le_of_not_ge h1, h2⟩]
        -- Convex combination on `[ψa, ψb]` below concave `2 sin`:
        have hSinConc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) (fun t => 2 * Real.sin t) := by
          refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
            (continuous_const.mul Real.continuous_sin).continuousOn
            (fun x _ => ((Real.hasDerivAt_sin x).const_mul (2 : ℝ)).differentiableAt.differentiableWithinAt) ?_
          intro x hx y hy hxy
          rw [interior_Icc] at hx hy
          rw [((Real.hasDerivAt_sin x).const_mul (2 : ℝ)).deriv,
              ((Real.hasDerivAt_sin y).const_mul (2 : ℝ)).deriv]
          linarith [Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hx.1) (by linarith [hy.2]) hxy]
        let lam : ℝ := (ψ - ψa) / (ψb - ψa)
        have hba : 0 < ψb - ψa := by linarith
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
        have hlam1 : lam ≤ 1 := (div_le_one hba).2 (by linarith)
        have hpt : (1 - lam) * ψa + lam * ψb = ψ := by dsimp only [lam]; field_simp; ring
        have hVal : g1Func ψa + mab * (ψ - ψa) = (1 - lam) * g1Func ψa + lam * Phi0Func ψb := by
          rw [← htan]; dsimp only [lam]; field_simp; ring
        have hC := hSinConc.2 (x := ψa) (y := ψb) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
        simp only [smul_eq_mul, hpt] at hC
        have hA := two_sin_gt_g1 (by linarith : 0 < ψa) (by linarith)
        have hB := two_sin_gt_Phi0 (by linarith : 0 < ψb) (by linarith)
        rw [hVal]
        have hlt0 : 0 < lam := div_pos (by linarith) hba
        nlinarith
      · rw [hR ψ (le_of_not_ge h2)]; exact two_sin_gt_Phi0 h0 hpi2
  · -- (A3) concave Melzak barrier `Fmaster ψ < melzakB ψ` on `(0, π/3]`:
    intro ψ h0 hpi3
    by_cases h1 : ψ ≤ ψa
    · rw [hL ψ ⟨le_of_lt h0, h1⟩]; exact g1_lt_melzakB h0 (by linarith)
    · by_cases h2 : ψ ≤ ψb
      · rw [hM ψ ⟨le_of_not_ge h1, h2⟩]
        let lam : ℝ := (ψ - ψa) / (ψb - ψa)
        have hba : 0 < ψb - ψa := by linarith
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
        have hlam1 : lam ≤ 1 := (div_le_one hba).2 (by linarith)
        have hpt : (1 - lam) * ψa + lam * ψb = ψ := by dsimp only [lam]; field_simp; ring
        have hVal : g1Func ψa + mab * (ψ - ψa) = (1 - lam) * g1Func ψa + lam * Phi0Func ψb := by
          rw [← htan]; dsimp only [lam]; field_simp; ring
        have hC := melzakB_concaveOn.2 (x := ψa) (y := ψb) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
        simp only [smul_eq_mul, hpt] at hC
        have hA := g1_lt_melzakB (by linarith : 0 < ψa) (by linarith)
        have hB := Phi0_lt_melzakB (by linarith : 0 < ψb) (by linarith)
        rw [hVal]
        have hlt0 : 0 < lam := div_pos (by linarith) hba
        nlinarith
      · rw [hR ψ (le_of_not_ge h2)]; exact Phi0_lt_melzakB h0 hpi3
  · -- (A4) large-cherry ceiling on `[π/3, π/2]`:
    intro ψ hpi3 _
    have hgt : ψb ≤ ψ := by linarith
    have hgt0 : psi0 < ψ := by linarith [psi0_bounds.2]
    rw [hR ψ hgt]
    simp only [Phi0Func, not_le.2 hgt0, ↓reduceIte]
    linarith [bSuper_bounds.2, melzakB_pi_div_three_gt]

/-! ### Reusable Corollaries for Sections 6–8 (`phi064`, `Phi064`, `L_{0.31}^+`) -/

lemma Fmaster_monotoneOn : MonotoneOn Fmaster (Set.Ici (0 : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨ψa, ψb, mab, ha1, ha2, hb1, hb2, hm1, hm2, hL, hM, hR⟩, _⟩ :=
    thm_4_3_Fmaster_admissible_proof
  intro x hx y hy hxy
  -- Since `Fmaster` is `g1Func` (`g1' ≥ 1.4 > 0`), tangent (`mab > 1`), `Phi0Func` (`Phi0' ≥ 1 > 0`),
  -- `Fmaster` is monotone on `[0, ∞)`!
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ψa → Fmaster a ≤ Fmaster b := by
    intro a b ha hab hb
    rw [hL a ⟨ha, le_trans hab hb⟩, hL b ⟨le_trans ha hab, hb⟩]
    have hMono : MonotoneOn g1Func (Set.Icc 0 (3 / 10)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _ => (g1Func_hasDerivAt t).continuousAt.continuousWithinAt
      · exact fun t _ => (g1Func_hasDerivAt t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(g1Func_hasDerivAt t).deriv]
        have := g1Deriv_strictAntiOn.antitoneOn ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt ht.2)
        unfold g1Deriv at this ⊢
        have hc1 := cos_le_deg4 (x := (3 / 10 : ℝ)) (by norm_num)
        have hc2 := cos_ge_deg2 (x := (3 / 5 : ℝ)) (by norm_num)
        norm_num at hc1 hc2
        rw [show (2 : ℝ) * (3 / 10 : ℝ) = 3 / 5 by norm_num] at this
        linarith
    exact hMono ⟨ha, by linarith⟩ ⟨le_trans ha hab, by linarith⟩ hab
  have h2 : ∀ a b : ℝ, ψa ≤ a → a ≤ b → b ≤ ψb → Fmaster a ≤ Fmaster b := by
    intro a b ha hab hb
    rw [hM a ⟨ha, le_trans hab hb⟩, hM b ⟨le_trans ha hab, hb⟩]; nlinarith
  have h3 : ∀ a b : ℝ, ψb ≤ a → a ≤ b → Fmaster a ≤ Fmaster b := by
    intro a b ha hab
    rw [hR a ha, hR b (le_trans ha hab)]
    have hMono : MonotoneOn Phi0Func (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t ht => (Phi0Func_hasDerivAt ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact (Phi0Func_hasDerivAt (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht; rw [(Phi0Func_hasDerivAt (le_of_lt ht)).deriv]
        by_cases hle : t ≤ psi0
        · have hAt : Phi0Deriv psi0 = 1 := by
            simp only [Phi0Deriv, le_rfl, ↓reduceIte, sin_psi0, cos_psi0_sq,
              div_self (by linarith [sqrt5_gt] : (Real.sqrt 5 - 1) / 2 ≠ 0)]; norm_num
          linarith [Phi0Deriv_antitoneOn (le_of_lt ht) (le_of_lt psi0_mem.1) hle]
        · simp [Phi0Deriv, hle]
    exact hMono (by change (0 : ℝ) ≤ a; linarith) (by change (0 : ℝ) ≤ b; linarith) hab
  by_cases hx1 : x ≤ ψa
  · by_cases hy1 : y ≤ ψa
    · exact h1 x y hx hxy hy1
    · by_cases hy2 : y ≤ ψb
      · exact le_trans (h1 x ψa hx hx1 le_rfl) (h2 ψa y le_rfl (le_of_not_ge hy1) hy2)
      · exact le_trans (le_trans (h1 x ψa hx hx1 le_rfl) (h2 ψa ψb le_rfl (by linarith) le_rfl))
          (h3 ψb y le_rfl (le_of_not_ge hy2))
  · by_cases hx2 : x ≤ ψb
    · by_cases hy2 : y ≤ ψb
      · exact h2 x y (le_of_not_ge hx1) hxy hy2
      · exact le_trans (h2 x ψb (le_of_not_ge hx1) hx2 le_rfl) (h3 ψb y le_rfl (le_of_not_ge hy2))
    · exact h3 x y (le_of_not_ge hx2) hxy

lemma Phi064_monotoneOn : MonotoneOn Phi064 (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  unfold Phi064 phi064 phiMaster
  have hF := Fmaster_monotoneOn hx.1 hy.1 hxy
  have : min (Fmaster x / 2) (64 / 100 : ℝ) ≤ min (Fmaster y / 2) (64 / 100 : ℝ) :=
    min_le_min (by linarith) le_rfl
  linarith

lemma phi064_concaveOn : ConcaveOn ℝ (Set.Ici (0 : ℝ)) phi064 := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  unfold phi064 phiMaster
  have hF := Fmaster_concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hF ⊢
  rw [le_min_iff]
  constructor
  · have h1 := min_le_left (Fmaster x / 2) (64 / 100 : ℝ)
    have h2 := min_le_left (Fmaster y / 2) (64 / 100 : ℝ)
    nlinarith
  · have h1 := min_le_right (Fmaster x / 2) (64 / 100 : ℝ)
    have h2 := min_le_right (Fmaster y / 2) (64 / 100 : ℝ)
    nlinarith

lemma phi064_add_le_Phi064_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    phi064 u + phi064 v ≤ Phi064 ((u + v) / 2) := by
  unfold Phi064
  have hC := phi064_concaveOn.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hC
  have hpt : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [hpt] at hC
  linarith

lemma Fmaster_le_L031 {ψ : ℝ} (h0 : 0 ≤ ψ) :
    Fmaster ψ ≤ (5423 / 100000 : ℝ) + (166364 / 100000 : ℝ) * ψ := by
  -- Directly from the affine-envelope definition of `Fmaster`: just check `L_{0.31}^+` majorizes
  -- `g1Func` on `[0, 0.30]` and `Phi0Func` on `[0, ∞)`!
  -- Actually `L_{0.31}^+` lies strictly above the tangent to `Phi0Func` at `0.31`, which lies above `Phi0Func`
  -- everywhere on `[0, ∞)` and above `g1Func` on `[0, 0.30]`!
  have hTanP : ∀ t : ℝ, 0 ≤ t →
      Phi0Func t ≤ Phi0Func (31 / 100) + Phi0Deriv (31 / 100) * (t - 31 / 100) := fun t ht =>
    concaveIci_le_tangent Phi0Func_concaveOn (x0 := 31 / 100) (by norm_num) ht
      (Phi0Func_hasDerivAt (ψ := 31 / 100) (by norm_num))
  have hD31_ub : Phi0Deriv (31 / 100) < (166364 / 100000 : ℝ) := by
    have hle : (31 / 100 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
    simp only [Phi0Deriv, hle, ↓reduceIte]
    have hsl := sin_ge_deg7 (x := (31 / 100 : ℝ)) (by norm_num)
    have hcu := cos_le_deg8 (x := (31 / 100 : ℝ)) (by norm_num)
    have hcl := cos_ge_deg2 (x := (31 / 100 : ℝ)) (by norm_num)
    norm_num at hsl hcu hcl ⊢
    have hcos_pos : 0 < Real.cos (31 / 100 : ℝ) := by linarith
    have : 33636 / 100000 < Real.sin (31 / 100 : ℝ) / Real.cos (31 / 100 : ℝ) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hcos_pos)]; nlinarith
    linarith
  have hMajP : ∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ (5423 / 100000 : ℝ) + (166364 / 100000 : ℝ) * t := by
    intro t ht
    have hP31' : Phi0Func (31 / 100) < (569949 / 1000000 : ℝ) := by
      have hle : (31 / 100 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
      simp only [Phi0Func, hle, ↓reduceIte]
      have hc := cos_le_deg8 (x := (31 / 100 : ℝ)) (by norm_num)
      have hcl := cos_ge_deg2 (x := (31 / 100 : ℝ)) (by norm_num)
      norm_num at hc hcl ⊢
      have hinv : 1 + 2 * (31 / 100 : ℝ) - 569949 / 1000000 < 1 / Real.cos (31 / 100) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      rw [one_div] at hinv
      linarith
    have hD31' : (166361 / 100000 : ℝ) < Phi0Deriv (31 / 100) := by
      have hle : (31 / 100 : ℝ) ≤ psi0 := by linarith [psi0_bounds.1]
      simp only [Phi0Deriv, hle, ↓reduceIte]
      have hsu := sin_le_deg9 (x := (31 / 100 : ℝ)) (by norm_num)
      have hcl := cos_ge_deg10 (x := (31 / 100 : ℝ)) (by norm_num)
      norm_num at hsu hcl ⊢
      have : Real.sin (31 / 100) / Real.cos (31 / 100) ^ 2 < 33639 / 100000 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have h1 := hTanP t ht
    by_cases hle : t ≤ 31 / 100
    · nlinarith [hD31_ub]
    · nlinarith [hD31_ub]
  have hMajG : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ),
      g1Func t ≤ (5423 / 100000 : ℝ) + (166364 / 100000 : ℝ) * t := by
    intro t ht
    have hTanG := concave_le_tangent g1Func_concaveOn (x0 := 6 / 25) (by norm_num) ht (g1Func_hasDerivAt (6 / 25))
    have hG24 : g1Func (6 / 25) < (4528 / 10000 : ℝ) := by
      unfold g1Func
      have hs := sin_ge_deg7 (x := (6 / 25 : ℝ)) (by norm_num)
      have hc := cos_le_deg8 (x := (6 / 25 : ℝ)) (by norm_num)
      norm_num at hs hc ⊢; nlinarith
    have hDG24 : (1662 / 1000 : ℝ) < g1Deriv (6 / 25) ∧ g1Deriv (6 / 25) < (1663 / 1000 : ℝ) := by
      unfold g1Deriv
      have hc1l := cos_ge_deg6 (x := (6 / 25 : ℝ)) (by norm_num)
      have hc1u := cos_le_deg8 (x := (6 / 25 : ℝ)) (by norm_num)
      have hc2l := cos_ge_deg6 (x := (12 / 25 : ℝ)) (by norm_num)
      have hc2u := cos_le_deg8 (x := (12 / 25 : ℝ)) (by norm_num)
      norm_num at hc1l hc1u hc2l hc2u ⊢
      constructor <;> linarith
    nlinarith [ht.1, ht.2]
  -- Apply `Fmaster_least_concave` to the affine (hence concave!) function `t ↦ 0.05423 + 1.66364 * t`:
  have hAffConc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => (5423 / 100000 : ℝ) + (166364 / 100000 : ℝ) * t) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : a * (5423 / 100000 + 166364 / 100000 * x) + b * (5423 / 100000 + 166364 / 100000 * y) =
        (a + b) * (5423 / 100000) + 166364 / 100000 * (a * x + b * y) := by ring
    rw [h1, hab, one_mul]
  exact Fmaster_least_concave _ hAffConc hMajG hMajP ψ h0

end Lane2

end MPSHorseshoe
end