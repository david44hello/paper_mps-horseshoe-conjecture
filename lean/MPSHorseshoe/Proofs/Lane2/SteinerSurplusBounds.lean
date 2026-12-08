/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit

/-!
# Quantitative One-Dimensional Bounds for the Circle-Steiner Surplus (Appendix C)

100%-unconditional elementary calculus and outward-rounded numerical bounds feeding
`thm_8_1_steiner_surplus_proof` (Theorem 8.1):
- Part A cap-surplus exit for `ψ ≥ 0.964`;
- Step 0 second-derivative floor `g''(θ)` (Eq. C.1) and quadratic Taylor lower bound;
- Step 1 base-case bounds on `σ_base` (universal floor `0.034983`, linear slope `0.3776`,
  and non-extreme floor `> 0.0780` for `ψ̃₂ ≤ 1.46`);
- Step 2 per-step cherry bounds (medium `[0.50, 0.98]`, Case-II linear `0.55 ψ`,
  and small-cherry quadratic `0.25 β² / ψ` on `(0, 0.50]`);
- Step 3 large-cherry bounds (`H`, `𝒥₁`, `𝒥₂`, negative-exit bound, and `δ₀ ≥ 0.1350`).
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Helper Definitions and `Fmaster` Piece/Majorant Lemmas -/

private lemma sin_concaveOn_Icc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) Real.continuous_sin.continuousOn
    (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(Real.hasDerivAt_sin x).deriv, (Real.hasDerivAt_sin y).deriv]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hx.1) (le_of_lt hy.2) hxy

private lemma convex_comb_lt {a b c v lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hva : v < a) (hvb : v < b) (hc : (1 - lam) * a + lam * b ≤ c) : v < c := by
  by_cases h0 : lam = 0
  · subst h0; linarith
  · have h1 : (1 - lam) * v ≤ (1 - lam) * a := mul_le_mul_of_nonneg_left (le_of_lt hva) (by linarith)
    have h2 : lam * v < lam * b := mul_lt_mul_of_pos_left hvb (lt_of_le_of_ne hlam0 (Ne.symm h0))
    linarith

/-- Half-piece `β₀(ψ) = (ψ - ϑ₀(ψ)) / 2` corresponding to the Melzak minimizer `ϑ₀(ψ)`. -/
noncomputable def betaZero (ψ : ℝ) : ℝ :=
  (ψ - thetaZero ψ) / 2

/-- Half-minimizer `δ₀(ψ) = ϑ₀(ψ) / 2`. -/
noncomputable def deltaZero (ψ : ℝ) : ℝ :=
  thetaZero ψ / 2

/-- Base-case sine surplus `h₂(u) = 2 sin u - F_master(u)`. -/
noncomputable def h2Func (u : ℝ) : ℝ :=
  2 * Real.sin u - Fmaster u

lemma Fmaster_admissible : AdmissibleW Fmaster :=
  thm_4_3_Fmaster_admissible_proof.2.2.2.2.2.2.2.2.2

lemma Fmaster_eq_g1_on_0235 {ψ : ℝ} (h0 : 0 ≤ ψ) (hhi : ψ ≤ 235 / 1000) :
    Fmaster ψ = g1Func ψ := by
  obtain ⟨ψa, _, _, hψa_lo, _, _, _, _, _, _, _, _, hP1, _, _⟩ := Fmaster_eq_three_piece
  exact hP1 ψ ⟨h0, by linarith⟩

lemma Fmaster_eq_Phi0_ge_0305 {ψ : ℝ} (hlo : 305 / 1000 ≤ ψ) :
    Fmaster ψ = Phi0Func ψ := by
  obtain ⟨_, ψb, _, _, _, _, hψb_hi, _, _, _, _, _, _, _, hP3⟩ := Fmaster_eq_three_piece
  exact hP3 ψ (by linarith)

lemma Fmaster_eq_linear_ge_psi0 {ψ : ℝ} (hlo : psi0 ≤ ψ) :
    Fmaster ψ = bSuper + ψ := by
  have h0305 : 305 / 1000 ≤ ψ := by linarith [psi0_bounds.1]
  rw [Fmaster_eq_Phi0_ge_0305 h0305]
  unfold Phi0Func
  by_cases h : ψ = psi0
  · subst h
    simp only [le_refl, ↓reduceIte]
    unfold bSuper; ring
  · have hgt : ¬(ψ ≤ psi0) := not_le.2 (lt_of_le_of_ne hlo (Ne.symm h))
    simp [hgt]

lemma Fmaster_le_two_mul {ψ : ℝ} (h0 : 0 ≤ ψ) : Fmaster ψ ≤ 2 * ψ := by
  have hS : (2 * ψ + 0) ∈ {y : ℝ | ∃ a b : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧ a * ψ + b = y} := by
    refine ⟨2, 0, ?_, ?_, rfl⟩
    · intro t ht
      unfold g1Func
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, pi_gt_31415926]⟩
      have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
      nlinarith
    · intro t ht
      unfold Phi0Func
      split_ifs with hle
      · have hcpos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hle psi0_mem.2⟩
        have h1 : 1 ≤ 1 / Real.cos t := (one_le_div hcpos).2 (Real.cos_le_one t)
        linarith
      · have hgt : psi0 < t := lt_of_not_ge hle
        linarith [psi0_bounds.1, bSuper_bounds.2]
  have hBdd : BddBelow {y : ℝ | ∃ a b : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧ a * ψ + b = y} := by
    refine ⟨Phi0Func ψ, ?_⟩
    rintro y ⟨a, b, _, hPhi, rfl⟩
    exact hPhi ψ h0
  unfold Fmaster
  simpa using csInf_le hBdd hS

lemma Fmaster_le_bSuper_add {ψ : ℝ} (h0 : 0 ≤ ψ) : Fmaster ψ ≤ bSuper + ψ := by
  have hS : (1 * ψ + bSuper) ∈ {y : ℝ | ∃ a b : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧ a * ψ + b = y} := by
    refine ⟨1, bSuper, ?_, ?_, rfl⟩
    · intro t ht
      unfold g1Func
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, pi_gt_31415926]⟩
      have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
      linarith [bSuper_bounds.1, ht.2, mul_nonneg hsin (sub_nonneg.2 hcos)]
    · intro t ht
      unfold Phi0Func
      split_ifs with hle
      · suffices h : (1 / Real.cos psi0 - 1) - psi0 ≤ (1 / Real.cos t - 1) - t by
          unfold bSuper; linarith
        let f : ℝ → ℝ := fun u => 1 / Real.cos u - 1 - u
        have hfDeriv : ∀ u ∈ Set.Icc t psi0, HasDerivAt f (Real.sin u / Real.cos u ^ 2 - 1) u := by
          intro u hu
          have hcne : Real.cos u ≠ 0 := ne_of_gt
            (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt hu.2 psi0_mem.2⟩)
          have h1 : HasDerivAt (fun x => (Real.cos x)⁻¹) (-( -Real.sin u) / Real.cos u ^ 2) u :=
            (Real.hasDerivAt_cos u).inv hcne
          have h2 := (h1.fun_sub (hasDerivAt_const u (1 : ℝ))).fun_sub (hasDerivAt_id' u)
          have hEq : f = fun x => (Real.cos x)⁻¹ - 1 - x := by ext x; simp [f, one_div]
          rw [hEq]
          convert h2 using 1; ring
        have hAnti : AntitoneOn f (Set.Icc t psi0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc t psi0)
          · intro u hu; exact (hfDeriv u hu).continuousAt.continuousWithinAt
          · intro u hu; exact (hfDeriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
          · intro u hu
            have huI := interior_subset hu
            rw [(hfDeriv u huI).deriv]
            have hcpos : 0 < Real.cos u :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [huI.1, Real.pi_pos], lt_of_le_of_lt huI.2 psi0_mem.2⟩
            rw [sub_nonpos, div_le_one (sq_pos_of_pos hcpos)]
            have hsin_le : Real.sin u ≤ Real.sin psi0 :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [huI.1, Real.pi_pos])
                (le_of_lt psi0_mem.2) huI.2
            have hcos_ge : Real.cos psi0 ≤ Real.cos u :=
              Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [huI.1]) (by linarith [psi0_mem.2]) huI.2
            have hsq : Real.cos psi0 ^ 2 ≤ Real.cos u ^ 2 := by nlinarith [cos_psi0_pos]
            rw [cos_psi0_sq, ← sin_psi0] at hsq
            linarith
        exact hAnti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · linarith
  have hBdd : BddBelow {y : ℝ | ∃ a b : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧ a * ψ + b = y} := by
    refine ⟨Phi0Func ψ, ?_⟩
    rintro y ⟨a, b, _, hPhi, rfl⟩
    exact hPhi ψ h0
  have hle : Fmaster ψ ≤ 1 * ψ + bSuper := csInf_le hBdd hS
  linarith

lemma Fmaster_diff_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y - x ≤ Fmaster y - Fmaster x := by
  by_cases hy : y ≤ Real.pi / 2
  · exact Fmaster_admissible.2.2.1 x y hx hxy hy
  · push Not at hy
    by_cases hx2 : x ≤ Real.pi / 2
    · have h1 := Fmaster_admissible.2.2.1 x (Real.pi / 2) hx hx2 le_rfl
      have h2 : Fmaster y = bSuper + y := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_mem.2])
      have h3 : Fmaster (Real.pi / 2) = bSuper + Real.pi / 2 := Fmaster_eq_linear_ge_psi0 (le_of_lt psi0_mem.2)
      linarith
    · push Not at hx2
      have h2 : Fmaster y = bSuper + y := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_mem.2])
      have h3 : Fmaster x = bSuper + x := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_mem.2])
      linarith

lemma Fmaster_cap_surplus_ge_0964 {ψ : ℝ} (hlo : 964 / 1000 ≤ ψ) :
    (780 / 10000 : ℝ) < Fmaster ψ - Phi064 ψ := by
  have hlin : Fmaster ψ = bSuper + ψ := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2])
  have hcap : Phi064 ψ ≤ 128 / 100 := by
    unfold Phi064 phi064; linarith [min_le_right (phiMaster ψ) (64 / 100 : ℝ)]
  linarith [bSuper_bounds.1]

/-! ### Step 0: Elementary Second-Derivative Floor `g''(θ)` and Quadratic Taylor Bound -/

/-- First derivative `g'(θ) = r sin θ / √(r² + 1 - 2 r cos θ) - 1 / 2`. -/
noncomputable def melzakGDeriv (ψ θ : ℝ) : ℝ :=
  rhoTri ψ * Real.sin θ / Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos θ) - 1 / 2

/-- Second derivative `g''(θ) = r (r - cos θ) (r cos θ - 1) / (D √D)`. -/
noncomputable def melzakGDeriv2 (ψ θ : ℝ) : ℝ :=
  let r := rhoTri ψ
  let D := r ^ 2 + 1 - 2 * r * Real.cos θ
  r * (r - Real.cos θ) * (r * Real.cos θ - 1) / (D * Real.sqrt D)

lemma melzakG_hasDerivAt' {ψ θ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    HasDerivAt (melzakG ψ) (melzakGDeriv ψ θ) θ :=
  melzakG_hasDerivAt h0 hpi

lemma melzakGDeriv_hasDerivAt {ψ θ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    HasDerivAt (melzakGDeriv ψ) (melzakGDeriv2 ψ θ) θ := by
  set r := rhoTri ψ
  have hr : 1 < r := rhoTri_gt_one h0 hpi
  set D := r ^ 2 + 1 - 2 * r * Real.cos θ
  have hDpos : 0 < D := by
    have := Real.cos_le_one θ; dsimp only [D]; nlinarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hsqPos : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hsqNe : Real.sqrt D ≠ 0 := ne_of_gt hsqPos
  have hDderiv : HasDerivAt (fun u => r ^ 2 + 1 - 2 * r * Real.cos u) (2 * r * Real.sin θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub (r ^ 2 + 1)
    convert h1 using 1; ring
  have hSqDeriv : HasDerivAt (fun u => Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u))
      (r * Real.sin θ / Real.sqrt D) θ := by
    have h1 := hDderiv.sqrt hDne
    convert h1 using 1; dsimp only [D]; field_simp
  have hNumDeriv : HasDerivAt (fun u => r * Real.sin u) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  have hQ := (hNumDeriv.fun_div hSqDeriv hsqNe).fun_sub (hasDerivAt_const θ (1 / 2 : ℝ))
  have hEq : melzakGDeriv ψ = fun u => r * Real.sin u / Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) - 1 / 2 := rfl
  rw [hEq]
  convert hQ using 1
  unfold melzakGDeriv2
  have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hDpos)
  have hcs := Real.cos_sq_add_sin_sq θ
  change r * (r - Real.cos θ) * (r * Real.cos θ - 1) / (D * Real.sqrt D) =
    (r * Real.cos θ * Real.sqrt D - r * Real.sin θ * (r * Real.sin θ / Real.sqrt D)) / Real.sqrt D ^ 2 - 0
  rw [sub_zero, hsq2, div_eq_div_iff (mul_ne_zero hDne hsqNe) hDne]
  have hLHS : r * (r - Real.cos θ) * (r * Real.cos θ - 1) * D =
      (r * Real.cos θ * D - r ^ 2 * Real.sin θ ^ 2) * D := by
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    dsimp only [D]; rw [hs2]; ring
  have hRHS : (r * Real.cos θ * Real.sqrt D - r * Real.sin θ * (r * Real.sin θ / Real.sqrt D)) * (D * Real.sqrt D) =
      (r * Real.cos θ * D - r ^ 2 * Real.sin θ ^ 2) * D := by
    field_simp [hsqNe]; nlinarith [hsq2]
  linarith

/-- General 1D left-side quadratic Taylor bound: if `f' b = 0` and `c ≤ f''` on `[a, b]`,
    then `f b + (c / 2) * (b - x)² ≤ f x` for all `x ∈ [a, b]`. -/
lemma taylor_quad_lower_left {f f' f'' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hfb : f' b = 0) (hf'' : ∀ x ∈ Set.Icc a b, c ≤ f'' x) :
    ∀ x ∈ Set.Icc a b, f b + (c / 2) * (b - x) ^ 2 ≤ f x := by
  let h : ℝ → ℝ := fun x => f x - f b - (c / 2) * (b - x) ^ 2
  let h' : ℝ → ℝ := fun x => f' x + c * (b - x)
  have hh' : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => (c / 2) * (b - u) ^ 2) (-c * (b - x)) x := by
      have hsub : HasDerivAt (fun u => b - u) (-1) x := by
        convert (hasDerivAt_const x b).fun_sub (hasDerivAt_id' x) using 1; ring
      have hpow := hsub.pow 2
      have hmul := hpow.const_mul (c / 2)
      convert hmul using 1; ring
    have h2 := ((hf x hx).fun_sub (hasDerivAt_const x (f b))).fun_sub h1
    convert h2 using 1; dsimp only [h']; ring
  have hh'' : ∀ x ∈ Set.Icc a b, HasDerivAt h' (f'' x - c) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => c * (b - u)) (-c) x := by
      have hsub : HasDerivAt (fun u => b - u) (-1) x := by
        convert (hasDerivAt_const x b).fun_sub (hasDerivAt_id' x) using 1; ring
      convert hsub.const_mul c using 1; ring
    have h2 := (hf' x hx).fun_add h1
    convert h2 using 1
  have hh'_mono : MonotoneOn h' (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx; exact (hh'' x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hh'' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh'' x (interior_subset hx)).deriv]
      linarith [hf'' x (interior_subset hx)]
  have hh_anti : AntitoneOn h (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hx; exact (hh' x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hh' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      rw [(hh' x hxI).deriv]
      have hle := hh'_mono hxI ⟨hab, le_rfl⟩ hxI.2
      have hb0 : h' b = 0 := by simp [h', hfb]
      linarith
  intro x hx
  have hge := hh_anti hx ⟨hab, le_rfl⟩ hx.2
  have hb0 : h b = 0 := by simp [h]
  dsimp only [h] at hge
  linarith

/-- On `[0, ϑ₀(ψ)]`, `r cos θ - 1 > 0` and `(r cos θ - 1) / √D ≥ √3 / 2`. -/
lemma melzakG_cos_ge_sqrt3_div_two {ψ θ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ thetaZero ψ) :
    let r := rhoTri ψ
    let D := r ^ 2 + 1 - 2 * r * Real.cos θ
    Real.sqrt 3 / 2 * Real.sqrt D ≤ r * Real.cos θ - 1 := by
  intro r D
  have hr : 1 < r := rhoTri_gt_one h0 hpi
  have hθMem := thetaZero_mem h0 hpi
  have hDpos : 0 < D := by have := Real.cos_le_one θ; dsimp only [D]; nlinarith
  -- Exact value of `r * cos (thetaZero ψ)`:
  have hrcosT : r * Real.cos (thetaZero ψ) = (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / 2 := by
    change r * Real.cos (Real.pi / 6 - Real.arcsin (1 / (2 * r))) = _
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
        Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
          (le_of_lt ((div_lt_one (by linarith)).2 (by linarith))),
        Real.cos_arcsin]
    have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
    field_simp
  have hcos_ge : Real.cos (thetaZero ψ) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [hθMem.2, Real.pi_pos]) hθhi
  have hrcos_gt1 : 1 < r * Real.cos θ := by
    have h1 : Real.sqrt 3 / 2 < Real.sqrt (r ^ 2 - 1 / 4) := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 < Real.sqrt (r ^ 2 - 1 / 4) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul : 3 / 2 < Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) := by nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
    nlinarith
  -- Show `4 * (r * sin θ)^2 ≤ D`, which implies `(3/4) D ≤ (r cos θ - 1)^2`!
  have h4sin : 4 * (r * Real.sin θ) ^ 2 ≤ D := by
    have hFact : 4 * (r * Real.sin θ) ^ 2 - D =
        4 * (r * Real.cos (thetaZero ψ) - r * Real.cos θ) *
          (r * Real.cos θ + (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) - 1 / 2) / 2) := by
      rw [hrcosT]; dsimp only [D]
      have hcs := Real.cos_sq_add_sin_sq θ
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hPosFac : 0 < r * Real.cos θ + (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) - 1 / 2) / 2 := by
      have h1 : 1 / 2 < Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) := by
        have hsq : (1 / 2 : ℝ) ^ 2 < (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      linarith
    have hrcosLe : r * Real.cos (thetaZero ψ) - r * Real.cos θ ≤ 0 := by nlinarith
    have hProdNp : 4 * (r * Real.cos (thetaZero ψ) - r * Real.cos θ) *
        (r * Real.cos θ + (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) - 1 / 2) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hPosFac)
    linarith
  have hSq : (Real.sqrt 3 / 2 * Real.sqrt D) ^ 2 ≤ (r * Real.cos θ - 1) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hDpos)]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hId : (r * Real.cos θ - 1) ^ 2 + (r * Real.sin θ) ^ 2 = D := by
      dsimp only [D]; nlinarith
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith) hSq

/-- Eq. (C.1): exact universal lower bound on `g''(θ)` for `θ ∈ [0, ϑ₀(ψ)]`. -/
lemma melzakGDeriv2_ge_eqC1 {ψ θ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ thetaZero ψ) :
    let r := rhoTri ψ
    (Real.sqrt 3 / 2) * (r / (r - 1)) *
      ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 ≤ melzakGDeriv2 ψ θ := by
  intro r
  have hr : 1 < r := rhoTri_gt_one h0 hpi
  have hθMem := thetaZero_mem h0 hpi
  set D := r ^ 2 + 1 - 2 * r * Real.cos θ
  have hDpos : 0 < D := by have := Real.cos_le_one θ; dsimp only [D]; nlinarith
  have hsqPos : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  -- Upper bound on `D` at `θ ≤ ϑ₀(ψ)`: `D ≤ (√(r² - 1/4) - √3/2)²`:
  have hD_le : D ≤ (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 := by
    have hrcosT : r * Real.cos (thetaZero ψ) = (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / 2 := by
      change r * Real.cos (Real.pi / 6 - Real.arcsin (1 / (2 * r))) = _
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
          Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
            (le_of_lt ((div_lt_one (by linarith)).2 (by linarith))),
          Real.cos_arcsin]
      have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
      field_simp
    have hcos_ge : Real.cos (thetaZero ψ) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [hθMem.2, Real.pi_pos]) hθhi
    have hD0 : r ^ 2 + 1 - 2 * r * Real.cos (thetaZero ψ) = (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 := by
      rw [mul_assoc, hrcosT]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
      nlinarith
    dsimp only [D]; nlinarith
  -- Rationalize `√(r² - 1/4) - √3/2`:
  have hDiffPos : 0 < Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < Real.sqrt (r ^ 2 - 1 / 4) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; nlinarith
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
  have hRat : (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) *
      (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) = (r - 1) * (r + 1) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hCosGe := melzakG_cos_ge_sqrt3_div_two h0 hpi hθ0 hθhi
  have hRsub : r - 1 ≤ r - Real.cos θ := by linarith [Real.cos_le_one θ]
  -- Algebraic assembly:
  have hStep1 : (Real.sqrt 3 / 2) * (r * (r - 1) / (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2) ≤
      melzakGDeriv2 ψ θ := by
    unfold melzakGDeriv2
    dsimp only [r, D]
    have h1 : (Real.sqrt 3 / 2) * (r * (r - 1)) / D ≤
        r * (r - Real.cos θ) * (r * Real.cos θ - 1) / (D * Real.sqrt D) := by
      rw [div_le_div_iff₀ hDpos (mul_pos hDpos hsqPos)]
      have hMul : (Real.sqrt 3 / 2 * Real.sqrt D) * (r * (r - 1)) ≤
          (r * Real.cos θ - 1) * (r * (r - Real.cos θ)) := by
        apply mul_le_mul hCosGe (by nlinarith) (by positivity) (by linarith [hCosGe, show 0 ≤ Real.sqrt 3 / 2 * Real.sqrt D by positivity])
      nlinarith
    have h2 : (Real.sqrt 3 / 2) * (r * (r - 1) / (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2) ≤
        (Real.sqrt 3 / 2) * (r * (r - 1)) / D := by
      rw [mul_div_assoc (Real.sqrt 3 / 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (show 0 ≤ r * (r - 1) by nlinarith) hDpos hD_le
    exact le_trans h2 h1
  have hEq : (Real.sqrt 3 / 2) * (r / (r - 1)) *
      ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 =
      (Real.sqrt 3 / 2) * (r * (r - 1) / (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2) := by
    have hne1 : r - 1 ≠ 0 := by linarith
    have hne2 : r + 1 ≠ 0 := by linarith
    have hne3 : Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2 ≠ 0 := ne_of_gt hDiffPos
    have hSqRat : (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 *
        (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by
      rw [← mul_pow, hRat, mul_pow]
    have hPart : (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) ^ 2 / (r + 1) ^ 2 =
        (r - 1) ^ 2 / (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 2 hne2) (pow_ne_zero 2 hne3)]
      linarith
    rw [div_pow, mul_assoc, ← mul_div_assoc, mul_div_assoc, hPart]
    field_simp [hne1, hne3]
  linarith

/-- Consequence 1 of Eq. (C.1): `g''(θ) > 3 / (8 ψ)` on `[0, ϑ₀(ψ)]` for all `ψ ∈ (0, π/2]`. -/
lemma melzakGDeriv2_gt_three_div_eight_psi {ψ θ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ thetaZero ψ) :
    3 / (8 * ψ) < melzakGDeriv2 ψ θ := by
  set r := rhoTri ψ
  have hr : 1 < r := rhoTri_gt_one h0 hpi
  have hC1 := melzakGDeriv2_ge_eqC1 h0 hpi hθ0 hθhi
  -- `√(r² - 1/4) ≥ (√3 / 2) r`, so `((√(r² - 1/4) + √3/2) / (r + 1))² ≥ 3 / 4`:
  have hFrac : 3 / 4 ≤ ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 := by
    have h1 : Real.sqrt 3 / 2 * r ≤ Real.sqrt (r ^ 2 - 1 / 4) := by
      rw [Real.le_sqrt (by positivity) (by nlinarith), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have h2 : Real.sqrt 3 / 2 ≤ (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  -- `r - 1 < √3 * ψ`:
  have hrSub : r - 1 < Real.sqrt 3 * ψ := by
    dsimp only [r]; unfold rhoTri
    have hsin : Real.sin ψ < ψ := Real.sin_lt h0
    have hcos : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  have hStep : 3 / (8 * ψ) < (Real.sqrt 3 / 2) * (r / (r - 1)) * (3 / 4) := by
    rw [div_lt_iff₀ (by positivity)]
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (Real.sqrt 3 / 2) * (r / (r - 1)) * (3 / 4) * (8 * ψ) =
        3 * r * (Real.sqrt 3 * ψ / (r - 1)) := by
      field_simp [show r - 1 ≠ 0 by linarith]; nlinarith
    rw [h1]
    have hgt1 : 1 < Real.sqrt 3 * ψ / (r - 1) := (one_lt_div (by linarith)).2 hrSub
    nlinarith
  have hMul := mul_le_mul_of_nonneg_left hFrac (show 0 ≤ (Real.sqrt 3 / 2) * (r / (r - 1)) by positivity)
  linarith

/-- Consequence 2 of Eq. (C.1): `g''(θ) ≥ 1.48` on `[0, ϑ₀(ψ)]` for all `ψ ∈ [0.41, π/2]`. -/
lemma melzakGDeriv2_ge_148 {ψ θ : ℝ} (hlo : 41 / 100 ≤ ψ) (hpi : ψ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ thetaZero ψ) :
    (148 / 100 : ℝ) ≤ melzakGDeriv2 ψ θ := by
  set r := rhoTri ψ
  have hr_le : r ≤ 2 := rhoTri_le_two ψ
  have hr_ge : 16 / 10 ≤ r := by
    dsimp only [r]; rw [rhoTri_eq_two_sin]
    -- `ψ + π/6 ∈ [0.41 + π/6, 2π/3]`, where `sin(ψ + π/6) ≥ min(sin(0.41 + π/6), sin(2π/3)) ≥ 0.80`!
    by_cases h1 : ψ + Real.pi / 6 ≤ Real.pi / 2
    · have hsin : Real.sin (93 / 100) ≤ Real.sin (ψ + Real.pi / 6) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 (by linarith [pi_gt_31415926])
      have hs := sin_ge_deg7 (x := (93 / 100 : ℝ)) (by norm_num); norm_num at hs; linarith
    · push Not at h1
      have hsin : Real.sin (Real.pi / 3) ≤ Real.sin (ψ + Real.pi / 6) := by
        rw [← Real.sin_pi_sub (ψ + Real.pi / 6)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      rw [Real.sin_pi_div_three] at hsin
      linarith [sqrt3_gt]
  have hC1 := melzakGDeriv2_ge_eqC1 (by linarith) hpi hθ0 hθhi
  -- Helper: `h(r) = (√(r² - 1/4) + √3/2) / (r + 1)` is increasing on `[1, 2]` (just check square directly against `c`!):
  have hRat_ge : ∀ r0 c : ℝ, 1 ≤ r0 → r0 ≤ r → 0 ≤ c →
      (c * (r0 + 1) - Real.sqrt 3 / 2) ^ 2 ≤ r0 ^ 2 - 1 / 4 →
      c * (r + 1) - Real.sqrt 3 / 2 ≤ Real.sqrt (r ^ 2 - 1 / 4) →
      c ≤ (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1) := by
    intro r0 c _ _ _ _ h; rw [le_div_iff₀ (by linarith)]; linarith
  by_cases hmid : r ≤ 18 / 10
  · -- `r ∈ [1.60, 1.80]`: `r / (r - 1) ≥ 9 / 4` and `h(r) ≥ 917 / 1000`!
    have hRfrac : (9 / 4 : ℝ) ≤ r / (r - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hHge : (917 / 1000 : ℝ) ≤ (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hLHS : 0 ≤ (917 / 1000 : ℝ) * (r + 1) - Real.sqrt 3 / 2 := by linarith [sqrt3_lt]
      have hSq : ((917 / 1000 : ℝ) * (r + 1) - Real.sqrt 3 / 2) ^ 2 ≤ r ^ 2 - 1 / 4 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [sqrt3_gt, sqrt3_lt]
      have := (Real.le_sqrt hLHS (by nlinarith)).2 hSq
      linarith
    have hHsq : (917 / 1000 : ℝ) ^ 2 ≤ ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hHge 2
    have hProd : (Real.sqrt 3 / 2) * (9 / 4) * (917 / 1000) ^ 2 ≤
        (Real.sqrt 3 / 2) * (r / (r - 1)) * ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hRfrac (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)
      exact mul_le_mul h1 hHsq (by positivity) (by positivity)
    linarith [sqrt3_gt]
  · -- `r ∈ [1.80, 2]`: `r / (r - 1) ≥ 2` and `h(r) ≥ 926 / 1000`!
    push Not at hmid
    have hRfrac : (2 : ℝ) ≤ r / (r - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hHge : (926 / 1000 : ℝ) ≤ (Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hLHS : 0 ≤ (926 / 1000 : ℝ) * (r + 1) - Real.sqrt 3 / 2 := by linarith [sqrt3_lt]
      have hSq : ((926 / 1000 : ℝ) * (r + 1) - Real.sqrt 3 / 2) ^ 2 ≤ r ^ 2 - 1 / 4 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [sqrt3_gt, sqrt3_lt]
      have := (Real.le_sqrt hLHS (by nlinarith)).2 hSq
      linarith
    have hHsq : (926 / 1000 : ℝ) ^ 2 ≤ ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hHge 2
    have hProd : (Real.sqrt 3 / 2) * 2 * (926 / 1000) ^ 2 ≤
        (Real.sqrt 3 / 2) * (r / (r - 1)) * ((Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2) / (r + 1)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hRfrac (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)
      exact mul_le_mul h1 hHsq (by positivity) (by positivity)
    linarith [sqrt3_gt]

/-- Zero derivative of `melzakG ψ` at `thetaZero ψ`. -/
lemma melzakGDeriv_at_thetaZero {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    melzakGDeriv ψ (thetaZero ψ) = 0 := by
  set r := rhoTri ψ
  have hr : 1 < r := rhoTri_gt_one h0 hpi
  have hrcosT : r * Real.cos (thetaZero ψ) = (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / 2 := by
    change r * Real.cos (Real.pi / 6 - Real.arcsin (1 / (2 * r))) = _
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
        Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
          (le_of_lt ((div_lt_one (by linarith)).2 (by linarith))),
        Real.cos_arcsin]
    have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
    field_simp
  have hrsinT : r * Real.sin (thetaZero ψ) = (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) / 2 := by
    change r * Real.sin (Real.pi / 6 - Real.arcsin (1 / (2 * r))) = _
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six,
        Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
          (le_of_lt ((div_lt_one (by linarith)).2 (by linarith))),
        Real.cos_arcsin]
    have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
    field_simp
  have hDiffPos : 0 < Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < Real.sqrt (r ^ 2 - 1 / 4) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; nlinarith
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
  have hD0 : r ^ 2 + 1 - 2 * r * Real.cos (thetaZero ψ) = (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 := by
    rw [mul_assoc, hrcosT]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
    nlinarith
  unfold melzakGDeriv
  rw [show rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos (thetaZero ψ) =
      (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 from hD0,
      Real.sqrt_sq (le_of_lt hDiffPos), show rhoTri ψ * Real.sin (thetaZero ψ) = _ from hrsinT]
  have hdNe : Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2 ≠ 0 := ne_of_gt hDiffPos
  rw [div_div, mul_comm (2 : ℝ), ← div_div, div_self hdNe]; ring

/-- Quadratic Taylor bound for `ψ ∈ [0.41, π/2]` and `θ ∈ [0, ϑ₀(ψ)]` (i.e. `β = (ψ - θ)/2 ≥ β₀(ψ)`):
    `melzakB ψ + 2.96 * (β - β₀(ψ))² ≤ melzakG ψ θ`. -/
lemma melzakG_quad_ge_148 {ψ θ : ℝ} (hlo : 41 / 100 ≤ ψ) (hpi : ψ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ thetaZero ψ) :
    melzakB ψ + (296 / 100 : ℝ) * ((ψ - θ) / 2 - betaZero ψ) ^ 2 ≤ melzakG ψ θ := by
  have h0 : 0 < ψ := by linarith
  have hθMem := thetaZero_mem h0 hpi
  have hTay := taylor_quad_lower_left (le_of_lt hθMem.1)
    (fun u _ => melzakG_hasDerivAt' h0 hpi)
    (fun u _ => melzakGDeriv_hasDerivAt h0 hpi)
    (melzakGDeriv_at_thetaZero h0 hpi)
    (fun u hu => melzakGDeriv2_ge_148 hlo hpi hu.1 hu.2)
    θ ⟨hθ0, hθhi⟩
  rw [melzakG_at_thetaZero h0 hpi] at hTay
  have hEq : (296 / 100 : ℝ) * ((ψ - θ) / 2 - betaZero ψ) ^ 2 =
      ((148 / 100 : ℝ) / 2) * (thetaZero ψ - θ) ^ 2 := by
    unfold betaZero; ring
  linarith

/-! ### Step 1: Pure 1D Bounds on `h₂(u)` and `σ_base` -/

lemma h2Func_ge_floor {u : ℝ} (hlo : Real.pi / 6 ≤ u) (hhi : u ≤ Real.pi / 2) :
    (34983 / 1000000 : ℝ) < h2Func u := by
  have hpiu := pi_lt_31415927
  have hpil := pi_gt_31415926
  by_cases hpsi0 : psi0 ≤ u
  · -- On `[psi0, π/2]`, `h2Func u = 2 sin u - bSuper - u` is concave; check endpoints `psi0` and `π/2`!
    have hEq : ∀ t ∈ Set.Icc psi0 (Real.pi / 2), h2Func t = 2 * Real.sin t - (bSuper + t) :=
      fun t ht => by unfold h2Func; rw [Fmaster_eq_linear_ge_psi0 ht.1]
    have hConc : ConcaveOn ℝ (Set.Icc psi0 (Real.pi / 2)) (fun t => 2 * Real.sin t - (bSuper + t)) := by
      have hsin : ConcaveOn ℝ (Set.Icc psi0 (Real.pi / 2)) Real.sin :=
        sin_concaveOn_Icc.subset
          (fun t ht => ⟨by linarith [ht.1, psi0_mem.1], by linarith [ht.2, Real.pi_pos]⟩) (convex_Icc _ _)
      have h1 : ConcaveOn ℝ (Set.Icc psi0 (Real.pi / 2)) (fun t => (2 : ℝ) * Real.sin t) :=
        hsin.smul (by norm_num)
      have h2 : ConcaveOn ℝ (Set.Icc psi0 (Real.pi / 2)) (fun t => -(bSuper + t)) :=
        (convexOn_const bSuper (convex_Icc _ _) |>.add (convexOn_id (convex_Icc _ _))).neg
      have hEqF : (fun t => 2 * Real.sin t - (bSuper + t)) =
          (fun t => (2 : ℝ) * Real.sin t) + (fun t => -(bSuper + t)) := by ext t; simp [sub_eq_add_neg]
      rw [hEqF]; exact h1.add h2
    -- `h2(π/2) = 2 - bSuper - π/2 > 0.034983` and `h2(psi0) = (√5 - 1) - bSuper - psi0 > 0.17`:
    have hEnd2 : (34983 / 1000000 : ℝ) < 2 * Real.sin (Real.pi / 2) - (bSuper + Real.pi / 2) := by
      rw [Real.sin_pi_div_two]; linarith [bSuper_bounds.2]
    have hEnd1 : (34983 / 1000000 : ℝ) < 2 * Real.sin psi0 - (bSuper + psi0) := by
      rw [sin_psi0]
      have h5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith [bSuper_bounds.2, psi0_bounds.2]
    have hden : 0 < Real.pi / 2 - psi0 := by linarith [psi0_mem.2]
    set lam : ℝ := (u - psi0) / (Real.pi / 2 - psi0)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    have hpt : (1 - lam) * psi0 + lam * (Real.pi / 2) = u := by
      have : (1 - lam) * psi0 + lam * (Real.pi / 2) = psi0 + lam * (Real.pi / 2 - psi0) := by ring
      rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
    have hc := hConc.2 ⟨le_rfl, le_of_lt psi0_mem.2⟩ ⟨le_of_lt psi0_mem.2, le_rfl⟩
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, hpt] at hc
    rw [hEq u ⟨hpsi0, hhi⟩]
    exact convex_comb_lt hlam0 hlam1 hEnd1 hEnd2 hc
  · -- On `[π/6, psi0]`, `Fmaster u = Phi0Func u = 2 u - (sec u - 1)` (since `π/6 > 0.52 > 0.305`),
    -- and `h2Func u = 2 sin u - 2 u + sec u - 1` is strictly increasing on `[π/6, psi0]`!
    -- Even simpler: `sec u - 1 ≥ 1/cos(π/6) - 1 = 2/√3 - 1`, wait `2 sin u - 2 u` decreases; check deriv!
    push Not at hpsi0
    have hEq : ∀ t ∈ Set.Icc (Real.pi / 6) psi0, h2Func t = 2 * Real.sin t - 2 * t + (1 / Real.cos t - 1) := by
      intro t ht
      unfold h2Func
      rw [Fmaster_eq_Phi0_ge_0305 (by linarith [ht.1, hpil])]
      unfold Phi0Func; simp [ht.2]; ring
    -- Check `h2'(t) = 2 cos t - 2 + sin t / cos² t > 0` on `[π/6, psi0]`!
    -- Wait: `2 (cos t - 1) + sin t / cos² t = sin t / cos² t - 2 (1 - cos t)`:
    -- On `[π/6, psi0]`, `cos t ≤ √3 / 2`, `sin t ≥ 1/2`, so `sin t / cos² t - 2 (1 - cos t) =
    -- (sin t - 2 cos² t (1 - cos t)) / cos² t`: since `2 cos² t (1 - cos t) ≤ 2 * (3/4) * (1 - 0.78) = 0.33 < 0.50 ≤ sin t`!
    have hMono : MonotoneOn (fun t => 2 * Real.sin t - 2 * t + (1 / Real.cos t - 1)) (Set.Icc (Real.pi / 6) psi0) := by
      have hd : ∀ t ∈ Set.Icc (Real.pi / 6) psi0,
          HasDerivAt (fun x => 2 * Real.sin x - 2 * x + (1 / Real.cos x - 1))
            (2 * Real.cos t - 2 + Real.sin t / Real.cos t ^ 2) t := by
        intro t ht
        have hcne : Real.cos t ≠ 0 := ne_of_gt
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 psi0_mem.2⟩)
        have h1 : HasDerivAt (fun x => 2 * Real.sin x - 2 * x) (2 * Real.cos t - 2) t := by
          convert ((Real.hasDerivAt_sin t).const_mul 2).fun_sub ((hasDerivAt_id' t).const_mul 2) using 1; ring
        have h2 : HasDerivAt (fun x => 1 / Real.cos x - 1) (Real.sin t / Real.cos t ^ 2) t := by
          have hEq' : (fun x => 1 / Real.cos x - 1) = (fun x => (Real.cos x)⁻¹ - 1) := by ext x; simp [one_div]
          rw [hEq']
          convert ((Real.hasDerivAt_cos t).inv hcne).fun_sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
        exact h1.fun_add h2
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI := interior_subset ht
        rw [(hd t htI).deriv]
        have hcp : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [htI.1, Real.pi_pos], lt_of_le_of_lt htI.2 psi0_mem.2⟩
        have hsin_ge : 1 / 2 ≤ Real.sin t := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [htI.2, psi0_mem.2]) htI.1
        have hcos_ge : 78 / 100 ≤ Real.cos t := by
          have h1 : Real.cos psi0 ≤ Real.cos t :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [htI.1, Real.pi_pos]) (by linarith [psi0_mem.2]) htI.2
          have h2 : (78 / 100 : ℝ) ≤ Real.cos psi0 := by
            have hsq : (78 / 100 : ℝ) ^ 2 ≤ Real.cos psi0 ^ 2 := by
              rw [cos_psi0_sq]
              have h5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
              linarith
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt cos_psi0_pos) hsq
          linarith
        have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
        rw [show 2 * Real.cos t - 2 + Real.sin t / Real.cos t ^ 2 =
            (Real.sin t - 2 * Real.cos t ^ 2 * (1 - Real.cos t)) / Real.cos t ^ 2 by field_simp; ring]
        apply div_nonneg _ (sq_nonneg _)
        nlinarith
    have hGe := hMono ⟨le_rfl, by linarith [psi0_bounds.1, hpiu]⟩ ⟨hlo, le_of_lt hpsi0⟩ hlo
    rw [hEq u ⟨hlo, le_of_lt hpsi0⟩]
    dsimp only at hGe
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six] at hGe
    have h3 : (1154 / 1000 : ℝ) < 1 / (Real.sqrt 3 / 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
    linarith

lemma h2Func_ge_linear {u : ℝ} (hlo : 146 / 100 ≤ u) (hhi : u ≤ Real.pi / 2) :
    (34983 / 1000000 : ℝ) + (8893 / 10000 : ℝ) * (Real.pi / 2 - u) ≤ h2Func u := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have hEq : ∀ t ∈ Set.Icc (146 / 100 : ℝ) (Real.pi / 2), h2Func t = 2 * Real.sin t - (bSuper + t) :=
    fun t ht => by unfold h2Func; rw [Fmaster_eq_linear_ge_psi0 (by linarith [ht.1, psi0_bounds.2])]
  have hConc : ConcaveOn ℝ (Set.Icc (146 / 100 : ℝ) (Real.pi / 2)) (fun t => 2 * Real.sin t - (bSuper + t)) := by
    have hsin : ConcaveOn ℝ (Set.Icc (146 / 100 : ℝ) (Real.pi / 2)) Real.sin :=
      sin_concaveOn_Icc.subset
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩) (convex_Icc _ _)
    have h1 : ConcaveOn ℝ (Set.Icc (146 / 100 : ℝ) (Real.pi / 2)) (fun t => (2 : ℝ) * Real.sin t) :=
      hsin.smul (by norm_num)
    have h2 : ConcaveOn ℝ (Set.Icc (146 / 100 : ℝ) (Real.pi / 2)) (fun t => -(bSuper + t)) :=
      (convexOn_const bSuper (convex_Icc _ _) |>.add (convexOn_id (convex_Icc _ _))).neg
    have hEqF : (fun t => 2 * Real.sin t - (bSuper + t)) =
        (fun t => (2 : ℝ) * Real.sin t) + (fun t => -(bSuper + t)) := by ext t; simp [sub_eq_add_neg]
    rw [hEqF]; exact h1.add h2
  -- Evaluate `2 sin(1.46) - bSuper - 1.46 > 0.133516` (`sin(1.46) = cos(π/2 - 1.46) ≥ cos(0.110797) > 0.9938682`):
  have hSin146 : (9938682 / 10000000 : ℝ) < Real.sin (73 / 50) := by
    have h1 : Real.sin (73 / 50) = Real.cos (Real.pi / 2 - 73 / 50) := (Real.cos_pi_div_two_sub _).symm
    rw [h1]
    have h2 : Real.cos (110797 / 1000000) ≤ Real.cos (Real.pi / 2 - 73 / 50) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hc := cos_ge_deg6 (x := (110797 / 1000000 : ℝ)) (by norm_num); norm_num at hc
    linarith
  have hEnd1 : (133516 / 1000000 : ℝ) < 2 * Real.sin (146 / 100) - (bSuper + 146 / 100) := by
    rw [show (146 / 100 : ℝ) = 73 / 50 by norm_num]; linarith [bSuper_bounds.2]
  have hEnd2 : (34983 / 1000000 : ℝ) < 2 * Real.sin (Real.pi / 2) - (bSuper + Real.pi / 2) := by
    rw [Real.sin_pi_div_two]; linarith [bSuper_bounds.2]
  have hden : 0 < Real.pi / 2 - 146 / 100 := by linarith
  set lam : ℝ := (Real.pi / 2 - u) / (Real.pi / 2 - 146 / 100)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpt : lam * (146 / 100) + (1 - lam) * (Real.pi / 2) = u := by
    have : lam * (146 / 100) + (1 - lam) * (Real.pi / 2) = Real.pi / 2 - lam * (Real.pi / 2 - 146 / 100) := by ring
    rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hc := hConc.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hlam0 (by linarith : 0 ≤ 1 - lam) (by ring)
  simp only [smul_eq_mul, hpt] at hc
  rw [hEq u ⟨hlo, hhi⟩]
  -- `lam * 0.133516 + (1 - lam) * 0.034983 = 0.034983 + lam * 0.098533 ≥ 0.034983 + 0.8893 * (π/2 - u)`:
  have hSlope : (8893 / 10000 : ℝ) * (Real.pi / 2 - u) ≤ lam * ((133516 / 1000000 : ℝ) - 34983 / 1000000) := by
    have hEqL : lam * ((133516 / 1000000 : ℝ) - 34983 / 1000000) =
        ((Real.pi / 2 - u) * ((133516 / 1000000 : ℝ) - 34983 / 1000000)) / (Real.pi / 2 - 146 / 100) := by
      dsimp only [lam]; ring
    rw [hEqL, le_div_iff₀ hden]
    nlinarith
  have h1m : 0 ≤ 1 - lam := by linarith
  nlinarith

lemma h2Func_gt_nonextreme {u : ℝ} (hlo : Real.pi / 6 ≤ u) (hhi : u ≤ 1525 / 1000) :
    (786 / 10000 : ℝ) < h2Func u := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  by_cases hpsi0 : psi0 ≤ u
  · -- Concave on `[psi0, 1.525]`; check endpoints!
    have hConc : ConcaveOn ℝ (Set.Icc psi0 (1525 / 1000)) (fun t => 2 * Real.sin t - (bSuper + t)) := by
      have hsin : ConcaveOn ℝ (Set.Icc psi0 (1525 / 1000)) Real.sin :=
        sin_concaveOn_Icc.subset
          (fun t ht => ⟨by linarith [ht.1, psi0_mem.1], by linarith [ht.2, hpil]⟩) (convex_Icc _ _)
      have h1 : ConcaveOn ℝ (Set.Icc psi0 (1525 / 1000)) (fun t => (2 : ℝ) * Real.sin t) := hsin.smul (by norm_num)
      have h2 : ConcaveOn ℝ (Set.Icc psi0 (1525 / 1000)) (fun t => -(bSuper + t)) :=
        (convexOn_const bSuper (convex_Icc _ _) |>.add (convexOn_id (convex_Icc _ _))).neg
      have hEqF : (fun t => 2 * Real.sin t - (bSuper + t)) =
          (fun t => (2 : ℝ) * Real.sin t) + (fun t => -(bSuper + t)) := by ext t; simp [sub_eq_add_neg]
      rw [hEqF]; exact h1.add h2
    have hEnd1 : (786 / 10000 : ℝ) < 2 * Real.sin psi0 - (bSuper + psi0) := by
      rw [sin_psi0]
      have h5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith [bSuper_bounds.2, psi0_bounds.2]
    have hSin1525 : (99895 / 100000 : ℝ) < Real.sin (61 / 40) := by
      rw [← Real.cos_pi_div_two_sub]
      have h2 : Real.cos (458 / 10000) ≤ Real.cos (Real.pi / 2 - 61 / 40) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have hc := cos_ge_deg6 (x := (229 / 5000 : ℝ)) (by norm_num); norm_num at hc
      rw [show (458 / 10000 : ℝ) = 229 / 5000 by norm_num] at h2; linarith
    have hEnd2 : (786 / 10000 : ℝ) < 2 * Real.sin (1525 / 1000) - (bSuper + 1525 / 1000) := by
      rw [show (1525 / 1000 : ℝ) = 61 / 40 by norm_num]; linarith [bSuper_bounds.2]
    have hden : 0 < 1525 / 1000 - psi0 := by linarith [psi0_bounds.2]
    set lam : ℝ := (u - psi0) / (1525 / 1000 - psi0)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    have hpt : (1 - lam) * psi0 + lam * (1525 / 1000) = u := by
      have : (1 - lam) * psi0 + lam * (1525 / 1000) = psi0 + lam * (1525 / 1000 - psi0) := by ring
      rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
    have hc := hConc.2 ⟨le_rfl, by linarith [psi0_bounds.2]⟩ ⟨by linarith [psi0_bounds.2], le_rfl⟩
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, hpt] at hc
    unfold h2Func; rw [Fmaster_eq_linear_ge_psi0 hpsi0]
    exact convex_comb_lt hlam0 hlam1 hEnd1 hEnd2 hc
  · -- On `[π/6, psi0]`, `h2Func u ≥ h2Func(π/6) = 1 - π/3 + 2/√3 - 1 > 0.107 > 0.0786`!
    push Not at hpsi0
    have hEq : ∀ t ∈ Set.Icc (Real.pi / 6) psi0, h2Func t = 2 * Real.sin t - 2 * t + (1 / Real.cos t - 1) := by
      intro t ht; unfold h2Func; rw [Fmaster_eq_Phi0_ge_0305 (by linarith [ht.1, hpil])]
      unfold Phi0Func; simp [ht.2]; ring
    have hMono : MonotoneOn (fun t => 2 * Real.sin t - 2 * t + (1 / Real.cos t - 1)) (Set.Icc (Real.pi / 6) psi0) := by
      have hd : ∀ t ∈ Set.Icc (Real.pi / 6) psi0,
          HasDerivAt (fun x => 2 * Real.sin x - 2 * x + (1 / Real.cos x - 1))
            (2 * Real.cos t - 2 + Real.sin t / Real.cos t ^ 2) t := by
        intro t ht
        have hcne : Real.cos t ≠ 0 := ne_of_gt
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 psi0_mem.2⟩)
        have h1 : HasDerivAt (fun x => 2 * Real.sin x - 2 * x) (2 * Real.cos t - 2) t := by
          convert ((Real.hasDerivAt_sin t).const_mul 2).fun_sub ((hasDerivAt_id' t).const_mul 2) using 1; ring
        have h2 : HasDerivAt (fun x => 1 / Real.cos x - 1) (Real.sin t / Real.cos t ^ 2) t := by
          have hEq' : (fun x => 1 / Real.cos x - 1) = (fun x => (Real.cos x)⁻¹ - 1) := by ext x; simp [one_div]
          rw [hEq']
          convert ((Real.hasDerivAt_cos t).inv hcne).fun_sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
        exact h1.fun_add h2
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI := interior_subset ht
        rw [(hd t htI).deriv]
        have hsin_ge : 1 / 2 ≤ Real.sin t := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [htI.2, psi0_mem.2]) htI.1
        have hcos_ge : 78 / 100 ≤ Real.cos t := by
          have h1 : Real.cos psi0 ≤ Real.cos t :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [htI.1, Real.pi_pos]) (by linarith [psi0_mem.2]) htI.2
          have h2 : (78 / 100 : ℝ) ≤ Real.cos psi0 := by
            have hsq : (78 / 100 : ℝ) ^ 2 ≤ Real.cos psi0 ^ 2 := by
              rw [cos_psi0_sq]
              have h5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
              linarith
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt cos_psi0_pos) hsq
          linarith
        have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
        rw [show 2 * Real.cos t - 2 + Real.sin t / Real.cos t ^ 2 =
            (Real.sin t - 2 * Real.cos t ^ 2 * (1 - Real.cos t)) / Real.cos t ^ 2 by field_simp; ring]
        apply div_nonneg _ (sq_nonneg _)
        nlinarith
    have hGe := hMono ⟨le_rfl, by linarith [psi0_bounds.1, hpiu]⟩ ⟨hlo, le_of_lt hpsi0⟩ hlo
    rw [hEq u ⟨hlo, le_of_lt hpsi0⟩]
    dsimp only at hGe
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six] at hGe
    have h3 : (1154 / 1000 : ℝ) < 1 / (Real.sqrt 3 / 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
    linarith

/-- Weighted Melzak barrier `G̃_{0.1107}(ψ) ≥ ρ_△(ψ) - 1 + 0.0500 ψ` for `ψ ∈ (0, π/3]`, `θ ∈ [0, ψ]`. -/
lemma tildeG_01107_ge {ψ θ : ℝ} (h0 : 0 < ψ) (hpi3 : ψ ≤ Real.pi / 3)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ ψ) :
    rhoTri ψ - 1 + (5 / 100 : ℝ) * ψ ≤
      Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos θ) + (1107 / 10000 : ℝ) * ((ψ - θ) / 2) := by
  set r := rhoTri ψ
  have hr : 1 < r := rhoTri_gt_one h0 (by linarith [Real.pi_pos])
  have hr2 : r ≤ 2 := rhoTri_le_two ψ
  set c : ℝ := 1107 / 20000
  have hc0 : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  set θs : ℝ := Real.arcsin c - Real.arcsin (c / r)
  have hcr_pos : 0 < c / r := div_pos hc0 (by linarith)
  have hcr_lt : c / r < c := div_lt_self hc0 hr
  have hθs_pos : 0 < θs := sub_pos.2 (Real.arcsin_lt_arcsin (by linarith) hcr_lt (le_of_lt hc1))
  have hθs_lt_c : θs < (5544 / 100000 : ℝ) * (r - 1) := by
    -- MVT on `Real.arcsin` over `[c / r, c]`: `arcsin' x = 1 / √(1 - x²) ≤ 1 / √(1 - c²) < 1.0016`!
    have hDeriv : ∀ x ∈ Set.Icc (c / r) c, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
      intro x hx; exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
    have hMono : MonotoneOn (fun x => (10016 / 10000 : ℝ) * x - Real.arcsin x) (Set.Icc (c / r) c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx
        exact (((hasDerivAt_id' x).const_mul _).fun_sub (hDeriv x hx)).continuousAt.continuousWithinAt
      · intro x hx
        exact (((hasDerivAt_id' x).const_mul _).fun_sub (hDeriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxI := interior_subset hx
        have hd := ((hasDerivAt_id' x).const_mul (10016 / 10000 : ℝ)).fun_sub (hDeriv x hxI)
        rw [hd.deriv]; simp only [mul_one, sub_nonneg]
        have hsq : (1 / (10016 / 10000 : ℝ)) ^ 2 ≤ 1 - x ^ 2 := by
          have : x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith [hxI.1]) hxI.2 2
          norm_num [c] at this ⊢; linarith
        have hsq' : 1 / (10016 / 10000 : ℝ) ≤ Real.sqrt (1 - x ^ 2) :=
          (Real.le_sqrt (by norm_num) (by linarith)).2 hsq
        rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
        have := mul_le_mul_of_nonneg_left hsq' (show (0 : ℝ) ≤ 10016 / 10000 by norm_num)
        norm_num at this ⊢; linarith
    have hGe := hMono ⟨le_rfl, le_of_lt hcr_lt⟩ ⟨le_of_lt hcr_lt, le_rfl⟩ (le_of_lt hcr_lt)
    have hDiff : c - c / r = c * ((r - 1) / r) := by field_simp [show r ≠ 0 by linarith]
    have hlt1 : (r - 1) / r < r - 1 := div_lt_self (by linarith) hr
    dsimp only [θs, c] at hGe hDiff ⊢
    nlinarith
  have hθs_lt_psi : θs < (961 / 10000 : ℝ) * ψ := by
    have hrSub : r - 1 < Real.sqrt 3 * ψ := by
      dsimp only [r]; unfold rhoTri
      have := Real.sin_lt h0; have := Real.cos_le_one ψ
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      nlinarith
    have := sqrt3_lt
    nlinarith
  have hθs_lt_pi2 : θs < Real.pi / 2 := by linarith [hθs_lt_psi, hpi3, Real.pi_pos]
  -- Now prove `f(θ) := √(r² + 1 - 2 r cos θ) - c θ ≥ f(θs) ≥ (r - 1) - c θs` on `[0, ψ]`!
  let f : ℝ → ℝ := fun u => Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) - c * u
  have hfDeriv : ∀ u : ℝ, HasDerivAt f
      (r * Real.sin u / Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) - c) u := by
    intro u
    have hDpos : 0 < r ^ 2 + 1 - 2 * r * Real.cos u := by have := Real.cos_le_one u; nlinarith
    have hD : HasDerivAt (fun x => r ^ 2 + 1 - 2 * r * Real.cos x) (2 * r * Real.sin u) u := by
      convert ((Real.hasDerivAt_cos u).const_mul (2 * r)).const_sub (r ^ 2 + 1) using 1; ring
    have hSq : HasDerivAt (fun x => Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos x))
        (r * Real.sin u / Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u)) u := by
      convert hD.sqrt (ne_of_gt hDpos) using 1; field_simp
    convert hSq.fun_sub ((hasDerivAt_id' u).const_mul c) using 1; ring
  -- Exact value of `r * cos θs`:
  have hrcosS : r * Real.cos θs = Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) + c ^ 2 := by
    dsimp only [θs]
    rw [Real.cos_sub, Real.cos_arcsin, Real.cos_arcsin,
        Real.sin_arcsin (by linarith) (le_of_lt hc1),
        Real.sin_arcsin (by linarith) (by linarith)]
    have h1 : 1 - (c / r) ^ 2 = (r ^ 2 - c ^ 2) / r ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
    field_simp
  have hSign : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (u ≤ θs → r * Real.sin u / Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) - c ≤ 0) ∧
      (θs ≤ u → 0 ≤ r * Real.sin u / Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) - c) := by
    intro u hu
    have hDpos : 0 < r ^ 2 + 1 - 2 * r * Real.cos u := by have := Real.cos_le_one u; nlinarith
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
    have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hFact : (r * Real.sin u) ^ 2 - c ^ 2 * (r ^ 2 + 1 - 2 * r * Real.cos u) =
        (r * Real.cos θs - r * Real.cos u) *
          (r * Real.cos u + (Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) - c ^ 2)) := by
      rw [hrcosS]
      have hcs := Real.cos_sq_add_sin_sq u
      have hs1 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by norm_num [c])
      have hs2 : Real.sqrt (r ^ 2 - c ^ 2) ^ 2 = r ^ 2 - c ^ 2 := Real.sq_sqrt (by norm_num [c]; nlinarith)
      nlinarith
    have hPosFac : 0 < r * Real.cos u + (Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) - c ^ 2) := by
      have hsq : c ^ 2 < Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) := by
        have hsq2 : (c ^ 2) ^ 2 < (Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num [c]), Real.sq_sqrt (by norm_num [c]; nlinarith)]
          norm_num [c]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2
      nlinarith
    constructor
    · intro hle
      have hcos_ge : Real.cos θs ≤ Real.cos u :=
        Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [hθs_lt_pi2, Real.pi_pos]) hle
      have hsq : (r * Real.sin u) ^ 2 ≤ (c * Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u)) ^ 2 := by
        have hNeg : (r * Real.cos θs - r * Real.cos u) *
            (r * Real.cos u + (Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) - c ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hPosFac)
        rw [mul_pow c, Real.sq_sqrt (le_of_lt hDpos)]; linarith
      have h1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      rw [sub_nonpos, div_le_iff₀ (Real.sqrt_pos.2 hDpos)]; exact h1
    · intro hge
      have hcos_le : Real.cos u ≤ Real.cos θs :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθs_pos) (by linarith [hu.2, Real.pi_pos]) hge
      have hsq : (c * Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u)) ^ 2 ≤ (r * Real.sin u) ^ 2 := by
        have hPos : 0 ≤ (r * Real.cos θs - r * Real.cos u) *
            (r * Real.cos u + (Real.sqrt (1 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2) - c ^ 2)) :=
          mul_nonneg (by nlinarith) (le_of_lt hPosFac)
        rw [mul_pow c, Real.sq_sqrt (le_of_lt hDpos)]; linarith
      have h1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      rw [sub_nonneg, le_div_iff₀ (Real.sqrt_pos.2 hDpos)]; exact h1
  have hf_ge : f θs ≤ f θ := by
    by_cases hθs_le_ψ : θ ≤ θs
    · have hAnti : AntitoneOn f (Set.Icc 0 θs) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro u _; exact (hfDeriv u).continuousAt.continuousWithinAt
        · intro u _; exact (hfDeriv u).differentiableAt.differentiableWithinAt
        · intro u hu; have huI := interior_subset hu; rw [(hfDeriv u).deriv]
          exact (hSign u ⟨huI.1, le_trans huI.2 (le_of_lt hθs_lt_pi2)⟩).1 huI.2
      exact hAnti ⟨hθ0, hθs_le_ψ⟩ ⟨le_of_lt hθs_pos, le_rfl⟩ hθs_le_ψ
    · push Not at hθs_le_ψ
      have hMono : MonotoneOn f (Set.Icc θs ψ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro u _; exact (hfDeriv u).continuousAt.continuousWithinAt
        · intro u _; exact (hfDeriv u).differentiableAt.differentiableWithinAt
        · intro u hu; have huI := interior_subset hu; rw [(hfDeriv u).deriv]
          exact (hSign u ⟨le_trans (le_of_lt hθs_pos) huI.1, by linarith [huI.2, hpi3, Real.pi_pos]⟩).2 huI.1
      exact hMono ⟨le_rfl, le_trans (le_of_lt hθs_le_ψ) hθhi⟩ ⟨le_of_lt hθs_le_ψ, hθhi⟩ (le_of_lt hθs_le_ψ)
  have hSqrtGe : r - 1 ≤ Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos θs) := by
    have h2rc : 2 * r * Real.cos θs ≤ 2 * r := by
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one θs) (show 0 ≤ 2 * r by linarith); linarith
    have hD_ge : (r - 1) ^ 2 ≤ r ^ 2 + 1 - 2 * r * Real.cos θs := by
      have hSqId : (r - 1) ^ 2 = r ^ 2 + 1 - 2 * r := by ring
      linarith
    exact (Real.le_sqrt (by linarith) (by linarith [sq_nonneg (r - 1)])).2 hD_ge
  have hfEq : Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos θ) + (1107 / 10000 : ℝ) * ((ψ - θ) / 2) =
      f θ + c * ψ := by dsimp only [f, c]; ring
  rw [hfEq]
  have hcθ : c * θs < c * ((961 / 10000 : ℝ) * ψ) := mul_lt_mul_of_pos_left hθs_lt_psi hc0
  dsimp only [f, c] at hf_ge hcθ ⊢
  linarith

/-- On `[0, 0.235]`, `q₁(ψ) := ρ_△(ψ) - 1 + 0.0500 ψ - g₁(ψ)` is decreasing (`q₁' < 0`),
    and `q₁(ψ) ≥ -0.2180 ψ - 0.5 ψ² + (4.96/3) ψ³`? Even simpler: prove `q₁(ψ) ≥ q₁(t)` for `ψ ≤ t ≤ 0.235`
    directly via `q₁' ≤ 0`! -/
lemma q1Func_antitoneOn :
    AntitoneOn (fun ψ => rhoTri ψ - 1 + (5 / 100 : ℝ) * ψ - g1Func ψ) (Set.Icc (0 : ℝ) (235 / 1000)) := by
  have hd : ∀ ψ ∈ Set.Icc (0 : ℝ) (235 / 1000),
      HasDerivAt (fun t => rhoTri t - 1 + (5 / 100 : ℝ) * t - g1Func t)
        ((-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) + 5 / 100 - g1Deriv ψ) ψ := by
    intro ψ _
    have h1 := ((rhoTri_hasDerivAt ψ).fun_sub (hasDerivAt_const ψ (1 : ℝ))).fun_add ((hasDerivAt_id' ψ).const_mul (5 / 100 : ℝ))
    convert h1.fun_sub (g1Func_hasDerivAt ψ) using 1; ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro ψ hψ; exact (hd ψ hψ).continuousAt.continuousWithinAt
  · intro ψ hψ; exact (hd ψ (interior_subset hψ)).differentiableAt.differentiableWithinAt
  · intro ψ hψ
    have hψI := interior_subset hψ
    rw [(hd ψ hψI).deriv]
    unfold g1Deriv
    -- `(-sin ψ + √3 cos ψ) + 0.05 - (2 - 4 cos ψ + 4 cos(2ψ)) = -sin ψ + (√3 + 4) cos ψ - 4 cos(2ψ) - 1.95`
    -- Since `cos ψ ≤ 1 - ψ²/2 + ψ⁴/24`, `cos(2ψ) ≥ 1 - 2 ψ²`, `sin ψ ≥ ψ - ψ³/6`:
    -- Wait: `4(cos ψ - cos(2ψ)) = 4 (1 - cos ψ)(1 + 2 cos ψ) ≤ 4 (ψ²/2) * 3 = 6 ψ²`!
    have hcos_le : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
    have hcos_ge : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := cos_ge_deg2 (x := ψ) hψI.1
    have hsin_ge : ψ - ψ ^ 3 / 6 ≤ Real.sin ψ := sin_ge_deg3 (x := ψ) hψI.1
    have hcos2_ge : 1 - 2 * ψ ^ 2 ≤ Real.cos (2 * ψ) := by
      have := cos_ge_deg2 (x := 2 * ψ) (by linarith [hψI.1]); linarith
    have h3 := sqrt3_lt
    -- `√3 cos ψ + 0.05 - 2 ≤ √3 - 1.95 < -0.217`, while `4 (cos ψ - cos(2ψ)) ≤ 8 ψ²`, and `8 * 0.235² = 0.4418`...
    -- Tighter: `4 cos ψ - 4 cos(2ψ) = 4 (1 - cos(2ψ)) - 4 (1 - cos ψ) ≤ 4 (2 ψ²) - 4 (ψ²/2 - ψ⁴/24) = 6 ψ² + ψ⁴/6`!
    -- Even better: `cos(2ψ) = 2 cos² ψ - 1`, so `4 cos ψ - 4 cos(2ψ) = 4 (1 - cos ψ)(1 + 2 cos ψ) ≤ 4 (ψ²/2) * 3 = 6 ψ²`!
    have h4diff : 4 * Real.cos ψ - 4 * Real.cos (2 * ψ) ≤ 6 * ψ ^ 2 := by
      rw [Real.cos_two_mul]
      have h1mc : 0 ≤ 1 - Real.cos ψ := by linarith
      have h1mc_le : 1 - Real.cos ψ ≤ ψ ^ 2 / 2 := by linarith
      have hId : 4 * Real.cos ψ - 4 * (2 * Real.cos ψ ^ 2 - 1) = 4 * (1 - Real.cos ψ) * (1 + 2 * Real.cos ψ) := by ring
      rw [hId]; nlinarith
    -- Check `-sin ψ + √3 cos ψ + 0.05 - 2 + 6 ψ² ≤ -(ψ - ψ³/6) + √3 (1 - ψ²/2 + ψ⁴/24) - 1.95 + 6 ψ²`
    -- At `ψ = 0.235`: `-0.2328 + 1.7321*(1 - 0.0276) - 1.95 + 0.3313 = -0.167 < 0`!
    -- Even without `cos ψ ≤ 1 - ψ²/2 + ψ⁴/24`: `-0.2328 + 1.7321 - 1.95 + 0.3313 = -0.119 < 0`!!
    have hψ2 : ψ ^ 2 ≤ (235 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hψI.1 hψI.2 2
    have hψ3 : ψ ^ 3 ≤ (235 / 1000 : ℝ) ^ 2 * ψ := by
      have : ψ ^ 3 = ψ ^ 2 * ψ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hψ2 hψI.1
    nlinarith [hψI.1, hψI.2]

/-- Direct lower bound on `q₁(ψ)` on `[0, 0.235]`: `rhoTri ψ - 1 + 0.05 ψ - g1Func ψ ≥ -0.2180 ψ - 0.5 ψ² + 1.653 ψ³`
    (from `rhoTri ψ - 1 ≥ √3 ψ - ψ²/2 - √3 ψ³/6`, `4 sin ψ (1 - cos ψ) ≥ 2 ψ³ - (1/2) ψ⁵`)! -/
lemma q1Func_poly_ge {ψ : ℝ} (h0 : 0 ≤ ψ) (hhi : ψ ≤ 235 / 1000) :
    -(2180 / 10000 : ℝ) * ψ - (1 / 2 : ℝ) * ψ ^ 2 + (1653 / 1000 : ℝ) * ψ ^ 3 ≤
      rhoTri ψ - 1 + (5 / 100 : ℝ) * ψ - g1Func ψ := by
  unfold rhoTri g1Func
  have hcos_ge : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := cos_ge_deg2 (x := ψ) h0
  have hsin_ge : ψ - ψ ^ 3 / 6 ≤ Real.sin ψ := sin_ge_deg3 (x := ψ) h0
  have hcos_le : Real.cos ψ ≤ 1 - ψ ^ 2 / 2 + ψ ^ 4 / 24 := cos_le_deg4 (x := ψ) h0
  have h1mc : ψ ^ 2 / 2 - ψ ^ 4 / 24 ≤ 1 - Real.cos ψ := by linarith
  have h4prod : 4 * (ψ - ψ ^ 3 / 6) * (ψ ^ 2 / 2 - ψ ^ 4 / 24) ≤ 4 * Real.sin ψ * (1 - Real.cos ψ) := by
    have h1mc_nn : 0 ≤ ψ ^ 2 / 2 - ψ ^ 4 / 24 := by
      have hψ2_le : ψ ^ 2 ≤ 1 := by nlinarith
      have hfac : 0 ≤ 1 / 2 - ψ ^ 2 / 24 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg ψ) hfac]
    have hsin_nn : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [pi_gt_31415926]⟩
    apply mul_le_mul (by linarith) h1mc h1mc_nn (by linarith)
  -- `4 (ψ - ψ³/6)(ψ²/2 - ψ⁴/24) = 2 ψ³ - (1/2) ψ⁵ + (1/36) ψ⁷ ≥ 2 ψ³ - 0.5 * 0.235² ψ³ = 1.972 ψ³`
  -- `√3 (ψ - ψ³/6) ≥ 1.73205 ψ - 0.2887 ψ³` -> total `ψ³` coeff `≥ 1.972 - 0.2887 = 1.683 > 1.653`!
  have h3lo := sqrt3_gt
  have h3hi := sqrt3_lt
  have hψ2 : ψ ^ 2 ≤ (235 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hhi 2
  have hψ3 : 0 ≤ ψ ^ 3 := pow_nonneg h0 3
  have hψ5 : ψ ^ 5 ≤ (235 / 1000 : ℝ) ^ 2 * ψ ^ 3 := by
    have : ψ ^ 5 = ψ ^ 2 * ψ ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hψ2 hψ3
  have hψ7 : 0 ≤ ψ ^ 7 := pow_nonneg h0 7
  nlinarith

/-- **Step 1(1) Universal Floor:** `σ_base > 0.034983`. -/
lemma sigma_base_floor {ψ₁ ψ₂ θ : ℝ}
    (h10 : 0 < ψ₁) (h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi)
    (hSumGt : Real.pi / 3 < ψ₁ + ψ₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < ψ₁) :
    (34983 / 1000000 : ℝ) <
      melzakG ψ₁ θ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - θ) / 2) := by
  have hψ1_pi3 : ψ₁ ≤ Real.pi / 3 := by linarith
  have hS1 : 0 < melzakG ψ₁ θ - Fmaster ψ₁ := by
    have hB := melzakB_le_melzakG h10 (by linarith [Real.pi_pos]) (by linarith) (le_of_lt hθ1)
    have hA3 := Fmaster_admissible.2.2.2.2.1 ψ₁ h10 hψ1_pi3
    linarith
  have hu_lo : Real.pi / 6 ≤ ψ₂ + (ψ₁ - θ) / 2 := by linarith
  have hu_hi : ψ₂ + (ψ₁ - θ) / 2 ≤ Real.pi / 2 := by linarith
  linarith [h2Func_ge_floor hu_lo hu_hi]

/-- **Step 1(2) Linear Slope on `ψ̃₂ ∈ [1.46, π/2]`:**
    `σ_base ≥ 0.034983 + 0.3776 * (π / 2 - ψ̃₂)`. -/
lemma sigma_base_linear {ψ₁ ψ₂ θ : ℝ}
    (h10 : 0 < ψ₁) (_h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi)
    (h2lo : 146 / 100 ≤ ψ₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < ψ₁) :
    (34983 / 1000000 : ℝ) + (3776 / 10000 : ℝ) * (Real.pi / 2 - ψ₂) ≤
      melzakG ψ₁ θ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - θ) / 2) := by
  have hpiu := pi_lt_31415927
  set y : ℝ := Real.pi / 2 - ψ₂
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hyHi : y ≤ 1108 / 10000 := by dsimp only [y]; linarith
  have hψ1_le2y : ψ₁ ≤ 2 * y := by dsimp only [y]; linarith
  have hψ1_235 : ψ₁ ≤ 235 / 1000 := by linarith
  have h2y_235 : 2 * y ≤ 235 / 1000 := by linarith
  have hu_lo : 146 / 100 ≤ ψ₂ + (ψ₁ - θ) / 2 := by linarith
  have hu_hi : ψ₂ + (ψ₁ - θ) / 2 ≤ Real.pi / 2 := by linarith
  have hh2 := h2Func_ge_linear hu_lo hu_hi
  have hG := tildeG_01107_ge h10 (by linarith [pi_gt_31415926]) hθ0 (le_of_lt hθ1)
  have hEqG : melzakG ψ₁ θ + (8893 / 10000 : ℝ) * (Real.pi / 2 - (ψ₂ + (ψ₁ - θ) / 2)) =
      (Real.sqrt (rhoTri ψ₁ ^ 2 + 1 - 2 * rhoTri ψ₁ * Real.cos θ) + (1107 / 10000 : ℝ) * ((ψ₁ - θ) / 2)) +
      (8893 / 10000 : ℝ) * y := by
    unfold melzakG; dsimp only [y]; ring
  have hF1 : Fmaster ψ₁ = g1Func ψ₁ := Fmaster_eq_g1_on_0235 (le_of_lt h10) hψ1_235
  have hqAnti := q1Func_antitoneOn ⟨le_of_lt h10, hψ1_235⟩ ⟨by linarith, h2y_235⟩ hψ1_le2y
  have hqPoly := q1Func_poly_ge (by linarith : 0 ≤ 2 * y) h2y_235
  -- `0.8893 y - 0.2180 (2 y) - 0.5 (2 y)² + 1.653 (2 y)³ = y * (0.4533 - 2 y + 13.224 y²)`
  -- Minimum of `0.4533 - 2 y + 13.224 y²` is `0.4533 - 1 / 13.224 = 0.37768 > 0.3776`!
  have hQuad : (3776 / 10000 : ℝ) ≤ 4533 / 10000 - 2 * y + 13224 / 1000 * y ^ 2 := by
    nlinarith [sq_nonneg (y - 1000 / 13224)]
  have hMul := mul_le_mul_of_nonneg_left hQuad hy0
  linarith

/-! ### Step 2(1): Medium-Cherry Surplus (`ψ ∈ [0.50, 0.98]`) and `B(ψ) - Φ₀(ψ)` Bounds -/

/-- Helper lower bound on `melzakB ψ - Phi0Func ψ` at any knot `x` using `melzakB_ge_of_rho_ge`!
    We evaluate `melzakB(0.410) - Phi0(0.410) > 0.0300`, `melzakB(0.50) - Phi0(0.50) > 0.04336`,
    `melzakB(psi0) - Phi0(psi0) > 0.06918`, `melzakB(0.98) - Phi0(0.98) > 0.04641`,
    and `melzakB(π/3) - Phi0(π/3) > 0.01718`. -/
private lemma rhoTri_041_gt : (16075 / 10000 : ℝ) < rhoTri (41 / 100) := by
  unfold rhoTri
  have hc := cos_ge_deg6 (x := (41 / 100 : ℝ)) (by norm_num); norm_num at hc
  have hs := sin_ge_deg7 (x := (41 / 100 : ℝ)) (by norm_num); norm_num at hs
  have h3 := sqrt3_gt
  have hmul := mul_le_mul (le_of_lt h3) hs (by norm_num) (Real.sqrt_nonneg 3)
  linarith

private lemma rhoTri_050_gt : (170797 / 100000 : ℝ) < rhoTri (1 / 2) := by
  unfold rhoTri
  have hc := cos_ge_deg6 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hc
  have hs := sin_ge_deg7 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hs
  have h3 := sqrt3_gt
  have hmul := mul_le_mul (le_of_lt h3) hs (by norm_num) (Real.sqrt_nonneg 3)
  linarith

private lemma rhoTri_098_gt : (199548 / 100000 : ℝ) < rhoTri (49 / 50) := by
  unfold rhoTri
  have hc := cos_ge_deg10 (x := (49 / 50 : ℝ)) (by norm_num); norm_num at hc
  have hs := sin_ge_deg7 (x := (49 / 50 : ℝ)) (by norm_num); norm_num at hs
  have h3 := sqrt3_gt
  have hmul := mul_le_mul (le_of_lt h3) hs (by norm_num) (Real.sqrt_nonneg 3)
  linarith

lemma melzakB_sub_Phi0_041 : (300 / 10000 : ℝ) < melzakB (41 / 100) - Phi0Func (41 / 100) := by
  have hB := melzakB_ge_of_rho_ge (x := (41 / 100 : ℝ)) (rLo := 16075 / 10000) (by norm_num) (le_of_lt rhoTri_041_gt)
  have hsq : (15277 / 10000 : ℝ) < Real.sqrt ((16075 / 10000 : ℝ) ^ 2 - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hasin : (3162 / 10000 : ℝ) < Real.arcsin (1 / (2 * (16075 / 10000 : ℝ))) := by
    have h1 : Real.sin (3162 / 10000) < 1 / (2 * (16075 / 10000 : ℝ)) := by
      have hs := sin_le_deg5 (x := (3162 / 10000 : ℝ)) (by norm_num); norm_num at hs; linarith
    have h2 : (3162 / 10000 : ℝ) = Real.arcsin (Real.sin (3162 / 10000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]; exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h1 (by norm_num)
  -- `Phi0(0.41) = 0.82 - (1 / cos(0.41) - 1) < 0.7297`:
  have hcos : Real.cos (41 / 100) < 91713 / 100000 := by
    have hc := cos_le_deg8 (x := (41 / 100 : ℝ)) (by norm_num); norm_num at hc; linarith
  have hcosPos : 0 < Real.cos (41 / 100) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
  have hsec : (109035 / 100000 : ℝ) < 1 / Real.cos (41 / 100) := by
    rw [lt_div_iff₀ hcosPos]; nlinarith
  have hPhi : Phi0Func (41 / 100) = 2 * (41 / 100 : ℝ) - (1 / Real.cos (41 / 100) - 1) := by
    unfold Phi0Func; rw [ite_eq_left (show (41 / 100 : ℝ) ≤ psi0 by linarith [psi0_bounds.1])]
  linarith [sqrt3_lt, pi_lt_31415927]

lemma melzakB_sub_Phi0_050 : (4335 / 100000 : ℝ) < melzakB (1 / 2) - Phi0Func (1 / 2) := by
  have hB := melzakB_ge_of_rho_ge (x := (1 / 2 : ℝ)) (rLo := 170797 / 100000) (by norm_num) (le_of_lt rhoTri_050_gt)
  have hsq : (163314 / 100000 : ℝ) < Real.sqrt ((170797 / 100000 : ℝ) ^ 2 - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hasin : (29709 / 100000 : ℝ) < Real.arcsin (1 / (2 * (170797 / 100000 : ℝ))) := by
    have h1 : Real.sin (29709 / 100000) < 1 / (2 * (170797 / 100000 : ℝ)) := by
      have hs := sin_le_deg5 (x := (29709 / 100000 : ℝ)) (by norm_num); norm_num at hs; linarith
    have h2 : (29709 / 100000 : ℝ) = Real.arcsin (Real.sin (29709 / 100000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]; exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h1 (by norm_num)
  have hcos : Real.cos (1 / 2) < 877583 / 1000000 := by
    have hc := cos_le_deg8 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hc; linarith
  have hcosPos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
  have hsec : (1139493 / 1000000 : ℝ) < 1 / Real.cos (1 / 2) := by
    rw [lt_div_iff₀ hcosPos]; nlinarith
  have hPhi : Phi0Func (1 / 2) = 2 * (1 / 2 : ℝ) - (1 / Real.cos (1 / 2) - 1) := by
    unfold Phi0Func; rw [ite_eq_left (show (1 / 2 : ℝ) ≤ psi0 by linarith [psi0_bounds.1])]
  linarith [sqrt3_lt, pi_lt_31415927]

lemma melzakB_sub_Phi0_psi0 : (691 / 10000 : ℝ) < melzakB psi0 - Phi0Func psi0 := by
  have hrho : (18566 / 10000 : ℝ) < rhoTri psi0 := by
    unfold rhoTri
    have hsin : Real.sin psi0 = (Real.sqrt 5 - 1) / 2 := sin_psi0
    have h5lo : (2236067 / 1000000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcos : (78615 / 100000 : ℝ) < Real.cos psi0 := by
      have hsq : (78615 / 100000 : ℝ) ^ 2 < Real.cos psi0 ^ 2 := by rw [cos_psi0_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt cos_psi0_pos) hsq
    rw [hsin]
    have hmul := mul_le_mul (le_of_lt sqrt3_gt) (show (6180335 / 10000000 : ℝ) ≤ (Real.sqrt 5 - 1) / 2 by linarith)
      (by norm_num) (Real.sqrt_nonneg 3)
    linarith
  have hB := melzakB_ge_of_rho_ge (x := psi0) (rLo := 18566 / 10000) (by norm_num) (le_of_lt hrho)
  have hsq : (17880 / 10000 : ℝ) < Real.sqrt ((18566 / 10000 : ℝ) ^ 2 - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hasin : (2726 / 10000 : ℝ) < Real.arcsin (1 / (2 * (18566 / 10000 : ℝ))) := by
    have h1 : Real.sin (2726 / 10000) < 1 / (2 * (18566 / 10000 : ℝ)) := by
      have hs := sin_le_deg5 (x := (2726 / 10000 : ℝ)) (by norm_num); norm_num at hs; linarith
    have h2 : (2726 / 10000 : ℝ) = Real.arcsin (Real.sin (2726 / 10000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]; exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h1 (by norm_num)
  have hPhi : Phi0Func psi0 = bSuper + psi0 := by
    unfold Phi0Func bSuper; simp; ring
  linarith [sqrt3_lt, pi_lt_31415927, bSuper_bounds.2, psi0_bounds.2]

lemma melzakB_sub_Phi0_098 : (4640 / 100000 : ℝ) < melzakB (49 / 50) - Phi0Func (49 / 50) := by
  have hB := melzakB_ge_of_rho_ge (x := (49 / 50 : ℝ)) (rLo := 199548 / 100000) (by norm_num) (le_of_lt rhoTri_098_gt)
  have hsq : (193182 / 100000 : ℝ) < Real.sqrt ((199548 / 100000 : ℝ) ^ 2 - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hasin : (25326 / 100000 : ℝ) < Real.arcsin (1 / (2 * (199548 / 100000 : ℝ))) := by
    have h1 : Real.sin (25326 / 100000) < 1 / (2 * (199548 / 100000 : ℝ)) := by
      have hs := sin_le_deg5 (x := (25326 / 100000 : ℝ)) (by norm_num); norm_num at hs; linarith
    have h2 : (25326 / 100000 : ℝ) = Real.arcsin (Real.sin (25326 / 100000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]; exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h1 (by norm_num)
  have hPhi : Phi0Func (49 / 50) = bSuper + 49 / 50 := by
    unfold Phi0Func; rw [ite_eq_right (show ¬((49 / 50 : ℝ) ≤ psi0) by linarith [psi0_bounds.2])]
  linarith [sqrt3_lt, pi_lt_31415927, bSuper_bounds.2]

lemma melzakB_sub_Phi0_pi3 : (1718 / 100000 : ℝ) < melzakB (Real.pi / 3) - Phi0Func (Real.pi / 3) := by
  have hPhi : Phi0Func (Real.pi / 3) = bSuper + Real.pi / 3 := by
    unfold Phi0Func; simp [show ¬(Real.pi / 3 ≤ psi0) by linarith [psi0_bounds.2, pi_gt_31415926]]
  rw [hPhi]
  linarith [melzakB_pi_div_three_gt, bSuper_bounds.2]

/-- Helper: lower bound on `melzakBDeriv y` for `y ∈ [0, π/3]` from lower bounds on `rhoTri y`
    and `-sin y + √3 cos y`. -/
private lemma melzakBDeriv_ge_of_bounds {y rLo dLo : ℝ} (hr1 : 1 ≤ rLo) (hr : rLo ≤ rhoTri y)
    (hd0 : 0 ≤ dLo) (hd : dLo ≤ -Real.sin y + Real.sqrt 3 * Real.cos y) :
    1 / 2 + Real.sqrt (4 * rLo ^ 2 - 1) / (2 * rLo) * dLo ≤ melzakBDeriv y := by
  unfold melzakBDeriv
  have hrpos : 0 < rhoTri y := by linarith
  have h1 : Real.sqrt (4 * rLo ^ 2 - 1) / (2 * rLo) ≤
      Real.sqrt (4 * rhoTri y ^ 2 - 1) / (2 * rhoTri y) := by
    have hsq : (Real.sqrt (4 * rLo ^ 2 - 1) / (2 * rLo)) ^ 2 ≤
        (Real.sqrt (4 * rhoTri y ^ 2 - 1) / (2 * rhoTri y)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have hmul : Real.sqrt (4 * rLo ^ 2 - 1) / (2 * rLo) * dLo ≤
      Real.sqrt (4 * rhoTri y ^ 2 - 1) / (2 * rhoTri y) * (-Real.sin y + Real.sqrt 3 * Real.cos y) :=
    mul_le_mul h1 hd hd0 (by positivity)
  linarith

/-- Helper: `melzakBDeriv` is antitone on `[0, π/2]`. -/
private lemma melzakBDeriv_ge_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hypi : y ≤ Real.pi / 2) :
    melzakBDeriv y ≤ melzakBDeriv x := by
  have hAnti : AntitoneOn melzakBDeriv (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht; exact (melzakBDeriv_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht
      exact (melzakBDeriv_hasDerivAt (interior_subset ht).1 (interior_subset ht).2).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(melzakBDeriv_hasDerivAt htI.1 htI.2).deriv]
      have hr : 1 ≤ rhoTri t := rhoTri_ge_one htI.1 htI.2
      have hnum : 0 ≤ 2 * (rhoTri t ^ 4 - 1) := by have := one_le_pow₀ (n := 4) hr; linarith
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hAnti ⟨hx0, by linarith⟩ ⟨by linarith, hypi⟩ hxy

/-- On `[0.41, psi0]`, `melzakB - Phi0Func` is monotone increasing. -/
lemma melzakB_sub_Phi0_mono_041_psi0 :
    MonotoneOn (fun ψ => melzakB ψ - Phi0Func ψ) (Set.Icc (41 / 100 : ℝ) psi0) := by
  have hEq : ∀ t ∈ Set.Icc (41 / 100 : ℝ) psi0,
      melzakB t - Phi0Func t = melzakB t - (2 * t - (1 / Real.cos t - 1)) := by
    intro t ht; unfold Phi0Func; simp [ht.2]
  have hDeriv : ∀ t ∈ Set.Icc (41 / 100 : ℝ) psi0,
      HasDerivAt (fun x => melzakB x - (2 * x - (1 / Real.cos x - 1)))
        (melzakBDeriv t - (2 - Real.sin t / Real.cos t ^ 2)) t := by
    intro t ht
    have hcne : Real.cos t ≠ 0 := ne_of_gt
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 psi0_mem.2⟩)
    have h1 := melzakB_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2, psi0_mem.2])
    have h2 : HasDerivAt (fun x => 2 * x - (1 / Real.cos x - 1)) (2 - Real.sin t / Real.cos t ^ 2) t := by
      have hEq' : (fun x => 2 * x - (1 / Real.cos x - 1)) = (fun x => 2 * x - ((Real.cos x)⁻¹ - 1)) := by
        ext x; simp [one_div]
      rw [hEq']
      convert ((hasDerivAt_id' t).const_mul 2).fun_sub (((Real.hasDerivAt_cos t).inv hcne).fun_sub (hasDerivAt_const t (1 : ℝ))) using 1
      ring
    exact h1.fun_sub h2
  -- Knot lower bounds on `melzakBDeriv`:
  have hBd_045 : (156 / 100 : ℝ) < melzakBDeriv (9 / 20) := by
    have hc_lo := cos_ge_deg6 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hc_lo
    have hs_lo := sin_ge_deg7 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hs_lo
    have hs_hi := sin_le_deg5 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hs_hi
    have hrho : (165 / 100 : ℝ) ≤ rhoTri (9 / 20) := by unfold rhoTri; nlinarith [sqrt3_gt]
    have hd : (112 / 100 : ℝ) ≤ -Real.sin (9 / 20) + Real.sqrt 3 * Real.cos (9 / 20) := by nlinarith [sqrt3_gt]
    have h1 := melzakBDeriv_ge_of_bounds (y := (9 / 20 : ℝ)) (rLo := 165 / 100) (dLo := 112 / 100)
      (by norm_num) hrho (by norm_num) hd
    have hsq : (314 / 100 : ℝ) < Real.sqrt (4 * (165 / 100 : ℝ) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (314 / 100 : ℝ) / (2 * (165 / 100)) * (112 / 100) <
        Real.sqrt (4 * (165 / 100 : ℝ) ^ 2 - 1) / (2 * (165 / 100)) * (112 / 100) := by gcongr
    linarith
  have hBd_050 : (149 / 100 : ℝ) < melzakBDeriv (1 / 2) := by
    have hc_lo := cos_ge_deg6 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hc_lo
    have hs_hi := sin_le_deg5 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hs_hi
    have hrho : (170 / 100 : ℝ) ≤ rhoTri (1 / 2) := le_trans (by norm_num) (le_of_lt rhoTri_050_gt)
    have hd : (104 / 100 : ℝ) ≤ -Real.sin (1 / 2) + Real.sqrt 3 * Real.cos (1 / 2) := by nlinarith [sqrt3_gt]
    have h1 := melzakBDeriv_ge_of_bounds (y := (1 / 2 : ℝ)) (rLo := 170 / 100) (dLo := 104 / 100)
      (by norm_num) hrho (by norm_num) hd
    have hsq : (324 / 100 : ℝ) < Real.sqrt (4 * (170 / 100 : ℝ) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (324 / 100 : ℝ) / (2 * (170 / 100)) * (104 / 100) <
        Real.sqrt (4 * (170 / 100 : ℝ) ^ 2 - 1) / (2 * (170 / 100)) * (104 / 100) := by gcongr
    linarith
  have hBd_055 : (141 / 100 : ℝ) < melzakBDeriv (11 / 20) := by
    have hc_lo := cos_ge_deg6 (x := (11 / 20 : ℝ)) (by norm_num); norm_num at hc_lo
    have hs_lo := sin_ge_deg7 (x := (11 / 20 : ℝ)) (by norm_num); norm_num at hs_lo
    have hs_hi := sin_le_deg5 (x := (11 / 20 : ℝ)) (by norm_num); norm_num at hs_hi
    have hrho : (175 / 100 : ℝ) ≤ rhoTri (11 / 20) := by unfold rhoTri; nlinarith [sqrt3_gt]
    have hd : (95 / 100 : ℝ) ≤ -Real.sin (11 / 20) + Real.sqrt 3 * Real.cos (11 / 20) := by nlinarith [sqrt3_gt]
    have h1 := melzakBDeriv_ge_of_bounds (y := (11 / 20 : ℝ)) (rLo := 175 / 100) (dLo := 95 / 100)
      (by norm_num) hrho (by norm_num) hd
    have hsq : (3354 / 1000 : ℝ) < Real.sqrt (4 * (175 / 100 : ℝ) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (3354 / 1000 : ℝ) / (2 * (175 / 100)) * (95 / 100) <
        Real.sqrt (4 * (175 / 100 : ℝ) ^ 2 - 1) / (2 * (175 / 100)) * (95 / 100) := by gcongr
    linarith
  have hBd_060 : (132 / 100 : ℝ) < melzakBDeriv (3 / 5) := by
    have hc_lo := cos_ge_deg6 (x := (3 / 5 : ℝ)) (by norm_num); norm_num at hc_lo
    have hs_lo := sin_ge_deg7 (x := (3 / 5 : ℝ)) (by norm_num); norm_num at hs_lo
    have hs_hi := sin_le_deg5 (x := (3 / 5 : ℝ)) (by norm_num); norm_num at hs_hi
    have hrho : (180 / 100 : ℝ) ≤ rhoTri (3 / 5) := by unfold rhoTri; nlinarith [sqrt3_gt]
    have hd : (86 / 100 : ℝ) ≤ -Real.sin (3 / 5) + Real.sqrt 3 * Real.cos (3 / 5) := by nlinarith [sqrt3_gt]
    have h1 := melzakBDeriv_ge_of_bounds (y := (3 / 5 : ℝ)) (rLo := 180 / 100) (dLo := 86 / 100)
      (by norm_num) hrho (by norm_num) hd
    have hsq : (345 / 100 : ℝ) < Real.sqrt (4 * (180 / 100 : ℝ) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (345 / 100 : ℝ) / (2 * (180 / 100)) * (86 / 100) <
        Real.sqrt (4 * (180 / 100 : ℝ) ^ 2 - 1) / (2 * (180 / 100)) * (86 / 100) := by gcongr
    linarith
  have hBd_psi0 : (121 / 100 : ℝ) < melzakBDeriv psi0 := by
    have h5lo : (223606 / 100000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h5hi : Real.sqrt 5 < (223607 / 100000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hcos_lo : (7861 / 10000 : ℝ) < Real.cos psi0 := by
      have hsq : (7861 / 10000 : ℝ) ^ 2 < Real.cos psi0 ^ 2 := by rw [cos_psi0_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt cos_psi0_pos) hsq
    have hrho : (185 / 100 : ℝ) ≤ rhoTri psi0 := by unfold rhoTri; rw [sin_psi0]; nlinarith [sqrt3_gt]
    have hd : (74 / 100 : ℝ) ≤ -Real.sin psi0 + Real.sqrt 3 * Real.cos psi0 := by
      rw [sin_psi0]; nlinarith [sqrt3_gt]
    have h1 := melzakBDeriv_ge_of_bounds (y := psi0) (rLo := 185 / 100) (dLo := 74 / 100)
      (by norm_num) hrho (by norm_num) hd
    have hsq : (356 / 100 : ℝ) < Real.sqrt (4 * (185 / 100 : ℝ) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (356 / 100 : ℝ) / (2 * (185 / 100)) * (74 / 100) <
        Real.sqrt (4 * (185 / 100 : ℝ) ^ 2 - 1) / (2 * (185 / 100)) * (74 / 100) := by gcongr
    linarith
  -- Helper: `2 - sin t / cos² t` is decreasing on `[0, psi0]`, so for `a ≤ t`, `2 - sin t / cos² t ≤ 2 - sin a / cos² a`:
  have hPhiD_le : ∀ {a t : ℝ}, 0 ≤ a → a ≤ t → t ≤ psi0 →
      2 - Real.sin t / Real.cos t ^ 2 ≤ 2 - Real.sin a / Real.cos a ^ 2 := by
    intro a t ha0 hat htpsi
    have hsin : Real.sin a ≤ Real.sin t :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [psi0_mem.2]) hat
    have hcos : Real.cos t ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [psi0_mem.2]) hat
    have hcpt : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt htpsi psi0_mem.2⟩
    have hcpa : 0 < Real.cos a := by linarith
    have hsin_nn : 0 ≤ Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨ha0, by linarith [hat, htpsi, psi0_mem.2, Real.pi_pos]⟩
    have hdiv : Real.sin a / Real.cos a ^ 2 ≤ Real.sin t / Real.cos t ^ 2 :=
      div_le_div₀ (by linarith) hsin (sq_pos_of_pos hcpt) (pow_le_pow_left₀ (le_of_lt hcpt) hcos 2)
    linarith
  have hMonoF : MonotoneOn (fun x => melzakB x - (2 * x - (1 / Real.cos x - 1))) (Set.Icc (41 / 100 : ℝ) psi0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (hDeriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hDeriv t htI).deriv]
      by_cases h1 : t ≤ 9 / 20
      · have hB := melzakBDeriv_ge_of_le (by linarith [htI.1]) h1 (by linarith [pi_gt_31415926])
        have hP := hPhiD_le (by norm_num : (0 : ℝ) ≤ 41 / 100) htI.1 htI.2
        have hs := sin_ge_deg3 (x := (41 / 100 : ℝ)) (by norm_num); norm_num at hs
        have hc := cos_le_deg4 (x := (41 / 100 : ℝ)) (by norm_num); norm_num at hc
        have hcp : 0 < Real.cos (41 / 100) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
        have hdiv : (47 / 100 : ℝ) < Real.sin (41 / 100) / Real.cos (41 / 100) ^ 2 := by
          rw [lt_div_iff₀ (sq_pos_of_pos hcp)]; nlinarith
        linarith
      · by_cases h2 : t ≤ 1 / 2
        · have hB := melzakBDeriv_ge_of_le (by linarith) h2 (by linarith [pi_gt_31415926])
          have hP := hPhiD_le (by norm_num : (0 : ℝ) ≤ 9 / 20) (le_of_not_ge h1) htI.2
          have hs := sin_ge_deg3 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hs
          have hc := cos_le_deg4 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hc
          have hcp : 0 < Real.cos (9 / 20) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
          have hdiv : (53 / 100 : ℝ) < Real.sin (9 / 20) / Real.cos (9 / 20) ^ 2 := by
            rw [lt_div_iff₀ (sq_pos_of_pos hcp)]; nlinarith
          linarith
        · by_cases h3 : t ≤ 11 / 20
          · have hB := melzakBDeriv_ge_of_le (by linarith) h3 (by linarith [pi_gt_31415926])
            have hP := hPhiD_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_of_not_ge h2) htI.2
            have hs := sin_ge_deg3 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hs
            have hc := cos_le_deg4 (x := (1 / 2 : ℝ)) (by norm_num); norm_num at hc
            have hcp : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
            have hdiv : (62 / 100 : ℝ) < Real.sin (1 / 2) / Real.cos (1 / 2) ^ 2 := by
              rw [lt_div_iff₀ (sq_pos_of_pos hcp)]; nlinarith
            linarith
          · by_cases h4 : t ≤ 3 / 5
            · have hB := melzakBDeriv_ge_of_le (by linarith) h4 (by linarith [pi_gt_31415926])
              have hP := hPhiD_le (by norm_num : (0 : ℝ) ≤ 11 / 20) (le_of_not_ge h3) htI.2
              have hs := sin_ge_deg3 (x := (11 / 20 : ℝ)) (by norm_num); norm_num at hs
              have hc := cos_le_deg4 (x := (11 / 20 : ℝ)) (by norm_num); norm_num at hc
              have hcp : 0 < Real.cos (11 / 20) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
              have hdiv : (71 / 100 : ℝ) < Real.sin (11 / 20) / Real.cos (11 / 20) ^ 2 := by
                rw [lt_div_iff₀ (sq_pos_of_pos hcp)]; nlinarith
              linarith
            · have hB := melzakBDeriv_ge_of_le (by linarith) htI.2 (le_of_lt psi0_mem.2)
              have hP := hPhiD_le (by norm_num : (0 : ℝ) ≤ 3 / 5) (le_of_not_ge h4) htI.2
              have hs := sin_ge_deg3 (x := (3 / 5 : ℝ)) (by norm_num); norm_num at hs
              have hc := cos_le_deg4 (x := (3 / 5 : ℝ)) (by norm_num); norm_num at hc
              have hcp : 0 < Real.cos (3 / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [pi_gt_31415926]⟩
              have hdiv : (82 / 100 : ℝ) < Real.sin (3 / 5) / Real.cos (3 / 5) ^ 2 := by
                rw [lt_div_iff₀ (sq_pos_of_pos hcp)]; nlinarith
              linarith
  intro x hx y hy hxy
  dsimp only
  rw [hEq x hx, hEq y hy]
  exact hMonoF hx hy hxy

/-- **Step 2(1) Medium-Cherry Instant Closure:** for `ψ ∈ [0.50, 0.98]`, `0.04335 < B(ψ) - F_master(ψ)`. -/
lemma medium_cherry_surplus {ψ : ℝ} (hlo : 1 / 2 ≤ ψ) (hhi : ψ ≤ 49 / 50) :
    (4335 / 100000 : ℝ) < melzakB ψ - Fmaster ψ := by
  rw [Fmaster_eq_Phi0_ge_0305 (by linarith)]
  by_cases hpsi0 : ψ ≤ psi0
  · have h1 := melzakB_sub_Phi0_mono_041_psi0 ⟨by norm_num, by linarith [psi0_bounds.1]⟩ ⟨by linarith, hpsi0⟩ hlo
    linarith [melzakB_sub_Phi0_050]
  · -- Concave `melzakB - (bSuper + ·)` on `[psi0, 0.98]`:
    push Not at hpsi0
    have hEq : ∀ t ∈ Set.Icc psi0 (49 / 50 : ℝ), melzakB t - Phi0Func t = melzakB t - (bSuper + t) := by
      intro t ht
      rw [← Fmaster_eq_Phi0_ge_0305 (by linarith [ht.1, psi0_bounds.1]), Fmaster_eq_linear_ge_psi0 ht.1]
    have hConc : ConcaveOn ℝ (Set.Icc psi0 (49 / 50 : ℝ)) (fun t => melzakB t - (bSuper + t)) := by
      have h1 : ConcaveOn ℝ (Set.Icc psi0 (49 / 50 : ℝ)) melzakB :=
        melzakB_concaveOn.subset (fun t ht => ⟨by linarith [ht.1, psi0_mem.1], by linarith [ht.2, pi_gt_31415926]⟩)
          (convex_Icc _ _)
      have h2 : ConcaveOn ℝ (Set.Icc psi0 (49 / 50 : ℝ)) (fun t => -(bSuper + t)) :=
        (convexOn_const bSuper (convex_Icc _ _) |>.add (convexOn_id (convex_Icc _ _))).neg
      have hEqF : (fun t => melzakB t - (bSuper + t)) = melzakB + (fun t => -(bSuper + t)) := by ext t; simp [sub_eq_add_neg]
      rw [hEqF]; exact h1.add h2
    have hden : 0 < (49 / 50 : ℝ) - psi0 := by linarith [psi0_bounds.2]
    set lam : ℝ := (ψ - psi0) / ((49 / 50 : ℝ) - psi0)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    have hpt : (1 - lam) * psi0 + lam * (49 / 50 : ℝ) = ψ := by
      have : (1 - lam) * psi0 + lam * (49 / 50 : ℝ) = psi0 + lam * ((49 / 50 : ℝ) - psi0) := by ring
      rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
    have hc := hConc.2 ⟨le_rfl, by linarith [psi0_bounds.2]⟩ ⟨by linarith [psi0_bounds.2], le_rfl⟩
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, hpt] at hc
    rw [hEq ψ ⟨le_of_lt hpsi0, hhi⟩]
    have he1 : (4335 / 100000 : ℝ) < melzakB psi0 - (bSuper + psi0) := by
      rw [← hEq psi0 ⟨le_rfl, by linarith [psi0_bounds.2]⟩]; linarith [melzakB_sub_Phi0_psi0]
    have he2 : (4335 / 100000 : ℝ) < melzakB (49 / 50) - (bSuper + 49 / 50) := by
      rw [← hEq (49 / 50) ⟨by linarith [psi0_bounds.2], le_rfl⟩]; linarith [melzakB_sub_Phi0_098]
    exact convex_comb_lt hlam0 hlam1 he1 he2 hc

/-- On `[0.98, π/3]`, `0.01718 < melzakB ψ - Fmaster ψ`. -/
lemma melzakB_sub_Fmaster_098_pi3 {ψ : ℝ} (hlo : 49 / 50 ≤ ψ) (hhi : ψ ≤ Real.pi / 3) :
    (1718 / 100000 : ℝ) < melzakB ψ - Fmaster ψ := by
  have hEq : ∀ t ∈ Set.Icc (49 / 50 : ℝ) (Real.pi / 3), melzakB t - Fmaster t = melzakB t - (bSuper + t) :=
    fun t ht => by rw [Fmaster_eq_linear_ge_psi0 (by linarith [ht.1, psi0_bounds.2])]
  have hConc : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3)) (fun t => melzakB t - (bSuper + t)) := by
    have h1 : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3)) melzakB :=
      melzakB_concaveOn.subset (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩) (convex_Icc _ _)
    have h2 : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3)) (fun t => -(bSuper + t)) :=
      (convexOn_const bSuper (convex_Icc _ _) |>.add (convexOn_id (convex_Icc _ _))).neg
    have hEqF : (fun t => melzakB t - (bSuper + t)) = melzakB + (fun t => -(bSuper + t)) := by ext t; simp [sub_eq_add_neg]
    rw [hEqF]; exact h1.add h2
  have hden : 0 < Real.pi / 3 - 49 / 50 := by linarith [pi_gt_31415926]
  set lam : ℝ := (ψ - 49 / 50) / (Real.pi / 3 - 49 / 50)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpt : (1 - lam) * (49 / 50 : ℝ) + lam * (Real.pi / 3) = ψ := by
    have : (1 - lam) * (49 / 50 : ℝ) + lam * (Real.pi / 3) = 49 / 50 + lam * (Real.pi / 3 - 49 / 50) := by ring
    rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hle_ep : (49 / 50 : ℝ) ≤ Real.pi / 3 := by linarith [pi_gt_31415926]
  have hc := hConc.2 ⟨le_rfl, hle_ep⟩ ⟨hle_ep, le_rfl⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, hpt] at hc
  rw [hEq ψ ⟨hlo, hhi⟩]
  have he1 : (1718 / 100000 : ℝ) < melzakB (49 / 50) - (bSuper + 49 / 50) := by
    rw [← hEq (49 / 50) ⟨le_rfl, hle_ep⟩, Fmaster_eq_Phi0_ge_0305 (by norm_num)]
    linarith [melzakB_sub_Phi0_098]
  have he2 : (1718 / 100000 : ℝ) < melzakB (Real.pi / 3) - (bSuper + Real.pi / 3) := by
    rw [← hEq (Real.pi / 3) ⟨hle_ep, le_rfl⟩, Fmaster_eq_Phi0_ge_0305 (by linarith [pi_gt_31415926])]
    exact melzakB_sub_Phi0_pi3
  exact convex_comb_lt hlam0 hlam1 he1 he2 hc

/-! ### Helper Bounds on `betaZero` and `deltaZero` -/

/-- `betaZero` is monotone increasing on `(0, π/2]`: Wait — `betaZero(ψ) = (ψ - π/6 + arcsin(1/(2 r))) / 2`,
    and on `[0, π/3]`, `r = rhoTri ψ` is increasing, so `arcsin(1/(2 r))` is decreasing, Wait: `betaZero` itself
    can be bounded at knots directly via `thetaZero`! Even better: `betaZero` is strictly increasing on `(0, π/2]`
    because `thetaZero'(ψ) = -r' / (r √(4 r² - 1)) < 1`?
    Actually for `ψ ∈ [a, b] ⊆ (0, π/3]`: `r(ψ) ≥ r(a) => arcsin(1/(2 r(ψ))) ≤ arcsin(1/(2 r(a)))`,
    Wait: at `b`, `betaZero(ψ) ≤ (b - π/6 + arcsin(1/(2 r(a)))) / 2` — even simpler:
    `betaZero'(ψ) = (1 - r' / (r √(4 r² - 1))) / 2`, where `|r'| ≤ √3` and `r √(4 r² - 1) ≥ √3`, so `betaZero'(ψ) ≥ 0`
    on ALL of `[0, π/2]`!! -/
lemma betaZero_monotoneOn : MonotoneOn betaZero (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hd : ∀ ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt betaZero
        ((1 - (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) /
            (rhoTri ψ * Real.sqrt (4 * rhoTri ψ ^ 2 - 1))) / 2) ψ := by
    intro ψ hψ
    have hr : 1 < rhoTri ψ := rhoTri_gt_one hψ.1 (le_of_lt hψ.2)
    have hrad : 0 < 4 * rhoTri ψ ^ 2 - 1 := by nlinarith
    have h1 : HasDerivAt (fun t => 1 / (2 * rhoTri t))
        (-(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (2 * rhoTri ψ ^ 2)) ψ := by
      have hInv := ((rhoTri_hasDerivAt ψ).const_mul (2 : ℝ)).inv (by linarith)
      have hEq : (fun t => 1 / (2 * rhoTri t)) = (fun t => (2 * rhoTri t)⁻¹) := by ext t; simp [one_div]
      rw [hEq]
      convert hInv using 1
      have hr0 : rhoTri ψ ≠ 0 := by linarith
      field_simp [hr0]
    have hasin : HasDerivAt (fun t => Real.arcsin (1 / (2 * rhoTri t)))
        ((-(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (2 * rhoTri ψ ^ 2)) /
          Real.sqrt (1 - (1 / (2 * rhoTri ψ)) ^ 2)) ψ := by
      have hAs := Real.hasDerivAt_arcsin (x := 1 / (2 * rhoTri ψ))
        (ne_of_gt (by linarith [div_pos one_pos (show 0 < 2 * rhoTri ψ by linarith)]))
        (ne_of_lt ((div_lt_one (by linarith)).2 (by linarith)))
      change HasDerivAt (Real.arcsin ∘ fun t => 1 / (2 * rhoTri t)) _ ψ
      exact (hAs.comp ψ h1).congr_deriv (by ring)
    have hSq : Real.sqrt (1 - (1 / (2 * rhoTri ψ)) ^ 2) = Real.sqrt (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ) := by
      have hE : 1 - (1 / (2 * rhoTri ψ)) ^ 2 = (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ) ^ 2 := by
        rw [div_pow, one_pow, one_sub_div (by positivity)]; congr 1; ring
      rw [hE, Real.sqrt_div (by linarith), Real.sqrt_sq (by linarith)]
    rw [hSq] at hasin
    have hSimp : ((-(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (2 * rhoTri ψ ^ 2)) /
        (Real.sqrt (4 * rhoTri ψ ^ 2 - 1) / (2 * rhoTri ψ))) =
        -(-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (rhoTri ψ * Real.sqrt (4 * rhoTri ψ ^ 2 - 1)) := by
      field_simp [show rhoTri ψ ≠ 0 by linarith, ne_of_gt (Real.sqrt_pos.2 hrad)]
    rw [hSimp] at hasin
    have hEqB : betaZero = fun t => (t - (Real.pi / 6 - Real.arcsin (1 / (2 * rhoTri t)))) / 2 := rfl
    rw [hEqB]
    have hTot := ((hasDerivAt_id' ψ).fun_sub ((hasDerivAt_const ψ (Real.pi / 6)).fun_sub hasin)).div_const 2
    convert hTot using 1; ring
  have hCont : ContinuousOn betaZero (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    unfold betaZero thetaZero
    refine ((continuousOn_id.sub (continuousOn_const.sub ?_)).div_const 2)
    refine Real.continuous_arcsin.comp_continuousOn ?_
    refine continuousOn_const.div (continuousOn_const.mul ?_) (fun t ht => by
      have := rhoTri_ge_one ht.1 ht.2; linarith)
    unfold rhoTri; exact (Real.continuous_cos.add (continuous_const.mul Real.continuous_sin)).continuousOn
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hCont
  · intro ψ hψ; rw [interior_Icc] at hψ; exact (hd ψ hψ).differentiableAt.differentiableWithinAt
  · intro ψ hψ
    rw [interior_Icc] at hψ
    rw [(hd ψ hψ).deriv]
    have hr : 1 < rhoTri ψ := rhoTri_gt_one hψ.1 (le_of_lt hψ.2)
    have hden : 0 < rhoTri ψ * Real.sqrt (4 * rhoTri ψ ^ 2 - 1) := by
      have : 0 < 4 * rhoTri ψ ^ 2 - 1 := by nlinarith
      positivity
    -- Want `(-sin ψ + √3 cos ψ) / (r √(4 r² - 1)) ≤ 1`, i.e., `-sin ψ + √3 cos ψ ≤ r √(4 r² - 1)`:
    -- On `(0, π/2)`, `-sin ψ + √3 cos ψ ≤ √3 < r √(4 r² - 1)`!
    have hnum : -Real.sin ψ + Real.sqrt 3 * Real.cos ψ ≤ Real.sqrt 3 := by
      have hsin : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hψ.1, by linarith [hψ.2, Real.pi_pos]⟩
      have hcos : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
      have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
    have hdenGe : Real.sqrt 3 ≤ rhoTri ψ * Real.sqrt (4 * rhoTri ψ ^ 2 - 1) := by
      have h1 : Real.sqrt 3 ≤ Real.sqrt (4 * rhoTri ψ ^ 2 - 1) :=
        Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [Real.sqrt_nonneg 3]
    have hdiv : (-Real.sin ψ + Real.sqrt 3 * Real.cos ψ) / (rhoTri ψ * Real.sqrt (4 * rhoTri ψ ^ 2 - 1)) ≤ 1 := by
      rw [div_le_one hden]; linarith
    linarith

lemma betaZero_0305_lt : betaZero (61 / 200) < (638 / 10000 : ℝ) := by
  unfold betaZero thetaZero
  have hrho : (147396 / 100000 : ℝ) < rhoTri (61 / 200) := by
    unfold rhoTri
    have hc := cos_ge_deg6 (x := (61 / 200 : ℝ)) (by norm_num); norm_num at hc
    have hs := sin_ge_deg7 (x := (61 / 200 : ℝ)) (by norm_num); norm_num at hs
    have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
    linarith
  have hasin : Real.arcsin (1 / (2 * rhoTri (61 / 200))) < (3461 / 10000 : ℝ) := by
    have h1 : 1 / (2 * rhoTri (61 / 200)) < Real.sin (3461 / 10000) := by
      have hs := sin_ge_deg7 (x := (3461 / 10000 : ℝ)) (by norm_num); norm_num at hs
      rw [div_lt_iff₀ (by linarith)]
      have hmul := mul_le_mul hs (show (2 * (147396 / 100000 : ℝ)) ≤ 2 * rhoTri (61 / 200) by linarith) (by norm_num) (by linarith)
      linarith
    have h2 : (3461 / 10000 : ℝ) = Real.arcsin (Real.sin (3461 / 10000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]
    exact Real.arcsin_lt_arcsin (by linarith [div_pos one_pos (show 0 < 2 * rhoTri (61 / 200) by linarith)]) h1 (Real.sin_le_one _)
  linarith [pi_gt_31415926]

lemma betaZero_040_lt : betaZero (2 / 5) < (977 / 10000 : ℝ) := by
  unfold betaZero thetaZero
  have hrho : (15955 / 10000 : ℝ) < rhoTri (2 / 5) := by
    unfold rhoTri
    have hc := cos_ge_deg6 (x := (2 / 5 : ℝ)) (by norm_num); norm_num at hc
    have hs := sin_ge_deg7 (x := (2 / 5 : ℝ)) (by norm_num); norm_num at hs
    have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
    linarith
  have hasin : Real.arcsin (1 / (2 * rhoTri (2 / 5))) < (3188 / 10000 : ℝ) := by
    have h1 : 1 / (2 * rhoTri (2 / 5)) < Real.sin (3188 / 10000) := by
      have hs := sin_ge_deg7 (x := (3188 / 10000 : ℝ)) (by norm_num); norm_num at hs
      rw [div_lt_iff₀ (by linarith)]
      have hmul := mul_le_mul hs (show (2 * (15955 / 10000 : ℝ)) ≤ 2 * rhoTri (2 / 5) by linarith) (by norm_num) (by linarith)
      linarith
    have h2 : (3188 / 10000 : ℝ) = Real.arcsin (Real.sin (3188 / 10000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]
    exact Real.arcsin_lt_arcsin (by linarith [div_pos one_pos (show 0 < 2 * rhoTri (2 / 5) by linarith)]) h1 (Real.sin_le_one _)
  linarith [pi_gt_31415926]

lemma betaZero_050_lt : betaZero (1 / 2) < (1368 / 10000 : ℝ) := by
  unfold betaZero thetaZero
  have hrho := rhoTri_050_gt
  have hasin : Real.arcsin (1 / (2 * rhoTri (1 / 2))) < (2971 / 10000 : ℝ) := by
    have h1 : 1 / (2 * rhoTri (1 / 2)) < Real.sin (2971 / 10000) := by
      have hs := sin_ge_deg7 (x := (2971 / 10000 : ℝ)) (by norm_num); norm_num at hs
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : (2971 / 10000 : ℝ) = Real.arcsin (Real.sin (2971 / 10000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [h2]
    exact Real.arcsin_lt_arcsin (by linarith [div_pos one_pos (show 0 < 2 * rhoTri (1 / 2) by linarith)]) h1 (Real.sin_le_one _)
  linarith [pi_gt_31415926]

lemma deltaZero_ge_01350 {ψ : ℝ} (hlo : 49 / 50 ≤ ψ) (hhi : ψ ≤ 1065 / 1000) :
    (1350 / 10000 : ℝ) ≤ deltaZero ψ := by
  unfold deltaZero thetaZero
  -- On `[0.98, 1.065]`, `rhoTri ψ = 2 sin(ψ + π/6) ≥ 2 sin(0.98 + π/6) > 1.995`!
  have hrho : (199548 / 100000 : ℝ) < rhoTri ψ := by
    have hsin : Real.sin (49 / 50 + Real.pi / 6) ≤ Real.sin (ψ + Real.pi / 6) := by
      by_cases h1 : ψ + Real.pi / 6 ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 (by linarith)
      · push Not at h1
        rw [← Real.sin_pi_sub (ψ + Real.pi / 6)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith [pi_gt_31415926])
    have hle : rhoTri (49 / 50) ≤ rhoTri ψ := by
      rw [rhoTri_eq_two_sin, rhoTri_eq_two_sin]; linarith
    linarith [rhoTri_098_gt]
  have hasin : Real.arcsin (1 / (2 * rhoTri ψ)) < (2535 / 10000 : ℝ) := by
    have h1 : 1 / (2 * rhoTri ψ) < Real.sin (507 / 2000) := by
      have hs := sin_ge_deg7 (x := (507 / 2000 : ℝ)) (by norm_num); norm_num at hs
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : (507 / 2000 : ℝ) = Real.arcsin (Real.sin (507 / 2000)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
    rw [show (2535 / 10000 : ℝ) = 507 / 2000 by norm_num, h2]
    exact Real.arcsin_lt_arcsin (by linarith [div_pos one_pos (show 0 < 2 * rhoTri ψ by linarith)]) h1 (Real.sin_le_one _)
  linarith [pi_gt_31415926]

/-! ### Step 1(3): Non-Extreme Base-Case Floor (`ψ̃₂ ≤ 1.46 ⇒ σ_base > 0.0780`) -/

private lemma sigma_base_hm23 :
    -(574 / 10000 : ℝ) < rhoTri (23 / 100) - 105423 / 100000 - 161364 / 100000 * (23 / 100) := by
  unfold rhoTri
  have hc := cos_ge_deg6 (x := (23 / 100 : ℝ)) (by norm_num); norm_num at hc
  have hs := sin_ge_deg7 (x := (23 / 100 : ℝ)) (by norm_num); norm_num at hs
  have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
  linarith

private lemma sigma_base_hm2y {y : ℝ} (hy_lo : 23 / 200 < y) (hy_hi : y < 25080 / 100000) :
    (445 / 10000 : ℝ) < rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y) + 8893 / 10000 * y := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have hConcG : ConcaveOn ℝ (Set.Icc (23 / 200 : ℝ) (2508 / 10000))
      (fun t => rhoTri (2 * t) - 105423 / 100000 - 233798 / 100000 * t) := by
    have hrho : ConcaveOn ℝ (Set.Icc (23 / 200 : ℝ) (2508 / 10000)) (fun t => rhoTri (2 * t)) := by
      refine ⟨convex_Icc _ _, fun a ha b hb p q hp hq hpq => ?_⟩
      have hEq : ∀ t, rhoTri (2 * t) = 2 * Real.sin (2 * t + Real.pi / 6) := fun t => rhoTri_eq_two_sin _
      simp only [hEq, smul_eq_mul]
      have h := sin_concaveOn_Icc.2 (x := 2 * a + Real.pi / 6) (y := 2 * b + Real.pi / 6)
        ⟨by linarith [ha.1, hpil], by linarith [ha.2, hpiu]⟩
        ⟨by linarith [hb.1, hpil], by linarith [hb.2, hpiu]⟩ hp hq hpq
      simp only [smul_eq_mul] at h
      have hArg : p * (2 * a + Real.pi / 6) + q * (2 * b + Real.pi / 6) = 2 * (p * a + q * b) + Real.pi / 6 := by
        linear_combination (Real.pi / 6) * hpq
      rw [hArg] at h; linarith
    have hAff : ConcaveOn ℝ (Set.Icc (23 / 200 : ℝ) (2508 / 10000))
        (fun t => -(105423 / 100000 + 233798 / 100000 * t)) :=
      (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
    have hEqF : (fun t => rhoTri (2 * t) - 105423 / 100000 - 233798 / 100000 * t) =
        (fun t => rhoTri (2 * t)) + (fun t => -(105423 / 100000 + 233798 / 100000 * t)) := by ext t; simp; ring
    rw [hEqF]; exact hrho.add hAff
  have hg1 : (445 / 10000 : ℝ) < rhoTri (2 * (23 / 200 : ℝ)) - 105423 / 100000 - 233798 / 100000 * (23 / 200) := by
    rw [show (2 * (23 / 200 : ℝ)) = 23 / 100 by norm_num]; linarith [sigma_base_hm23]
  have hg2 : (445 / 10000 : ℝ) < rhoTri (2 * (2508 / 10000 : ℝ)) - 105423 / 100000 - 233798 / 100000 * (2508 / 10000) := by
    rw [show (2 * (2508 / 10000 : ℝ)) = 627 / 1250 by norm_num]
    unfold rhoTri
    have hc := cos_ge_deg6 (x := (627 / 1250 : ℝ)) (by norm_num); norm_num at hc
    have hs := sin_ge_deg7 (x := (627 / 1250 : ℝ)) (by norm_num); norm_num at hs
    have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
    linarith
  have hden : 0 < (2508 / 10000 : ℝ) - 23 / 200 := by norm_num
  set lam : ℝ := (y - 23 / 200) / (2508 / 10000 - 23 / 200)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpt : (1 - lam) * (23 / 200 : ℝ) + lam * (2508 / 10000) = y := by
    have : (1 - lam) * (23 / 200 : ℝ) + lam * (2508 / 10000) = 23 / 200 + lam * (2508 / 10000 - 23 / 200) := by ring
    rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hc := hConcG.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, hpt] at hc
  have hEqG' : rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y) + 8893 / 10000 * y =
      rhoTri (2 * y) - 105423 / 100000 - 233798 / 100000 * y := by ring
  rw [hEqG']; exact convex_comb_lt hlam0 hlam1 hg1 hg2 hc

private lemma sigma_base_nonextreme_lt132 {ψ₁ ψ₂ θ : ℝ}
    (h10 : 0 < ψ₁) (h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi) (hSumGt : Real.pi / 3 < ψ₁ + ψ₂)
    (h2lt132 : ψ₂ < 132 / 100) (hθ0 : 0 ≤ θ) (hθ1 : θ < ψ₁)
    (hu1525 : 1525 / 1000 < ψ₂ + (ψ₁ - θ) / 2) :
    (780 / 10000 : ℝ) <
      melzakG ψ₁ θ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - θ) / 2) := by
  have hpiu := pi_lt_31415927
  have hψ1_pi3 : ψ₁ ≤ Real.pi / 3 := by linarith
  set β : ℝ := (ψ₁ - θ) / 2
  set u : ℝ := ψ₂ + β
  have hu_lo : Real.pi / 6 ≤ u := by dsimp only [u, β]; linarith
  have hu_hi : u ≤ Real.pi / 2 := by dsimp only [u, β]; linarith
  have hh2_lin := h2Func_ge_linear (by linarith : 146 / 100 ≤ u) hu_hi
  have hβ_gt : 205 / 1000 < β := by dsimp only [u] at hu1525; linarith
  have hψ1_gt : 41 / 100 < ψ₁ := by dsimp only [β] at hβ_gt; linarith
  have hh2_fl := h2Func_ge_floor hu_lo hu_hi
  by_cases h50 : ψ₁ < 1 / 2
  · have hBsub : (300 / 10000 : ℝ) < melzakB ψ₁ - Fmaster ψ₁ := by
      rw [Fmaster_eq_Phi0_ge_0305 (by linarith)]
      have h1 := melzakB_sub_Phi0_mono_041_psi0 ⟨le_rfl, by linarith [psi0_bounds.1]⟩
        ⟨le_of_lt hψ1_gt, by linarith [psi0_bounds.1]⟩ (le_of_lt hψ1_gt)
      linarith [melzakB_sub_Phi0_041]
    have hb0 : betaZero ψ₁ < 1368 / 10000 :=
      lt_of_le_of_lt (betaZero_monotoneOn ⟨le_of_lt h10, by linarith⟩ ⟨by norm_num, by linarith⟩ (le_of_lt h50))
        betaZero_050_lt
    have hθ_le : θ ≤ thetaZero ψ₁ := by unfold betaZero at hb0; dsimp only [β] at hβ_gt; linarith
    have hQ := melzakG_quad_ge_148 (le_of_lt hψ1_gt) (by linarith) hθ0 hθ_le
    have hDiff : (682 / 10000 : ℝ) < β - betaZero ψ₁ := by linarith
    have hSq : (682 / 10000 : ℝ) ^ 2 ≤ ((ψ₁ - θ) / 2 - betaZero ψ₁) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hDiff) 2
    linarith
  · push Not at h50
    by_cases h98 : ψ₁ ≤ 49 / 50
    · have hB := melzakB_le_melzakG h10 (by linarith) (by linarith) (le_of_lt hθ1)
      linarith [medium_cherry_surplus h50 h98]
    · push Not at h98
      have hBsub := melzakB_sub_Fmaster_098_pi3 (le_of_lt h98) hψ1_pi3
      have hd0 := deltaZero_ge_01350 (le_of_lt h98) (by linarith [pi_lt_31415927])
      have hUgap : betaZero ψ₁ + deltaZero ψ₁ - β ≤ Real.pi / 2 - u := by
        unfold betaZero deltaZero; dsimp only [u, β]; linarith
      by_cases hβ_le : β ≤ betaZero ψ₁
      · have hB := melzakB_le_melzakG h10 (by linarith) (by linarith) (le_of_lt hθ1)
        linarith
      · push Not at hβ_le
        have hθ_le : θ ≤ thetaZero ψ₁ := by unfold betaZero at hβ_le; dsimp only [β] at hβ_le; linarith
        have hQ := melzakG_quad_ge_148 (by linarith) (by linarith) hθ0 hθ_le
        set δ : ℝ := β - betaZero ψ₁
        have hMin : (532 / 10000 : ℝ) < (296 / 100 : ℝ) * δ ^ 2 + (8893 / 10000 : ℝ) * (1350 / 10000 - δ) := by
          nlinarith [sq_nonneg (δ - 8893 / 59200)]
        dsimp only [δ, β] at hMin hQ ⊢
        dsimp only [u, β] at hh2_lin
        linarith

/-- **Step 1(3) Non-Extreme Base-Case Floor:** if `ψ̃₂ ≤ 1.46`, then `σ_base > 0.0780`. -/
lemma sigma_base_nonextreme {ψ₁ ψ₂ θ : ℝ}
    (h10 : 0 < ψ₁) (h12 : ψ₁ ≤ ψ₂) (hSumLe : ψ₁ + 2 * ψ₂ ≤ Real.pi)
    (hSumGt : Real.pi / 3 < ψ₁ + ψ₂) (h2le : ψ₂ ≤ 146 / 100)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < ψ₁) :
    (780 / 10000 : ℝ) <
      melzakG ψ₁ θ - Fmaster ψ₁ + h2Func (ψ₂ + (ψ₁ - θ) / 2) := by
  have hpil := pi_gt_31415926
  have hpiu := pi_lt_31415927
  have hψ1_pi3 : ψ₁ ≤ Real.pi / 3 := by linarith
  set β : ℝ := (ψ₁ - θ) / 2
  set u : ℝ := ψ₂ + β
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβhi : β ≤ ψ₁ / 2 := by dsimp only [β]; linarith
  have hu_lo : Real.pi / 6 ≤ u := by dsimp only [u]; linarith
  have hu_hi : u ≤ Real.pi / 2 := by dsimp only [u]; linarith
  have hS1_pos : 0 < melzakG ψ₁ θ - Fmaster ψ₁ := by
    have hB := melzakB_le_melzakG h10 (by linarith) (by linarith) (le_of_lt hθ1)
    have hA3 := Fmaster_admissible.2.2.2.2.1 ψ₁ h10 hψ1_pi3
    linarith
  by_cases hu1525 : u ≤ 1525 / 1000
  · linarith [h2Func_gt_nonextreme hu_lo hu1525]
  · push Not at hu1525
    have hh2_lin := h2Func_ge_linear (by linarith : 146 / 100 ≤ u) hu_hi
    by_cases h2ge132 : 132 / 100 ≤ ψ₂
    · -- `ψ₂ ∈ [1.32, 1.46]`, so `y := π/2 - ψ₂ ∈ [0.11079, 0.25080]`:
      set y : ℝ := Real.pi / 2 - ψ₂
      have hy_lo : 11079 / 100000 < y := by dsimp only [y]; linarith
      have hy_hi : y < 25080 / 100000 := by dsimp only [y]; linarith
      have hψ1_le2y : ψ₁ ≤ 2 * y := by dsimp only [y]; linarith
      have hG := tildeG_01107_ge h10 hψ1_pi3 hθ0 (le_of_lt hθ1)
      have hEqG : melzakG ψ₁ θ + (8893 / 10000 : ℝ) * (Real.pi / 2 - u) =
          (Real.sqrt (rhoTri ψ₁ ^ 2 + 1 - 2 * rhoTri ψ₁ * Real.cos θ) + (1107 / 10000 : ℝ) * β) +
          (8893 / 10000 : ℝ) * y := by
        unfold melzakG; dsimp only [u, β, y]; ring
      by_cases hψ1_23 : ψ₁ ≤ 23 / 100
      · have hF1 : Fmaster ψ₁ = g1Func ψ₁ := Fmaster_eq_g1_on_0235 (le_of_lt h10) (by linarith)
        by_cases hy115 : y ≤ 115 / 1000
        · have h2y_235 : 2 * y ≤ 235 / 1000 := by linarith
          have hqAnti := q1Func_antitoneOn ⟨le_of_lt h10, by linarith⟩ ⟨by linarith, h2y_235⟩ hψ1_le2y
          have hqPoly := q1Func_poly_ge (by linarith : 0 ≤ 2 * y) h2y_235
          -- On `y ∈ [0.11079, 0.115]`: `0.4533 - 2 y + 13.224 y² ≥ 0.4533 - 0.230 + 13.224 * 0.11079² > 0.3855`,
          -- `0.11079 * 0.3855 = 0.04271`, `+ 0.034983 = 0.07769`... tighten to `y * (0.4533 - 2 y + 13.224 y²)`:
          -- At `y = 0.11079`: `0.4533 - 0.22158 + 13.224 * 0.0122744 = 0.39403`, and deriv `0.4533 - 4 y + 39.672 y² > 0.48 > 0`!
          have hCub : (436 / 10000 : ℝ) < y * (4533 / 10000 - 2 * y + 13224 / 1000 * y ^ 2) := by
            have h1 : y - 11079 / 100000 > 0 := by linarith
            -- `f(y) = f(a) + (y - a) * (0.4533 - 2(y+a) + 13.224(y²+ya+a²))` where the second factor `> 0`!
            have hId : y * (4533 / 10000 - 2 * y + 13224 / 1000 * y ^ 2) -
                (11079 / 100000 : ℝ) * (4533 / 10000 - 2 * (11079 / 100000) + 13224 / 1000 * (11079 / 100000) ^ 2) =
                (y - 11079 / 100000) * (4533 / 10000 - 2 * (y + 11079 / 100000) +
                  13224 / 1000 * (y ^ 2 + y * (11079 / 100000) + (11079 / 100000) ^ 2)) := by ring
            have hPos : 0 < 4533 / 10000 - 2 * (y + 11079 / 100000) +
                13224 / 1000 * (y ^ 2 + y * (11079 / 100000) + (11079 / 100000) ^ 2) := by nlinarith
            have hMulPos := mul_pos h1 hPos
            have hAtA : (436 / 10000 : ℝ) <
                (11079 / 100000 : ℝ) * (4533 / 10000 - 2 * (11079 / 100000) + 13224 / 1000 * (11079 / 100000) ^ 2) := by
              norm_num
            linarith
          dsimp only [β] at hEqG; dsimp only at hqAnti
          have hPolyEq : -(2180 / 10000 : ℝ) * (2 * y) - 1 / 2 * (2 * y) ^ 2 + 1653 / 1000 * (2 * y) ^ 3 +
              (8893 / 10000 : ℝ) * y = y * (4533 / 10000 - 2 * y + 13224 / 1000 * y ^ 2) := by ring
          linarith
        · push Not at hy115
          have hqAnti := q1Func_antitoneOn ⟨le_of_lt h10, by linarith⟩ ⟨by norm_num, by norm_num⟩ hψ1_23
          have hqPoly := q1Func_poly_ge (by norm_num : (0 : ℝ) ≤ 23 / 100) (by norm_num)
          dsimp only [β] at hEqG; dsimp only at hqAnti
          linarith
      · -- `ψ₁ ∈ (0.23, 2 y]` (`y > 0.115`): use `Fmaster ψ₁ ≤ L031(ψ₁) = 0.05423 + 1.66364 ψ₁`!
        push Not at hψ1_23
        have hF1 := Fmaster_le_L031 (le_of_lt h10)
        -- `m(ψ) := rhoTri ψ - 1.05423 - 1.61364 ψ` is concave on `[0.23, 2 y]`, so `m(ψ₁) ≥ min(m(0.23), m(2 y))`!
        have hConcM : ConcaveOn ℝ (Set.Icc (23 / 100 : ℝ) (2 * y))
            (fun t => rhoTri t - 105423 / 100000 - 161364 / 100000 * t) := by
          have hrho : ConcaveOn ℝ (Set.Icc (23 / 100 : ℝ) (2 * y)) rhoTri := by
            have hEq : rhoTri = fun t => 2 * Real.sin (t + Real.pi / 6) := by ext t; exact rhoTri_eq_two_sin t
            rw [hEq]
            have hs : ConcaveOn ℝ (Set.Icc (23 / 100 : ℝ) (2 * y)) (fun t => Real.sin (t + Real.pi / 6)) := by
              refine ⟨convex_Icc _ _, fun a ha b hb p q hp hq hpq => ?_⟩
              have h := sin_concaveOn_Icc.2 (x := a + Real.pi / 6) (y := b + Real.pi / 6)
                ⟨by linarith [ha.1, hpil], by linarith [ha.2, hy_hi, hpiu]⟩
                ⟨by linarith [hb.1, hpil], by linarith [hb.2, hy_hi, hpiu]⟩ hp hq hpq
              simp only [smul_eq_mul] at h ⊢
              have hArg : p * (a + Real.pi / 6) + q * (b + Real.pi / 6) = (p * a + q * b) + Real.pi / 6 := by
                linear_combination (Real.pi / 6) * hpq
              rw [hArg] at h; exact h
            exact hs.smul (by norm_num)
          have hAff : ConcaveOn ℝ (Set.Icc (23 / 100 : ℝ) (2 * y))
              (fun t => -(105423 / 100000 + 161364 / 100000 * t)) :=
            (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
          have hEqF : (fun t => rhoTri t - 105423 / 100000 - 161364 / 100000 * t) =
              rhoTri + (fun t => -(105423 / 100000 + 161364 / 100000 * t)) := by ext t; simp; ring
          rw [hEqF]; exact hrho.add hAff
        have hm_ge : min (rhoTri (23 / 100) - 105423 / 100000 - 161364 / 100000 * (23 / 100))
                         (rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y)) ≤
            rhoTri ψ₁ - 105423 / 100000 - 161364 / 100000 * ψ₁ := by
          have hden : 0 < 2 * y - 23 / 100 := by linarith
          set lam : ℝ := (ψ₁ - 23 / 100) / (2 * y - 23 / 100)
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
          have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
          have hpt : (1 - lam) * (23 / 100 : ℝ) + lam * (2 * y) = ψ₁ := by
            have : (1 - lam) * (23 / 100 : ℝ) + lam * (2 * y) = 23 / 100 + lam * (2 * y - 23 / 100) := by ring
            rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
          have hc := hConcM.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
          simp only [smul_eq_mul, hpt] at hc
          have h1 := mul_le_mul_of_nonneg_left
            (min_le_left (rhoTri (23 / 100) - 105423 / 100000 - 161364 / 100000 * (23 / 100))
                         (rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y)))
            (show 0 ≤ 1 - lam by linarith)
          have h2 := mul_le_mul_of_nonneg_left
            (min_le_right (rhoTri (23 / 100) - 105423 / 100000 - 161364 / 100000 * (23 / 100))
                          (rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y))) hlam0
          linarith
        have hm23 := sigma_base_hm23
        have hm2y := sigma_base_hm2y (by linarith : 23 / 200 < y) hy_hi
        dsimp only [β] at hEqG
        rcases min_cases (rhoTri (23 / 100) - 105423 / 100000 - 161364 / 100000 * (23 / 100))
                         (rhoTri (2 * y) - 105423 / 100000 - 161364 / 100000 * (2 * y)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hm_ge; linarith
        · rw [hmin] at hm_ge; linarith
    · push Not at h2ge132
      exact sigma_base_nonextreme_lt132 h10 h12 hSumLe hSumGt h2ge132 hθ0 hθ1 hu1525

/-! ### Step 2(2): Case-II Linear Surplus (`σ_t ≥ 0.55 ψ_t` on `(0, π/3]`, `> 0.3378` on `(π/3, π/2]`) -/

lemma caseII_linear_surplus_pi3 {ψ : ℝ} (h0 : 0 < ψ) (hpi3 : ψ ≤ Real.pi / 3) :
    (55 / 100 : ℝ) * ψ ≤ rhoTri ψ - 1 + ψ - Fmaster ψ := by
  have hConcRho : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi / 3 → ConcaveOn ℝ (Set.Icc a b) rhoTri := by
    intro a b ha0 hab hbpi3
    have hEq : rhoTri = fun t => 2 * Real.sin (t + Real.pi / 6) := by ext t; exact rhoTri_eq_two_sin t
    rw [hEq]
    have hs : ConcaveOn ℝ (Set.Icc a b) (fun t => Real.sin (t + Real.pi / 6)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have h := sin_concaveOn_Icc.2 (x := x + Real.pi / 6) (y := y + Real.pi / 6)
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hbpi3, Real.pi_pos]⟩
        ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, hbpi3, Real.pi_pos]⟩ hp hq hpq
      simp only [smul_eq_mul] at h ⊢
      have hArg : p * (x + Real.pi / 6) + q * (y + Real.pi / 6) = (p * x + q * y) + Real.pi / 6 := by
        linear_combination (Real.pi / 6) * hpq
      rw [hArg] at h; exact h
    exact hs.smul (by norm_num)
  by_cases h1 : ψ ≤ 1 / 4
  · have hF := Fmaster_le_two_mul (le_of_lt h0)
    -- Concave `rhoTri t - 1 - 1.55 t` on `[0, 1/4]`: `0` at `0`, `> 0` at `1/4`!
    have hEnd0 : (0 : ℝ) ≤ rhoTri 0 - 1 - (155 / 100 : ℝ) * 0 := by unfold rhoTri; simp
    have hEnd1 : (0 : ℝ) ≤ rhoTri (1 / 4) - 1 - (155 / 100 : ℝ) * (1 / 4) := by
      unfold rhoTri
      have hc := cos_ge_deg6 (x := (1 / 4 : ℝ)) (by norm_num); norm_num at hc
      have hs := sin_ge_deg7 (x := (1 / 4 : ℝ)) (by norm_num); norm_num at hs
      nlinarith [sqrt3_gt]
    have hConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 4)) (fun t => rhoTri t - 1 - (155 / 100 : ℝ) * t) := by
      have hA : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 4)) (fun t => -(1 + (155 / 100 : ℝ) * t)) :=
        (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
      have hEqF : (fun t => rhoTri t - 1 - (155 / 100 : ℝ) * t) =
          rhoTri + (fun t => -(1 + (155 / 100 : ℝ) * t)) := by ext t; simp; ring
      rw [hEqF]
      exact (hConcRho 0 (1 / 4) le_rfl (by norm_num) (by linarith [pi_gt_31415926])).add hA
    have hc := hConc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by linarith : 0 ≤ 1 - 4 * ψ) (by linarith : 0 ≤ 4 * ψ) (by ring)
    simp only [smul_eq_mul, show (1 - 4 * ψ) * 0 + 4 * ψ * (1 / 4 : ℝ) = ψ by ring] at hc
    nlinarith
  · push Not at h1
    by_cases h2 : ψ ≤ 9 / 20
    · have hF := Fmaster_le_L031 (le_of_lt h0)
      -- Concave `rhoTri t - 1.05423 - 1.21364 t` on `[1/4, 9/20]`:
      have hEnd1 : (0 : ℝ) ≤ rhoTri (1 / 4) - 105423 / 100000 - (121364 / 100000 : ℝ) * (1 / 4) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (1 / 4 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (1 / 4 : ℝ)) (by norm_num); norm_num at hs
        nlinarith [sqrt3_gt]
      have hEnd2 : (0 : ℝ) ≤ rhoTri (9 / 20) - 105423 / 100000 - (121364 / 100000 : ℝ) * (9 / 20) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hs
        nlinarith [sqrt3_gt]
      have hConc : ConcaveOn ℝ (Set.Icc (1 / 4 : ℝ) (9 / 20))
          (fun t => rhoTri t - 105423 / 100000 - (121364 / 100000 : ℝ) * t) := by
        have hA : ConcaveOn ℝ (Set.Icc (1 / 4 : ℝ) (9 / 20))
            (fun t => -(105423 / 100000 + (121364 / 100000 : ℝ) * t)) :=
          (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
        have hEqF : (fun t => rhoTri t - 105423 / 100000 - (121364 / 100000 : ℝ) * t) =
            rhoTri + (fun t => -(105423 / 100000 + (121364 / 100000 : ℝ) * t)) := by ext t; simp; ring
        rw [hEqF]
        exact (hConcRho (1 / 4) (9 / 20) (by norm_num) (by norm_num) (by linarith [pi_gt_31415926])).add hA
      set lam : ℝ := (ψ - 1 / 4) / (9 / 20 - 1 / 4)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by norm_num)
      have hlam1 : lam ≤ 1 := (div_le_one (by norm_num)).2 (by linarith)
      have hpt : (1 - lam) * (1 / 4 : ℝ) + lam * (9 / 20 : ℝ) = ψ := by dsimp only [lam]; ring
      have hc := hConc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
        (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
      simp only [smul_eq_mul, hpt] at hc
      have h1m : 0 ≤ 1 - lam := by linarith
      nlinarith
    · push Not at h2
      have hF := Fmaster_le_bSuper_add (le_of_lt h0)
      -- Concave `rhoTri t - 1 - bSuper - 0.55 t` on `[9/20, π/3]`:
      have hEnd1 : (0 : ℝ) ≤ rhoTri (9 / 20) - 1 - bSuper - (55 / 100 : ℝ) * (9 / 20) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (9 / 20 : ℝ)) (by norm_num); norm_num at hs
        nlinarith [sqrt3_gt, bSuper_bounds.2]
      have hEnd2 : (0 : ℝ) ≤ rhoTri (Real.pi / 3) - 1 - bSuper - (55 / 100 : ℝ) * (Real.pi / 3) := by
        rw [rhoTri_eq_two_sin, show Real.pi / 3 + Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
        linarith [bSuper_bounds.2, pi_lt_31415927]
      have hConc : ConcaveOn ℝ (Set.Icc (9 / 20 : ℝ) (Real.pi / 3))
          (fun t => rhoTri t - 1 - bSuper - (55 / 100 : ℝ) * t) := by
        have hA : ConcaveOn ℝ (Set.Icc (9 / 20 : ℝ) (Real.pi / 3))
            (fun t => -(1 + bSuper + (55 / 100 : ℝ) * t)) :=
          (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
        have hEqF : (fun t => rhoTri t - 1 - bSuper - (55 / 100 : ℝ) * t) =
            rhoTri + (fun t => -(1 + bSuper + (55 / 100 : ℝ) * t)) := by ext t; simp; ring
        rw [hEqF]
        exact (hConcRho (9 / 20) (Real.pi / 3) (by norm_num) (by linarith [pi_gt_31415926]) le_rfl).add hA
      have hden : 0 < Real.pi / 3 - 9 / 20 := by linarith [pi_gt_31415926]
      set lam : ℝ := (ψ - 9 / 20) / (Real.pi / 3 - 9 / 20)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
      have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
      have hpt : (1 - lam) * (9 / 20 : ℝ) + lam * (Real.pi / 3) = ψ := by
        have : (1 - lam) * (9 / 20 : ℝ) + lam * (Real.pi / 3) = 9 / 20 + lam * (Real.pi / 3 - 9 / 20) := by ring
        rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
      have hc := hConc.2 ⟨le_rfl, by linarith [pi_gt_31415926]⟩ ⟨by linarith [pi_gt_31415926], le_rfl⟩
        (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
      simp only [smul_eq_mul, hpt] at hc
      have h1m : 0 ≤ 1 - lam := by linarith
      nlinarith

lemma caseII_large_surplus_pi3_pi2 {ψ : ℝ} (hlo : Real.pi / 3 ≤ ψ) (hhi : ψ ≤ Real.pi / 2) :
    (337 / 1000 : ℝ) < rhoTri ψ - 1 + ψ - Fmaster ψ := by
  have hF : Fmaster ψ = bSuper + ψ := Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2, pi_gt_31415926])
  have hrho : Real.sqrt 3 ≤ rhoTri ψ := by
    rw [rhoTri_eq_two_sin]
    have hsin : Real.sqrt 3 / 2 ≤ Real.sin (ψ + Real.pi / 6) := by
      rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    linarith
  linarith [sqrt3_gt, bSuper_bounds.2]

/-! ### Step 2(3): Small-Cherry Quadratic Surplus on `(0, 0.50]` (Eq. C.3) -/

/-- Direct 10-line product-to-sum bound: `betaZero ψ ≤ (2 / √3) ψ²` on `(0, 0.235]`. -/
lemma betaZero_le_two_div_sqrt3_sq {ψ : ℝ} (h0 : 0 < ψ) (hhi : ψ ≤ 235 / 1000) :
    betaZero ψ ≤ (2 / Real.sqrt 3) * ψ ^ 2 := by
  unfold betaZero thetaZero
  set t : ℝ := (4 / Real.sqrt 3) * ψ ^ 2
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3lo := sqrt3_gt
  have h3hi := sqrt3_lt
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := by positivity
  have ht_le : t ≤ (55 / 100 : ℝ) * ψ := by
    dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ h3pos]; nlinarith
  have h2xt : 0 < 2 * ψ - t := by linarith
  -- Suffices to show `arcsin(1 / (2 r)) ≤ π/6 - ψ + t`, i.e., `1 ≤ 2 r sin(π/6 - ψ + t)`!
  have hArg0 : -(Real.pi / 2) ≤ Real.pi / 6 - ψ + t := by linarith [pi_gt_31415926]
  have hArg1 : Real.pi / 6 - ψ + t ≤ Real.pi / 2 := by linarith [pi_gt_31415926]
  suffices hSin : 1 / (2 * rhoTri ψ) ≤ Real.sin (Real.pi / 6 - ψ + t) by
    have hAs := Real.arcsin_le_arcsin hSin
    rw [Real.arcsin_sin hArg0 hArg1] at hAs
    dsimp only [t] at hAs
    have : (4 / Real.sqrt 3) * ψ ^ 2 = 2 * ((2 / Real.sqrt 3) * ψ ^ 2) := by ring
    linarith
  have hrho : 1 < rhoTri ψ := rhoTri_gt_one h0 (by linarith [pi_gt_31415926])
  rw [div_le_iff₀ (by linarith)]
  -- `2 * rhoTri ψ * sin(π/6 - ψ + t) = 4 sin(ψ + π/6) sin(π/6 - ψ + t) = 2 (cos(2ψ - t) - cos(π/3 + t))`:
  have hProd : 2 * rhoTri ψ * Real.sin (Real.pi / 6 - ψ + t) =
      2 * (Real.cos (2 * ψ - t) - Real.cos (Real.pi / 3 + t)) := by
    rw [rhoTri_eq_two_sin]
    have h1 := Real.cos_sub (ψ + Real.pi / 6) (Real.pi / 6 - ψ + t)
    have h2 := Real.cos_add (ψ + Real.pi / 6) (Real.pi / 6 - ψ + t)
    have hA : (ψ + Real.pi / 6) - (Real.pi / 6 - ψ + t) = 2 * ψ - t := by ring
    have hB : (ψ + Real.pi / 6) + (Real.pi / 6 - ψ + t) = Real.pi / 3 + t := by ring
    rw [hA] at h1; rw [hB] at h2; linarith
  rw [mul_comm, hProd]
  have hc1 : 1 - (2 * ψ - t) ^ 2 / 2 ≤ Real.cos (2 * ψ - t) := cos_ge_deg2 (le_of_lt h2xt)
  have hc2 : Real.cos (Real.pi / 3 + t) ≤ 1 / 2 - (Real.sqrt 3 / 2) * (t - t ^ 3 / 6) := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have := Real.cos_le_one t
    have := sin_ge_deg3 (le_of_lt ht0)
    nlinarith
  have hSqrt3t : (Real.sqrt 3 / 2) * t = 2 * ψ ^ 2 := by
    dsimp only [t]; field_simp [ne_of_gt h3pos]; nlinarith
  -- `2 * (cos(2ψ - t) - cos(π/3 + t)) - 1 ≥ 2 * (2 ψ t - t² / 2 - (√3 / 12) t³) > 0`!
  have hRem : 0 < 2 * ψ * t - t ^ 2 / 2 - (Real.sqrt 3 / 12) * t ^ 3 := by
    have ht_lt : t ≤ 13 / 100 := by nlinarith
    have hfac : 0 < 2 * ψ - t / 2 - (Real.sqrt 3 / 12) * t ^ 2 := by
      have ht2 : t ^ 2 ≤ (13 / 100 : ℝ) * t := by nlinarith
      have h3t2 : (Real.sqrt 3 / 12) * t ^ 2 ≤ (2 / 10 : ℝ) * (13 / 100 : ℝ) * t := by
        have h1 : Real.sqrt 3 / 12 ≤ 2 / 10 := by linarith
        nlinarith [sq_nonneg t]
      linarith
    have hEq : 2 * ψ * t - t ^ 2 / 2 - (Real.sqrt 3 / 12) * t ^ 3 =
        t * (2 * ψ - t / 2 - (Real.sqrt 3 / 12) * t ^ 2) := by ring
    rw [hEq]; exact mul_pos ht0 hfac
  nlinarith

/-- On `(0, 0.235]`, `(7 / 12) ψ³ < melzakB ψ - g1Func ψ` (since `(B - g1)''(x) > (7 / 2) x`). -/
lemma melzakB_sub_g1_gt_cubic {ψ : ℝ} (h0 : 0 < ψ) (hhi : ψ ≤ 235 / 1000) :
    (583 / 1000 : ℝ) * ψ ^ 3 < melzakB ψ - g1Func ψ := by
  have hpi := pi_gt_31415926
  -- Show `h(x) := melzakB x - g1Func x - (7 / 12) x³` has `h''(x) > 0` on `(0, 0.235]`:
  have hDeriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) (235 / 1000 : ℝ),
      0 < (-(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) -
          (4 * Real.sin x * (1 - 4 * Real.cos x)) - (7 / 2 : ℝ) * x := by
    intro x hx
    have hrho_ge := rhoTri_ge_one (le_of_lt hx.1) (by linarith [hx.2])
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hcos_gt : (972 / 1000 : ℝ) < Real.cos x := by
      have hc := cos_ge_deg2 (le_of_lt hx.1)
      have hx2 : x ^ 2 ≤ (235 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) 2
      linarith
    have hsin_ge : (99 / 100 : ℝ) * x ≤ Real.sin x := by
      have hs := sin_ge_deg3 (le_of_lt hx.1)
      have hx2 : x ^ 2 ≤ (235 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) 2
      have hx3 : x ^ 3 ≤ (235 / 1000 : ℝ) ^ 2 * x := by
        rw [show x ^ 3 = x ^ 2 * x by ring]
        exact mul_le_mul_of_nonneg_right hx2 (le_of_lt hx.1)
      linarith
    have hsq3 : Real.sqrt 3 * rhoTri x ≤ Real.sqrt (4 * rhoTri x ^ 2 - 1) := by
      have h1 : (Real.sqrt 3 * rhoTri x) ^ 2 ≤ 4 * rhoTri x ^ 2 - 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
      calc Real.sqrt 3 * rhoTri x = Real.sqrt ((Real.sqrt 3 * rhoTri x) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (4 * rhoTri x ^ 2 - 1) := Real.sqrt_le_sqrt h1
    have hrho_sub : rhoTri x - 1 ≤ Real.sqrt 3 * Real.sin x := by
      unfold rhoTri; linarith [Real.cos_le_one x]
    have hPoly : (rhoTri x + 1) * (rhoTri x ^ 2 + 1) ≤ 4 * rhoTri x ^ 3 := by
      have h1 : 0 ≤ (rhoTri x - 1) * (3 * rhoTri x ^ 2 + 2 * rhoTri x + 1) := by nlinarith
      nlinarith
    have hB2_le : 2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) ≤ 8 * Real.sin x := by
      have hden_pos : 0 < rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1) := by
        have : 0 < 4 * rhoTri x ^ 2 - 1 := by nlinarith
        positivity
      rw [div_le_iff₀ hden_pos]
      have hFact : rhoTri x ^ 4 - 1 = (rhoTri x - 1) * ((rhoTri x + 1) * (rhoTri x ^ 2 + 1)) := by ring
      rw [hFact]
      have hStep1 : 2 * ((rhoTri x - 1) * ((rhoTri x + 1) * (rhoTri x ^ 2 + 1))) ≤
          2 * ((Real.sqrt 3 * Real.sin x) * (4 * rhoTri x ^ 3)) := by
        have h1 := mul_le_mul hrho_sub hPoly (by nlinarith) (by positivity); linarith
      have hStep2 : 8 * Real.sin x * (rhoTri x ^ 2 * (Real.sqrt 3 * rhoTri x)) ≤
          8 * Real.sin x * (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq3 (sq_nonneg _)) (by positivity)
      linarith
    have hNegDiv : -(2 * (rhoTri x ^ 4 - 1)) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1)) =
        -(2 * (rhoTri x ^ 4 - 1) / (rhoTri x ^ 2 * Real.sqrt (4 * rhoTri x ^ 2 - 1))) := neg_div _ _
    rw [hNegDiv]; nlinarith
  have hD1_mono : StrictMonoOn (fun x => melzakBDeriv x - g1Deriv x - (7 / 4 : ℝ) * x ^ 2)
      (Set.Icc 0 (235 / 1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have h1 := (melzakBDeriv_hasDerivAt hx.1 (by linarith [hx.2, hpi])).fun_sub (g1Deriv_hasDerivAt x)
      have h2 : HasDerivAt (fun t => (7 / 4 : ℝ) * t ^ 2) ((7 / 2 : ℝ) * x) x := by
        convert ((hasDerivAt_id' x).pow 2).const_mul (7 / 4 : ℝ) using 1; ring
      exact (h1.fun_sub h2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := (melzakBDeriv_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2, hpi])).fun_sub (g1Deriv_hasDerivAt x)
      have h2 : HasDerivAt (fun t => (7 / 4 : ℝ) * t ^ 2) ((7 / 2 : ℝ) * x) x := by
        convert ((hasDerivAt_id' x).pow 2).const_mul (7 / 4 : ℝ) using 1; ring
      rw [(h1.fun_sub h2).deriv]
      exact hDeriv2 x hx
  have hD0_mono : StrictMonoOn (fun x => melzakB x - g1Func x - (7 / 12 : ℝ) * x ^ 3)
      (Set.Icc 0 (235 / 1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have h1 := (melzakB_hasDerivAt hx.1 (by linarith [hx.2, hpi])).fun_sub (g1Func_hasDerivAt x)
      have h2 : HasDerivAt (fun t => (7 / 12 : ℝ) * t ^ 3) ((7 / 4 : ℝ) * x ^ 2) x := by
        convert ((hasDerivAt_id' x).pow 3).const_mul (7 / 12 : ℝ) using 1; ring
      exact (h1.fun_sub h2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := (melzakB_hasDerivAt (le_of_lt hx.1) (by linarith [hx.2, hpi])).fun_sub (g1Func_hasDerivAt x)
      have h2 : HasDerivAt (fun t => (7 / 12 : ℝ) * t ^ 3) ((7 / 4 : ℝ) * x ^ 2) x := by
        convert ((hasDerivAt_id' x).pow 3).const_mul (7 / 12 : ℝ) using 1; ring
      rw [(h1.fun_sub h2).deriv]
      have h0' := hD1_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
      have hAt0 : melzakBDeriv 0 - g1Deriv 0 - (7 / 4 : ℝ) * 0 ^ 2 = 0 := by
        rw [melzakBDeriv_zero]; unfold g1Deriv; simp
      linarith
  have hFin := hD0_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h0, hhi⟩ h0
  have hAt0 : melzakB 0 - g1Func 0 - (7 / 12 : ℝ) * 0 ^ 3 = 0 := by
    rw [melzakB_zero]; unfold g1Func; simp
  have hψ3 : 0 < ψ ^ 3 := pow_pos h0 3
  nlinarith

/-- On `(0, 0.50]`, `0.375 * betaZero(ψ)² / ψ < melzakB ψ - Fmaster ψ`. -/
lemma melzakB_sub_Fmaster_gt_375_beta0 {ψ : ℝ} (h0 : 0 < ψ) (hhi : ψ ≤ 1 / 2) :
    (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ < melzakB ψ - Fmaster ψ := by
  by_cases h235 : ψ ≤ 235 / 1000
  · rw [Fmaster_eq_g1_on_0235 (le_of_lt h0) h235]
    have hb := betaZero_le_two_div_sqrt3_sq h0 h235
    have hb0 : 0 ≤ betaZero ψ := by
      have h1 := betaZero_monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_of_lt h0, by linarith [pi_gt_31415926]⟩ (le_of_lt h0)
      have hz : betaZero 0 = 0 := by
        unfold betaZero thetaZero rhoTri
        simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one]
        have : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        rw [this]; ring
      linarith
    have hsq : betaZero ψ ^ 2 ≤ ((2 / Real.sqrt 3) * ψ ^ 2) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hStep : (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ ≤ (1 / 2 : ℝ) * ψ ^ 3 := by
      rw [div_le_iff₀ h0]
      have hR : ((2 / Real.sqrt 3) * ψ ^ 2) ^ 2 = (4 / 3 : ℝ) * ψ ^ 4 := by
        rw [mul_pow, div_pow, h3]; ring
      rw [hR] at hsq; nlinarith
    have hCub := melzakB_sub_g1_gt_cubic h0 h235
    have hψ3 : 0 < ψ ^ 3 := pow_pos h0 3
    linarith
  · -- On `[0.235, 0.50]`: use concave `B - L031 ≤ B - Fmaster` on 3 subintervals `[0.235, 0.305], [0.305, 0.40], [0.40, 0.50]`!
    push Not at h235
    have hFL := Fmaster_le_L031 (le_of_lt h0)
    -- Knot lower bounds on `B(x) - (0.05423 + 1.66364 x)`:
    have hBL_knot : ∀ x rLo sLo aLo v : ℝ, (235 / 1000 : ℝ) ≤ x → x ≤ 1 / 2 →
        1 ≤ rLo → rLo ≤ rhoTri x →
        sLo ≤ Real.sqrt (rLo ^ 2 - 1 / 4) →
        aLo ≤ Real.arcsin (1 / (2 * rLo)) →
        v < sLo - Real.sqrt 3 / 2 + x / 2 - Real.pi / 12 + (1 / 2) * aLo - (5423 / 100000 + 166364 / 100000 * x) →
        v < melzakB x - (5423 / 100000 + 166364 / 100000 * x) := by
      intro x rLo sLo aLo v _ _ hr1 hr hs ha hv
      have hB := melzakB_ge_of_rho_ge hr1 hr
      linarith
    have hBL_235 : (121 / 10000 : ℝ) < melzakB (47 / 200) - (5423 / 100000 + 166364 / 100000 * (47 / 200)) := by
      have hrho : (13758 / 10000 : ℝ) ≤ rhoTri (47 / 200) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (47 / 200 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (47 / 200 : ℝ)) (by norm_num); norm_num at hs
        have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
        linarith
      have hsq : (12817 / 10000 : ℝ) ≤ Real.sqrt ((13758 / 10000 : ℝ) ^ 2 - 1 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have ha : (3719 / 10000 : ℝ) ≤ Real.arcsin (1 / (2 * (13758 / 10000 : ℝ))) := by
        have h1 : Real.sin (3719 / 10000) ≤ 1 / (2 * (13758 / 10000 : ℝ)) := by
          have hs := sin_le_deg5 (x := (3719 / 10000 : ℝ)) (by norm_num); norm_num at hs; linarith
        have h2 : (3719 / 10000 : ℝ) = Real.arcsin (Real.sin (3719 / 10000)) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
        rw [h2]; exact Real.arcsin_le_arcsin h1
      exact hBL_knot (47 / 200) (13758 / 10000) (12817 / 10000) (3719 / 10000) (121 / 10000)
        (by norm_num) (by norm_num) (by norm_num) hrho hsq ha (by linarith [sqrt3_lt, pi_lt_31415927])
    have hBL_305 : (224 / 10000 : ℝ) < melzakB (61 / 200) - (5423 / 100000 + 166364 / 100000 * (61 / 200)) := by
      have hrho : (14739 / 10000 : ℝ) ≤ rhoTri (61 / 200) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (61 / 200 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (61 / 200 : ℝ)) (by norm_num); norm_num at hs
        have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
        linarith
      have hsq : (13864 / 10000 : ℝ) ≤ Real.sqrt ((14739 / 10000 : ℝ) ^ 2 - 1 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have ha : (3460 / 10000 : ℝ) ≤ Real.arcsin (1 / (2 * (14739 / 10000 : ℝ))) := by
        have h1 : Real.sin (346 / 1000) ≤ 1 / (2 * (14739 / 10000 : ℝ)) := by
          have hs := sin_le_deg5 (x := (173 / 500 : ℝ)) (by norm_num); norm_num at hs
          rw [show (346 / 1000 : ℝ) = 173 / 500 by norm_num]; linarith
        have h2 : (3460 / 10000 : ℝ) = Real.arcsin (Real.sin (346 / 1000)) := by
          rw [show (3460 / 10000 : ℝ) = 346 / 1000 by norm_num]
          exact (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
        rw [h2]; exact Real.arcsin_le_arcsin h1
      exact hBL_knot (61 / 200) (14739 / 10000) (13864 / 10000) (3460 / 10000) (224 / 10000)
        (by norm_num) (by norm_num) (by norm_num) hrho hsq ha (by linarith [sqrt3_lt, pi_lt_31415927])
    have hBL_40 : (268 / 10000 : ℝ) < melzakB (2 / 5) - (5423 / 100000 + 166364 / 100000 * (2 / 5)) := by
      have hrho : (15955 / 10000 : ℝ) ≤ rhoTri (2 / 5) := by
        unfold rhoTri
        have hc := cos_ge_deg6 (x := (2 / 5 : ℝ)) (by norm_num); norm_num at hc
        have hs := sin_ge_deg7 (x := (2 / 5 : ℝ)) (by norm_num); norm_num at hs
        have hmul := mul_le_mul (le_of_lt sqrt3_gt) hs (by norm_num) (Real.sqrt_nonneg 3)
        linarith
      have hsq : (15151 / 10000 : ℝ) ≤ Real.sqrt ((15955 / 10000 : ℝ) ^ 2 - 1 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have ha : (3185 / 10000 : ℝ) ≤ Real.arcsin (1 / (2 * (15955 / 10000 : ℝ))) := by
        have h1 : Real.sin (637 / 2000) ≤ 1 / (2 * (15955 / 10000 : ℝ)) := by
          have hs := sin_le_deg5 (x := (637 / 2000 : ℝ)) (by norm_num); norm_num at hs; linarith
        have h2 : (3185 / 10000 : ℝ) = Real.arcsin (Real.sin (637 / 2000)) := by
          rw [show (3185 / 10000 : ℝ) = 637 / 2000 by norm_num]
          exact (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
        rw [h2]; exact Real.arcsin_le_arcsin h1
      exact hBL_knot (2 / 5) (15955 / 10000) (15151 / 10000) (3185 / 10000) (268 / 10000)
        (by norm_num) (by norm_num) (by norm_num) hrho hsq ha (by linarith [sqrt3_lt, pi_lt_31415927])
    have hBL_50 : (1780 / 100000 : ℝ) < melzakB (1 / 2) - (5423 / 100000 + 166364 / 100000 * (1 / 2)) := by
      have hsq : (163314 / 100000 : ℝ) ≤ Real.sqrt ((170797 / 100000 : ℝ) ^ 2 - 1 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have ha : (29709 / 100000 : ℝ) ≤ Real.arcsin (1 / (2 * (170797 / 100000 : ℝ))) := by
        have h1 : Real.sin (29709 / 100000) ≤ 1 / (2 * (170797 / 100000 : ℝ)) := by
          have hs := sin_le_deg5 (x := (29709 / 100000 : ℝ)) (by norm_num); norm_num at hs; linarith
        have h2 : (29709 / 100000 : ℝ) = Real.arcsin (Real.sin (29709 / 100000)) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [pi_gt_31415926])).symm
        rw [h2]; exact Real.arcsin_le_arcsin h1
      exact hBL_knot (1 / 2) (170797 / 100000) (163314 / 100000) (29709 / 100000) (1780 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (le_of_lt rhoTri_050_gt) hsq ha
        (by linarith [sqrt3_lt, pi_lt_31415927])
    -- Concavity of `B - L031` on `[0, π/2]`:
    have hConcBL : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2))
        (fun t => melzakB t - (5423 / 100000 + 166364 / 100000 * t)) := by
      have hA : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2))
          (fun t => -(5423 / 100000 + 166364 / 100000 * t)) :=
        (convexOn_const _ (convex_Icc _ _) |>.add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))).neg
      have hEqF : (fun t => melzakB t - (5423 / 100000 + 166364 / 100000 * t)) =
          melzakB + (fun t => -(5423 / 100000 + 166364 / 100000 * t)) := by ext t; simp [sub_eq_add_neg]
      rw [hEqF]; exact melzakB_concaveOn.add hA
    have hSeg : ∀ {a b v : ℝ}, 0 ≤ a → a < b → b ≤ Real.pi / 2 → a ≤ ψ → ψ ≤ b →
        v < melzakB a - (5423 / 100000 + 166364 / 100000 * a) →
        v < melzakB b - (5423 / 100000 + 166364 / 100000 * b) →
        v < melzakB ψ - (5423 / 100000 + 166364 / 100000 * ψ) := by
      intro a b v ha0 hab hbpi haψ hψb hva hvb
      set lam : ℝ := (ψ - a) / (b - a)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hpt : (1 - lam) * a + lam * b = ψ := by
        have : (1 - lam) * a + lam * b = a + lam * (b - a) := by ring
        rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (by linarith)]; ring
      have hc := hConcBL.2 ⟨ha0, by linarith⟩ ⟨by linarith, hbpi⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
      simp only [smul_eq_mul, hpt] at hc
      exact convex_comb_lt hlam0 hlam1 hva hvb hc
    have hb0_nn : 0 ≤ betaZero ψ := by
      have h1 := betaZero_monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_of_lt h0, by linarith [pi_gt_31415926]⟩ (le_of_lt h0)
      have hz : betaZero 0 = 0 := by
        unfold betaZero thetaZero rhoTri; simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one]
        have : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        rw [this]; ring
      linarith
    by_cases h305 : ψ ≤ 61 / 200
    · have hBL := hSeg (a := 47 / 200) (b := 61 / 200) (v := 121 / 10000) (by norm_num) (by norm_num)
        (by linarith [pi_gt_31415926]) (by linarith) h305 hBL_235 (by linarith)
      have hb := lt_of_le_of_lt (betaZero_monotoneOn ⟨by linarith, by linarith [pi_gt_31415926]⟩
        ⟨by norm_num, by linarith [pi_gt_31415926]⟩ h305) betaZero_0305_lt
      have hsq : betaZero ψ ^ 2 ≤ (638 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hb0_nn (le_of_lt hb) 2
      have hdiv : (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ ≤ (375 / 1000 : ℝ) * (638 / 10000 : ℝ) ^ 2 / (47 / 200) :=
        div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by linarith)
      linarith
    · push Not at h305
      by_cases h40 : ψ ≤ 2 / 5
      · have hBL := hSeg (a := 61 / 200) (b := 2 / 5) (v := 224 / 10000) (by norm_num) (by norm_num)
          (by linarith [pi_gt_31415926]) (le_of_lt h305) h40 hBL_305 (by linarith)
        have hb := lt_of_le_of_lt (betaZero_monotoneOn ⟨by linarith, by linarith [pi_gt_31415926]⟩
          ⟨by norm_num, by linarith [pi_gt_31415926]⟩ h40) betaZero_040_lt
        have hsq : betaZero ψ ^ 2 ≤ (977 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hb0_nn (le_of_lt hb) 2
        have hdiv : (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ ≤ (375 / 1000 : ℝ) * (977 / 10000 : ℝ) ^ 2 / (61 / 200) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (le_of_lt h305)
        linarith
      · push Not at h40
        have hBL := hSeg (a := 2 / 5) (b := 1 / 2) (v := 1780 / 100000) (by norm_num) (by norm_num)
          (by linarith [pi_gt_31415926]) (le_of_lt h40) hhi (by linarith) hBL_50
        have hb := lt_of_le_of_lt (betaZero_monotoneOn ⟨by linarith, by linarith [pi_gt_31415926]⟩
          ⟨by norm_num, by linarith [pi_gt_31415926]⟩ hhi) betaZero_050_lt
        have hsq : betaZero ψ ^ 2 ≤ (1368 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hb0_nn (le_of_lt hb) 2
        have hdiv : (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ ≤ (375 / 1000 : ℝ) * (1368 / 10000 : ℝ) ^ 2 / (2 / 5) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (le_of_lt h40)
        linarith

/-- **Step 2(3) Small-Cherry Quadratic Surplus (Eq. C.3):**
    for all `ψ ∈ (0, 0.50]` and `θ ∈ (-ψ, ψ)` (`β = (ψ - θ) / 2`),
    `0.25 * β² / ψ ≤ melzakG ψ θ - Fmaster ψ`. -/
lemma small_cherry_quad {ψ θ : ℝ} (h0 : 0 < ψ) (hhi : ψ ≤ 1 / 2)
    (hθ1 : -ψ < θ) (hθ2 : θ < ψ) :
    (1 / 4 : ℝ) * ((ψ - θ) / 2) ^ 2 / ψ ≤ melzakG ψ θ - Fmaster ψ := by
  have hpi2 : ψ ≤ Real.pi / 2 := by linarith [pi_gt_31415926]
  have hθMem := thetaZero_mem h0 hpi2
  have hB375 := melzakB_sub_Fmaster_gt_375_beta0 h0 hhi
  set q : ℝ → ℝ := fun u => melzakG ψ u - Fmaster ψ - (1 / 4 : ℝ) * ((ψ - u) / 2) ^ 2 / ψ
  suffices hq : 0 ≤ q θ by dsimp only [q] at hq; linarith
  by_cases hR : thetaZero ψ ≤ θ
  · -- On `[ϑ₀, ψ]`: `melzakG ψ θ ≥ melzakB ψ` and `(ψ - θ) / 2 ≤ betaZero ψ`!
    have hB := melzakB_le_melzakG h0 hpi2 (le_of_lt hθ1) (le_of_lt hθ2)
    have hβle : (ψ - θ) / 2 ≤ betaZero ψ := by unfold betaZero; linarith
    have hβnn : 0 ≤ (ψ - θ) / 2 := by linarith
    have hsq : ((ψ - θ) / 2) ^ 2 ≤ betaZero ψ ^ 2 := pow_le_pow_left₀ hβnn hβle 2
    have hdiv : (1 / 4 : ℝ) * ((ψ - θ) / 2) ^ 2 / ψ ≤ (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ := by
      apply div_le_div_of_nonneg_right _ (le_of_lt h0); nlinarith
    dsimp only [q]; linarith
  · push Not at hR
    -- First show `0 ≤ q u` for ALL `u ∈ [0, thetaZero ψ]` via `q''(u) ≥ 1 / (4 ψ)`!
    have hq0_pos : ∀ u ∈ Set.Icc (0 : ℝ) (thetaZero ψ), 0 ≤ q u := by
      intro u hu
      -- `q'(u) = melzakGDeriv ψ u + (ψ - u) / (8 ψ)`, `q''(u) = melzakGDeriv2 ψ u - 1 / (8 ψ) ≥ 1 / (4 ψ)`!
      -- Apply `taylor_quad_lower_left` to `r(x) := q x - q'(θ₀) * (x - θ₀)` (`r'(θ₀) = 0`, `r'' = q'' ≥ 1 / (4 ψ)`):
      set c₀ : ℝ := betaZero ψ / (4 * ψ)
      have hqDeriv : ∀ x ∈ Set.Icc (0 : ℝ) (thetaZero ψ),
          HasDerivAt q (melzakGDeriv ψ x + (ψ - x) / (8 * ψ)) x := by
        intro x _
        have h1 := (melzakG_hasDerivAt' h0 hpi2 (θ := x)).fun_sub (hasDerivAt_const x (Fmaster ψ))
        have h2 : HasDerivAt (fun t => (1 / 4 : ℝ) * ((ψ - t) / 2) ^ 2 / ψ) (-(ψ - x) / (8 * ψ)) x := by
          have hs : HasDerivAt (fun t => (ψ - t) / 2) (-1 / 2) x := by
            convert ((hasDerivAt_const x ψ).fun_sub (hasDerivAt_id' x)).div_const 2 using 1; ring
          have hp := ((hs.pow 2).const_mul (1 / 4 : ℝ)).div_const ψ
          convert hp using 1; field_simp [ne_of_gt h0]; ring
        convert h1.fun_sub h2 using 1; ring
      have hqDeriv2 : ∀ x ∈ Set.Icc (0 : ℝ) (thetaZero ψ),
          HasDerivAt (fun t => melzakGDeriv ψ t + (ψ - t) / (8 * ψ)) (melzakGDeriv2 ψ x - 1 / (8 * ψ)) x := by
        intro x _
        have h1 := melzakGDeriv_hasDerivAt h0 hpi2 (θ := x)
        have h2 : HasDerivAt (fun t => (ψ - t) / (8 * ψ)) (-1 / (8 * ψ)) x := by
          convert ((hasDerivAt_const x ψ).fun_sub (hasDerivAt_id' x)).div_const (8 * ψ) using 1; ring
        convert h1.fun_add h2 using 1; ring
      let rF : ℝ → ℝ := fun x => q x - c₀ * (x - thetaZero ψ)
      let rF' : ℝ → ℝ := fun x => melzakGDeriv ψ x + (ψ - x) / (8 * ψ) - c₀
      have hr0 : rF' (thetaZero ψ) = 0 := by
        dsimp only [rF', c₀]; rw [melzakGDeriv_at_thetaZero h0 hpi2]; unfold betaZero; ring
      have hrTay := taylor_quad_lower_left (f := rF) (f' := rF') (f'' := fun x => melzakGDeriv2 ψ x - 1 / (8 * ψ))
        (a := 0) (b := thetaZero ψ) (c := 1 / (4 * ψ)) (le_of_lt hθMem.1)
        (fun x hx => by
          have hL : HasDerivAt (fun t => c₀ * (t - thetaZero ψ)) c₀ x := by
            convert ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (thetaZero ψ))).const_mul c₀ using 1; ring
          exact (hqDeriv x hx).fun_sub hL)
        (fun x hx => by convert (hqDeriv2 x hx).fun_sub (hasDerivAt_const x c₀) using 1; ring)
        hr0
        (fun x hx => by
          have hDiffEq : 3 / (8 * ψ) - 1 / (8 * ψ) = 1 / (4 * ψ) := by field_simp [ne_of_gt h0]; ring
          linarith [melzakGDeriv2_gt_three_div_eight_psi h0 hpi2 hx.1 hx.2])
        u hu
      -- `q u ≥ q(θ₀) + c₀ * (u - θ₀) + (1 / (8 ψ)) * (θ₀ - u)² ≥ q(θ₀) - 2 ψ c₀² = B(ψ) - F(ψ) - 0.375 β₀² / ψ > 0`!
      have hAtT0 : q (thetaZero ψ) = melzakB ψ - Fmaster ψ - (1 / 4 : ℝ) * betaZero ψ ^ 2 / ψ := by
        dsimp only [q]; rw [melzakG_at_thetaZero h0 hpi2]; rfl
      have hQuadMin : 0 ≤ (1 / (4 * ψ) / 2) * (thetaZero ψ - u) ^ 2 - c₀ * (thetaZero ψ - u) +
          (1 / 8 : ℝ) * betaZero ψ ^ 2 / ψ := by
        have hEq : (1 / (4 * ψ) / 2) * (thetaZero ψ - u) ^ 2 - c₀ * (thetaZero ψ - u) +
            (1 / 8 : ℝ) * betaZero ψ ^ 2 / ψ =
            (1 / (8 * ψ)) * ((thetaZero ψ - u) - betaZero ψ) ^ 2 := by
          dsimp only [c₀]; field_simp [ne_of_gt h0]; ring
        rw [hEq]; positivity
      dsimp only [rF] at hrTay
      simp only [sub_self, mul_zero, sub_zero, hAtT0] at hrTay
      have h375Eq : (1 / 4 : ℝ) * betaZero ψ ^ 2 / ψ + (1 / 8 : ℝ) * betaZero ψ ^ 2 / ψ =
          (375 / 1000 : ℝ) * betaZero ψ ^ 2 / ψ := by ring
      linarith
    by_cases hθnn : 0 ≤ θ
    · exact hq0_pos θ ⟨hθnn, le_of_lt hR⟩
    · -- On `(-ψ, 0]`: `q` is DECREASING in `θ` (since `g'(θ) ≤ -1/2` for `θ ≤ 0`, while `(0.25 β² / ψ)' = -(ψ - θ)/(8 ψ) ∈ [-1/4, 0]`),
      -- so `q θ ≥ q 0 ≥ 0`!
      push Not at hθnn
      have hqAnti : AntitoneOn q (Set.Icc θ 0) := by
        have hd : ∀ x ∈ Set.Icc θ 0, HasDerivAt q (melzakGDeriv ψ x + (ψ - x) / (8 * ψ)) x := by
          intro x _
          have h1 := (melzakG_hasDerivAt' h0 hpi2 (θ := x)).fun_sub (hasDerivAt_const x (Fmaster ψ))
          have h2 : HasDerivAt (fun t => (1 / 4 : ℝ) * ((ψ - t) / 2) ^ 2 / ψ) (-(ψ - x) / (8 * ψ)) x := by
            have hs : HasDerivAt (fun t => (ψ - t) / 2) (-1 / 2) x := by
              convert ((hasDerivAt_const x ψ).fun_sub (hasDerivAt_id' x)).div_const 2 using 1; ring
            have hp := ((hs.pow 2).const_mul (1 / 4 : ℝ)).div_const ψ
            convert hp using 1; field_simp [ne_of_gt h0]; ring
          convert h1.fun_sub h2 using 1; ring
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
        · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxI := interior_subset hx
          rw [(hd x hxI).deriv]
          have hsin_np : Real.sin x ≤ 0 := by
            have h1 : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_mem_Icc ⟨by linarith [hxI.2], by linarith [hxI.1, hθ1, hpi2, Real.pi_pos]⟩
            rw [Real.sin_neg] at h1; linarith
          have hr : 1 < rhoTri ψ := rhoTri_gt_one h0 hpi2
          have hDpos : 0 < rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos x := by have := Real.cos_le_one x; nlinarith
          have hg_le : melzakGDeriv ψ x ≤ -1 / 2 := by
            unfold melzakGDeriv
            have h1 : rhoTri ψ * Real.sin x / Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos x) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hsin_np) (Real.sqrt_nonneg _)
            linarith
          have h2 : (ψ - x) / (8 * ψ) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by linarith)]; linarith [hxI.1, hθ1]
          linarith
      exact le_trans (hq0_pos 0 ⟨le_rfl, le_of_lt hθMem.1⟩) (hqAnti ⟨le_rfl, le_of_lt hθnn⟩ ⟨le_of_lt hθnn, le_rfl⟩ (le_of_lt hθnn))

/-! ### Step 3: Large-Cherry Bounds (`ψ ∈ (0.98, π/2]`) -/

/-- Case III with `ψ > 1.065`: `H(ψ) = melzakB ψ + 2 ψ - π - bSuper > 0.04388`. -/
lemma step3_caseIII_gt_1065 {ψ : ℝ} (hlo : 1065 / 1000 < ψ) (hhi : ψ ≤ Real.pi / 2) :
    (4388 / 100000 : ℝ) < melzakB ψ + 2 * ψ - Real.pi - bSuper := by
  -- On `[π/3, π/2]`, `H'(t) = melzakBDeriv t + 2 > 3 / 2` (since `melzakBDeriv t ≥ melzakBDeriv(π/2) = 1/2 - √(11)/(2√3) > -1/2`)!
  have hBd_pi2 : -(1 / 2 : ℝ) < melzakBDeriv (Real.pi / 2) := by
    unfold melzakBDeriv rhoTri
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, zero_add, add_zero]
    rw [Real.sq_sqrt (by norm_num)]
    have h11 : Real.sqrt (11 : ℝ) < 34 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3 : (173 / 100 : ℝ) < Real.sqrt 3 := by linarith [sqrt3_gt]
    have hdiv : Real.sqrt (4 * 3 - 1 : ℝ) / (2 * Real.sqrt 3) < 1 := by
      rw [div_lt_one (by positivity)]
      norm_num; linarith
    linarith
  have hMono : MonotoneOn (fun t => melzakB t + 2 * t - Real.pi - bSuper - (3 / 2 : ℝ) * t)
      (Set.Icc (Real.pi / 3) (Real.pi / 2)) := by
    have hd : ∀ t ∈ Set.Icc (Real.pi / 3) (Real.pi / 2),
        HasDerivAt (fun x => melzakB x + 2 * x - Real.pi - bSuper - (3 / 2 : ℝ) * x)
          (melzakBDeriv t + 1 / 2) t := by
      intro t ht
      have h1 := (melzakB_hasDerivAt (by linarith [ht.1, Real.pi_pos]) ht.2).fun_add ((hasDerivAt_id' t).const_mul 2)
      have h2 := ((h1.fun_sub (hasDerivAt_const t Real.pi)).fun_sub (hasDerivAt_const t bSuper)).fun_sub ((hasDerivAt_id' t).const_mul (3 / 2 : ℝ))
      convert h2 using 1; ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hd t htI).deriv]
      have hB := melzakBDeriv_ge_of_le (by linarith [htI.1, Real.pi_pos]) htI.2 le_rfl
      linarith
  have hGe := hMono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [pi_lt_31415927], hhi⟩
    (by linarith [pi_lt_31415927])
  have hAtPi3 : (1718 / 100000 : ℝ) < melzakB (Real.pi / 3) + 2 * (Real.pi / 3) - Real.pi - bSuper := by
    have := melzakB_sub_Phi0_pi3
    have hP : Phi0Func (Real.pi / 3) = bSuper + Real.pi / 3 := by
      unfold Phi0Func; simp [show ¬(Real.pi / 3 ≤ psi0) by linarith [psi0_bounds.2, pi_gt_31415926]]
    rw [hP] at this; linarith
  linarith [pi_lt_31415927]

/-- Step 3 Regime 1 (negative exit angle): `0.0685 < rhoTri ψ - 1 - bSuper - ψ / 2` on `[0.98, 1.065]`. -/
lemma step3_neg_theta_gt {ψ : ℝ} (hlo : 49 / 50 ≤ ψ) (hhi : ψ ≤ 1065 / 1000) :
    (685 / 10000 : ℝ) < rhoTri ψ - 1 - bSuper - ψ / 2 := by
  have hrho : (199548 / 100000 : ℝ) < rhoTri ψ := by
    have hsin : Real.sin (49 / 50 + Real.pi / 6) ≤ Real.sin (ψ + Real.pi / 6) := by
      by_cases h1 : ψ + Real.pi / 6 ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 (by linarith)
      · push Not at h1
        rw [← Real.sin_pi_sub (ψ + Real.pi / 6)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith [pi_gt_31415926])
    have hle : rhoTri (49 / 50) ≤ rhoTri ψ := by
      rw [rhoTri_eq_two_sin, rhoTri_eq_two_sin]; linarith
    linarith [rhoTri_098_gt]
  linarith [bSuper_bounds.2]

/-- Step 3 `𝒥₁(ψ) = B(ψ) - F_master(ψ) + 0.3776 * ((3/2) ψ - π/2) > 0.00833` on `[0.98, π/3]`. -/
lemma step3_J1_gt {ψ : ℝ} (hlo : 49 / 50 ≤ ψ) (hhi : ψ ≤ Real.pi / 3) :
    (833 / 100000 : ℝ) < melzakB ψ - Fmaster ψ + (3776 / 10000 : ℝ) * (3 / 2 * ψ - Real.pi / 2) := by
  have hEq : ∀ t ∈ Set.Icc (49 / 50 : ℝ) (Real.pi / 3),
      melzakB t - Fmaster t + (3776 / 10000 : ℝ) * (3 / 2 * t - Real.pi / 2) =
      melzakB t - (bSuper + t) + (3776 / 10000 : ℝ) * (3 / 2 * t - Real.pi / 2) :=
    fun t ht => by rw [Fmaster_eq_linear_ge_psi0 (by linarith [ht.1, psi0_bounds.2])]
  have hConc : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3))
      (fun t => melzakB t - (bSuper + t) + (3776 / 10000 : ℝ) * (3 / 2 * t - Real.pi / 2)) := by
    have h1 : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3)) melzakB :=
      melzakB_concaveOn.subset (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩) (convex_Icc _ _)
    have h2 : ConcaveOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3))
        (fun t => (-(bSuper + (3776 / 10000 : ℝ) * (Real.pi / 2))) + (-(4336 / 10000 : ℝ)) * t) := by
      have hc : ConvexOn ℝ (Set.Icc (49 / 50 : ℝ) (Real.pi / 3))
          (fun t => (bSuper + (3776 / 10000 : ℝ) * (Real.pi / 2)) + (4336 / 10000 : ℝ) * t) :=
        (convexOn_const _ (convex_Icc _ _)).add ((convexOn_id (convex_Icc _ _)).smul (by norm_num))
      have hEqN : (fun t => (-(bSuper + (3776 / 10000 : ℝ) * (Real.pi / 2))) + (-(4336 / 10000 : ℝ)) * t) =
          -(fun t => (bSuper + (3776 / 10000 : ℝ) * (Real.pi / 2)) + (4336 / 10000 : ℝ) * t) := by ext t; simp; ring
      rw [hEqN]; exact hc.neg
    have hEqF : (fun t => melzakB t - (bSuper + t) + (3776 / 10000 : ℝ) * (3 / 2 * t - Real.pi / 2)) =
        melzakB + (fun t => (-(bSuper + (3776 / 10000 : ℝ) * (Real.pi / 2))) + (-(4336 / 10000 : ℝ)) * t) := by
      ext t; simp; ring
    rw [hEqF]; exact h1.add h2
  have hden : 0 < Real.pi / 3 - 49 / 50 := by linarith [pi_gt_31415926]
  set lam : ℝ := (ψ - 49 / 50) / (Real.pi / 3 - 49 / 50)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpt : (1 - lam) * (49 / 50 : ℝ) + lam * (Real.pi / 3) = ψ := by
    have : (1 - lam) * (49 / 50 : ℝ) + lam * (Real.pi / 3) = 49 / 50 + lam * (Real.pi / 3 - 49 / 50) := by ring
    rw [this]; dsimp only [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hc := hConc.2 ⟨le_rfl, by linarith [pi_gt_31415926]⟩ ⟨by linarith [pi_gt_31415926], le_rfl⟩ (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, hpt] at hc
  have he1 : (833 / 100000 : ℝ) <
      melzakB (49 / 50) - (bSuper + 49 / 50) + (3776 / 10000 : ℝ) * (3 / 2 * (49 / 50) - Real.pi / 2) := by
    have h := melzakB_sub_Phi0_098
    have hP : Phi0Func (49 / 50) = bSuper + 49 / 50 := by
      unfold Phi0Func; rw [ite_eq_right (show ¬((49 / 50 : ℝ) ≤ psi0) by linarith [psi0_bounds.2])]
    rw [hP] at h; linarith [pi_lt_31415927]
  have he2 : (833 / 100000 : ℝ) <
      melzakB (Real.pi / 3) - (bSuper + Real.pi / 3) + (3776 / 10000 : ℝ) * (3 / 2 * (Real.pi / 3) - Real.pi / 2) := by
    have h := melzakB_sub_Phi0_pi3
    have hP : Phi0Func (Real.pi / 3) = bSuper + Real.pi / 3 := by
      unfold Phi0Func; rw [ite_eq_right (show ¬(Real.pi / 3 ≤ psi0) by linarith [psi0_bounds.2, pi_gt_31415926])]
    rw [hP] at h; linarith
  rw [hEq ψ ⟨hlo, hhi⟩]
  exact convex_comb_lt hlam0 hlam1 he1 he2 hc

/-- Step 3 `𝒥₂(ψ) = 𝒥₁(ψ) + 0.6224 * (3 ψ - π) > 0.01718` on `[π/3, 1.065]`. -/
lemma step3_J2_gt {ψ : ℝ} (hlo : Real.pi / 3 ≤ ψ) (hhi : ψ ≤ 1065 / 1000) :
    (1718 / 100000 : ℝ) < melzakB ψ - Fmaster ψ +
      (3776 / 10000 : ℝ) * (3 / 2 * ψ - Real.pi / 2) + (6224 / 10000 : ℝ) * (3 * ψ - Real.pi) := by
  rw [Fmaster_eq_linear_ge_psi0 (by linarith [psi0_bounds.2, pi_gt_31415926])]
  -- Derivative of `J2` on `[π/3, 1.065]` is `melzakBDeriv t - 1 + 0.5664 + 1.8672 = melzakBDeriv t + 1.4336 > 0`!
  have hMono : MonotoneOn (fun t => melzakB t - (bSuper + t) +
      (3776 / 10000 : ℝ) * (3 / 2 * t - Real.pi / 2) + (6224 / 10000 : ℝ) * (3 * t - Real.pi))
      (Set.Icc (Real.pi / 3) (Real.pi / 2)) := by
    have hd : ∀ t ∈ Set.Icc (Real.pi / 3) (Real.pi / 2),
        HasDerivAt (fun x => melzakB x - (bSuper + x) +
            (3776 / 10000 : ℝ) * (3 / 2 * x - Real.pi / 2) + (6224 / 10000 : ℝ) * (3 * x - Real.pi))
          (melzakBDeriv t + 14336 / 10000) t := by
      intro t ht
      have h1 := (melzakB_hasDerivAt (by linarith [ht.1, Real.pi_pos]) ht.2).fun_sub
        ((hasDerivAt_const t bSuper).fun_add (hasDerivAt_id' t))
      have h2 : HasDerivAt (fun x => (3776 / 10000 : ℝ) * (3 / 2 * x - Real.pi / 2)) (3776 / 10000 * (3 / 2)) t := by
        convert (((hasDerivAt_id' t).const_mul (3 / 2 : ℝ)).fun_sub (hasDerivAt_const t (Real.pi / 2))).const_mul (3776 / 10000 : ℝ) using 1
        ring
      have h3 : HasDerivAt (fun x => (6224 / 10000 : ℝ) * (3 * x - Real.pi)) (6224 / 10000 * 3) t := by
        convert (((hasDerivAt_id' t).const_mul (3 : ℝ)).fun_sub (hasDerivAt_const t Real.pi)).const_mul (6224 / 10000 : ℝ) using 1
        ring
      convert (h1.fun_add h2).fun_add h3 using 1; ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hd t htI).deriv]
      have hB := melzakBDeriv_ge_of_le (by linarith [htI.1, Real.pi_pos]) htI.2 le_rfl
      have hBd_pi2 : -(1 / 2 : ℝ) < melzakBDeriv (Real.pi / 2) := by
        unfold melzakBDeriv rhoTri
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, zero_add, add_zero]
        rw [Real.sq_sqrt (by norm_num)]
        have h11 : Real.sqrt (11 : ℝ) < 34 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h3 : (173 / 100 : ℝ) < Real.sqrt 3 := by linarith [sqrt3_gt]
        have hdiv : Real.sqrt (4 * 3 - 1 : ℝ) / (2 * Real.sqrt 3) < 1 := by
          rw [div_lt_one (by positivity)]
          norm_num; linarith
        linarith
      linarith
  have hGe := hMono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hlo, by linarith [pi_gt_31415926]⟩ hlo
  have hAtPi3 : (1718 / 100000 : ℝ) < melzakB (Real.pi / 3) - (bSuper + Real.pi / 3) := by
    have h := melzakB_sub_Phi0_pi3
    have hP : Phi0Func (Real.pi / 3) = bSuper + Real.pi / 3 := by
      unfold Phi0Func; simp [show ¬(Real.pi / 3 ≤ psi0) by linarith [psi0_bounds.2, pi_gt_31415926]]
    rw [hP] at h; exact h
  have hZ : (3776 / 10000 : ℝ) * (3 / 2 * (Real.pi / 3) - Real.pi / 2) +
      (6224 / 10000 : ℝ) * (3 * (Real.pi / 3) - Real.pi) = 0 := by ring
  linarith

end Lane2

end MPSHorseshoe
end