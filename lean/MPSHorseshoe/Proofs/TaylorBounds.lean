/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine

/-!
# Certified High-Order Taylor Bounds and `Fmaster` / `psi0` / `bSuper` / `uCap` Enclosures

Reusable elementary calculus enclosures on `[0, ∞)`:
- Alternating Taylor polynomials of `sin` and `cos` up to degree 10 (6-digit accuracy on `[0, π/2]`);
- Certified outward-rounded enclosures for `psi0`, `bSuper`, and `uCap`;
- Elementary upper-envelope properties of `Fmaster`, `phi064`, `c064`, `muBar`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-- Helper: if `f 0 = 0` and `f' t ≥ 0` for all `t ∈ [0, x]`, then `0 ≤ f x`. -/
lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf0 : f 0 = 0) (hdiff : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc 0 x, 0 ≤ f' t) : 0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [hf0]
  · have hcont : ContinuousOn f (Set.Icc 0 x) :=
      fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hlt)] at hslope
    have hfc := hnn c ⟨hc.1.le, hc.2.le⟩
    nlinarith only [hslope, hfc, hlt]

lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t) hx
    (by simp) (fun t _ => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t])
  linarith

lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t) hx
    (by simp)
    (fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      convert h1.sub h2 using 1; ring)
    (fun t ht => by linarith [sin_le_self_nonneg ht.1])
  linarith

lemma sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hx
    (by simp)
    (fun t _ => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      exact h1.sub h2)
    (fun t ht => by linarith [one_sub_sq_div_two_le_cos ht.1])
  linarith

lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => by linarith [sub_cube_le_sin ht.1])
  linarith

lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120) using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_poly4 ht.1])
  linarith

lemma poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (fun t ht => by linarith [sin_le_poly5 ht.1])
  linarith

lemma poly7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040) using 1; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [poly6_le_cos ht.1])
  linarith

lemma cos_le_poly8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => by linarith [poly7_le_sin ht.1])
  linarith

lemma sin_le_poly9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        convert ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880) using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_poly8 ht.1])
  linarith

lemma poly10_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) t := by
        convert (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (fun t ht => by linarith [sin_le_poly9 ht.1])
  linarith

/-! ### Certified Outward-Rounded Enclosures for `psi0`, `bSuper`, and `uCap` -/

lemma sqrt5_bounds : (2236067977 / 1000000000 : ℝ) < √5 ∧ √5 < (2236067978 / 1000000000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sin_psi0 : Real.sin psi0 = (√5 - 1) / 2 := by
  unfold psi0
  apply Real.sin_arcsin
  · linarith [sqrt5_bounds.1]
  · linarith [sqrt5_bounds.2]

lemma cos_psi0_sq : Real.cos psi0 ^ 2 = (√5 - 1) / 2 := by
  have h1 := Real.sin_sq_add_cos_sq psi0
  rw [sin_psi0] at h1
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith only [h1, h5]

lemma psi0_mem_Ioo : 0 < psi0 ∧ psi0 < Real.pi / 2 := by
  unfold psi0
  have hs := sqrt5_bounds
  constructor
  · rw [Real.arcsin_pos]; linarith
  · rw [Real.arcsin_lt_pi_div_two]; linarith

lemma psi0_tight_bounds : (3331197 / 5000000 : ℝ) < psi0 ∧ psi0 < (1665599 / 2500000 : ℝ) := by
  have hs := sqrt5_bounds
  have hmem := psi0_mem_Ioo
  have hsin_lo : Real.sin (3331197 / 5000000 : ℝ) < Real.sin psi0 := by
    rw [sin_psi0]
    have h1 := sin_le_poly9 (x := (3331197 / 5000000 : ℝ)) (by norm_num)
    norm_num at h1; linarith
  have hsin_hi : Real.sin psi0 < Real.sin (1665599 / 2500000 : ℝ) := by
    rw [sin_psi0]
    have h1 := poly7_le_sin (x := (1665599 / 2500000 : ℝ)) (by norm_num)
    norm_num at h1; linarith
  constructor
  · by_contra hle; push Not at hle
    have := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hmem.2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hle
    linarith
  · by_contra hge; push Not at hge
    have := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], hmem.2.le⟩ hge
    linarith

lemma psi0_bounds : (666239 / 1000000 : ℝ) < psi0 ∧ psi0 < (666240 / 1000000 : ℝ) := by
  have ht := psi0_tight_bounds; constructor <;> linarith

lemma cos_psi0_pos : 0 < Real.cos psi0 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [psi0_bounds.1, Real.pi_gt_three],
    by linarith [psi0_bounds.2, Real.pi_gt_three]⟩

lemma cos_psi0_bounds : (786151 / 1000000 : ℝ) < Real.cos psi0 ∧ Real.cos psi0 < (786152 / 1000000 : ℝ) := by
  have hsq := cos_psi0_sq
  have hs := sqrt5_bounds
  have hc := cos_psi0_pos
  constructor <;> nlinarith

lemma bSuper_bounds : (394219 / 1000000 : ℝ) < bSuper ∧ bSuper < (394220 / 1000000 : ℝ) := by
  unfold bSuper
  have hp := psi0_tight_bounds
  have hc0 : 0 < Real.cos psi0 := cos_psi0_pos
  have hsq := cos_psi0_sq
  have hs := sqrt5_bounds
  have hc_lo2 : (78615137 / 100000000 : ℝ) < Real.cos psi0 := by nlinarith
  have hc_hi2 : Real.cos psi0 < (78615138 / 100000000 : ℝ) := by nlinarith
  have hsec_lo2 : (127201964 / 100000000 : ℝ) < 1 / Real.cos psi0 := by
    rw [lt_div_iff₀ hc0]; linarith
  have hsec_hi2 : 1 / Real.cos psi0 < (127201967 / 100000000 : ℝ) := by
    rw [div_lt_iff₀ hc0]; linarith
  constructor <;> linarith

lemma uCap_bounds : (885780 / 1000000 : ℝ) < uCap ∧ uCap < (885781 / 1000000 : ℝ) := by
  unfold uCap
  have hb := bSuper_bounds
  constructor <;> linarith

/-! ### Elementary Properties of `Fmaster`, `Phi0Func`, `c064`, `muBar` -/

lemma Fmaster_set_nonempty (ψ : ℝ) :
    {y : ℝ | ∃ a b : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧
      a * ψ + b = y}.Nonempty := by
  -- Majorant `a = 2, b = 1`: on `[0, 0.30]`, `g1Func t ≤ 2t ≤ 2t + 1`; on `[0, ∞)`, `Phi0Func t ≤ 2t + 1`!
  refine ⟨2 * ψ + 1, 2, 1, ?_, ?_, rfl⟩
  · intro t ht
    unfold g1Func
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_gt_three])
    have hc : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    nlinarith
  · intro t ht
    unfold Phi0Func
    split_ifs with h
    · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      have hsec : 1 ≤ 1 / Real.cos t := (one_le_div hc).mpr (Real.cos_le_one t)
      linarith
    · linarith [bSuper_bounds.2]

lemma Fmaster_ge_g1 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ)) :
    g1Func t ≤ Fmaster t := by
  unfold Fmaster
  refine le_csInf (Fmaster_set_nonempty t) ?_
  rintro y ⟨a, b, hg, _, rfl⟩
  exact hg t ht

lemma Fmaster_ge_Phi0 {t : ℝ} (ht : 0 ≤ t) :
    Phi0Func t ≤ Fmaster t := by
  unfold Fmaster
  refine le_csInf (Fmaster_set_nonempty t) ?_
  rintro y ⟨a, b, _, hP, rfl⟩
  exact hP t ht

lemma Fmaster_le_two_mul {t : ℝ} (ht : 0 ≤ t) :
    Fmaster t ≤ 2 * t := by
  unfold Fmaster
  refine csInf_le ⟨Phi0Func t, by rintro y ⟨a, b, _, hP, rfl⟩; exact hP t ht⟩ ?_
  refine ⟨2, 0, ?_, ?_, by ring⟩
  · intro u hu
    unfold g1Func
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_gt_three])
    have hc : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    nlinarith
  · intro u hu
    unfold Phi0Func
    split_ifs with h
    · have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      have hsec : 1 ≤ 1 / Real.cos u := (one_le_div hc).mpr (Real.cos_le_one u)
      linarith
    · push Not at h
      linarith [psi0_bounds.1, bSuper_bounds.2]

lemma Fmaster_le_bSuper_add {t : ℝ} (ht : 0 ≤ t) :
    Fmaster t ≤ bSuper + t := by
  unfold Fmaster
  refine csInf_le ⟨Phi0Func t, by rintro y ⟨a, b, _, hP, rfl⟩; exact hP t ht⟩ ?_
  refine ⟨1, bSuper, ?_, ?_, by ring⟩
  · intro u hu
    unfold g1Func
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_gt_three])
    have hc : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    nlinarith [hu.2, bSuper_bounds.1]
  · intro u hu
    unfold Phi0Func
    split_ifs with h
    · -- On `[0, psi0]`, `2u - (sec u - 1) ≤ bSuper + u ↔ u - (sec u - 1) ≤ psi0 - (sec psi0 - 1)`.
      -- Derivative of `u - (sec u - 1)` is `1 - sin u / cos² u ≥ 0` on `[0, psi0]` since `sin psi0 = (√5 - 1)/2` solves `sin = cos²`!
      have hf : u - (1 / Real.cos u - 1) ≤ bSuper := by
        unfold bSuper
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        let q : ℝ → ℝ := fun x => x - (1 / Real.cos x - 1)
        have hcont : ContinuousOn q (Set.Icc u psi0) := by
          refine continuousOn_id.sub ((continuousOn_const.div Real.continuous_cos.continuousOn ?_).sub continuousOn_const)
          intro x hx
          exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu, hx.1, Real.pi_gt_three],
            by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
        have hdiff : ∀ x ∈ Set.Ioo u psi0, HasDerivAt q (1 - Real.sin x / Real.cos x ^ 2) x := by
          intro x hx
          have hc : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu, hx.1, Real.pi_gt_three],
            by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
          have hinv : HasDerivAt (fun y : ℝ => 1 / Real.cos y) (Real.sin x / Real.cos x ^ 2) x := by
            have h' := (Real.hasDerivAt_cos x).fun_inv hc
            convert h' using 1
            · ext y; simp [one_div]
            · ring
          have hfg : q = fun y => y - (1 / Real.cos y - 1) := rfl
          rw [hfg]; exact (hasDerivAt_id' x).sub (hinv.sub_const 1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q _ hlt hcont hdiff
        have hc0 : 0 < c := lt_of_le_of_lt hu hc.1
        have hcosc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
        have hsin_le : Real.sin c ≤ Real.sin psi0 :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_gt_three], by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
            ⟨by linarith [psi0_bounds.1, Real.pi_gt_three], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hc.2.le
        have hcos_ge : Real.cos psi0 ≤ Real.cos c :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨hc0.le, by linarith [hc.2, psi0_bounds.2, Real.pi_gt_three]⟩
            ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hc.2.le
        have hsq : Real.sin c ≤ Real.cos c ^ 2 := by
          have : Real.sin psi0 = Real.cos psi0 ^ 2 := by rw [sin_psi0, cos_psi0_sq]
          nlinarith [cos_psi0_pos]
        have hder : 0 ≤ 1 - Real.sin c / Real.cos c ^ 2 := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact hsq
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
        dsimp [q] at hslope; nlinarith
      linarith
    · linarith

lemma c064_eq_of_ge_uCap {u : ℝ} (hu : uCap ≤ u) : c064 u = u - 64 / 100 := by
  have hu0 : 0 ≤ u := by linarith [uCap_bounds.1]
  have hphi : 128 / 100 ≤ Phi0Func u := by
    unfold Phi0Func
    split_ifs with h
    · linarith [psi0_bounds.2, uCap_bounds.1]
    · unfold uCap at hu; linarith
  have hFm : 128 / 100 ≤ Fmaster u := le_trans hphi (Fmaster_ge_Phi0 hu0)
  unfold c064 phi064 phiMaster
  rw [min_eq_right (by linarith)]

lemma c064_ge_u_sub_064 (u : ℝ) : u - 64 / 100 ≤ c064 u := by
  unfold c064 phi064
  linarith [min_le_right (phiMaster u) (64 / 100 : ℝ)]

lemma c064_le_muBar_of_le_uCap {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ uCap) :
    c064 u ≤ muBar u := by
  have hFm_le : Fmaster u ≤ 128 / 100 := by
    have h1 := Fmaster_le_bSuper_add hu0
    unfold uCap at hu; linarith
  have hPhi_le : Phi0Func u ≤ Fmaster u := Fmaster_ge_Phi0 hu0
  unfold c064 muBar phi064 phiMaster phiBar
  rw [min_eq_left (by linarith)]
  linarith

lemma c064_le_g1_half_of_le_030 {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3 / 10) :
    c064 u ≤ 2 * Real.sin u * (1 - Real.cos u) := by
  have hFm_le : Fmaster u ≤ 128 / 100 := by
    have h1 := Fmaster_le_two_mul hu0; linarith
  have hg1 : g1Func u ≤ Fmaster u := Fmaster_ge_g1 ⟨hu0, hu⟩
  unfold c064 phi064 phiMaster g1Func at *
  rw [min_eq_left (by linarith)]
  linarith

lemma muBar_eq_sec_of_le_psi0 {u : ℝ} (hu : u ≤ psi0) :
    muBar u = (1 / Real.cos u - 1) / 2 := by
  unfold muBar phiBar Phi0Func
  split_ifs
  ring

lemma muBar_eq_lin_of_ge_psi0 {u : ℝ} (hu : psi0 < u) :
    muBar u = (u - bSuper) / 2 := by
  unfold muBar phiBar Phi0Func
  split_ifs with h
  · linarith
  · ring

lemma c064_zero : c064 0 = 0 := by
  have h1 : 0 ≤ Fmaster 0 := by
    have := Fmaster_ge_Phi0 le_rfl; unfold Phi0Func at this
    split_ifs at this
    · simpa using this
    · linarith [psi0_bounds.1]
  have h2 : Fmaster 0 ≤ 0 := by simpa using Fmaster_le_two_mul le_rfl
  have h0 : Fmaster 0 = 0 := le_antisymm h2 h1
  unfold c064 phi064 phiMaster
  rw [h0]; norm_num

end MPSHorseshoe.Proofs
end
