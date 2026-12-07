/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Alternating Taylor Bounds for `sin`, `cos`, `π`, `√3`, `√5`

Elementary, 100%-unconditional degree-12/14 alternating Taylor brackets on `[0, ∞)` for `Real.sin`
and `Real.cos` proved solely via `monotoneOn_of_deriv_nonneg`, yielding 7-digit decimal brackets
for `Real.pi` and instantaneous rational verification of all outward-rounded bounds in
Theorems 4.3 and 8.1.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Alternating Taylor Ladder for `Real.sin` and `Real.cos` on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hDeriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf'_nn : ∀ x : ℝ, 0 < x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hMono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hDeriv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hDeriv x (le_of_lt hx)).deriv]
      exact hf'_nn x hx
  intro x hx
  have := hMono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  linarith

lemma cos_ge_deg2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      convert hd using 1; ring)
    (fun t ht => by linarith [Real.sin_le (le_of_lt ht)])
    x hx
  linarith

lemma sin_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_ge_deg2 (le_of_lt ht)])
    x hx
  linarith

lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t _ => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_ge_deg3 (le_of_lt ht)])
    x hx
  linarith

lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by simp)
    (fun t _ => by
      have hd := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_le_deg4 (le_of_lt ht)])
    x hx
  linarith

lemma cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_le_deg5 (le_of_lt ht)])
    x hx
  linarith

lemma sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_ge_deg6 (le_of_lt ht)])
    x hx
  linarith

lemma cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by simp)
    (fun t _ => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_ge_deg7 (le_of_lt ht)])
    x hx
  linarith

lemma sin_le_deg9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by simp)
    (fun t _ => by
      have hd := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_le_deg8 (le_of_lt ht)])
    x hx
  linarith

lemma cos_ge_deg10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800))
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_le_deg9 (le_of_lt ht)])
    x hx
  linarith

lemma sin_ge_deg11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800))
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_ge_deg10 (le_of_lt ht)])
    x hx
  linarith

lemma cos_le_deg12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 +
      t ^ 9 / 362880 - t ^ 11 / 39916800))
    (by simp)
    (fun t _ => by
      have hd := (((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
          ((hasDerivAt_pow 12 t).div_const 479001600)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_ge_deg11 (le_of_lt ht)])
    x hx
  linarith

lemma sin_le_deg13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
    (by simp)
    (fun t _ => by
      have hd := (((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)).add
          ((hasDerivAt_pow 13 t).div_const 6227020800)).sub (Real.hasDerivAt_sin t)
      convert hd using 1; ring)
    (fun t ht => by linarith [cos_le_deg12 (le_of_lt ht)])
    x hx
  linarith

lemma cos_ge_deg14 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t)
    (by simp)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
          ((hasDerivAt_pow 12 t).div_const 479001600)).sub ((hasDerivAt_pow 14 t).div_const 87178291200))
      convert hd using 1; ring)
    (fun t ht => by linarith [sin_le_deg13 (le_of_lt ht)])
    x hx
  linarith

/-! ### Sharp Decimal Brackets for `π`, `√3`, and `√5` -/

lemma pi_gt_31415926 : (31415926 / 10000000 : ℝ) < Real.pi := by
  have h1 : (0 : ℝ) < Real.cos (15707963 / 10000000 : ℝ) := by
    have hc := cos_ge_deg14 (x := (15707963 / 10000000 : ℝ)) (by norm_num)
    norm_num at hc
    linarith
  have hpi2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_contra hle
  push Not at hle
  have hpi : Real.pi / 2 ≤ (15707963 / 10000000 : ℝ) := by linarith
  have hlt : (15707963 / 10000000 : ℝ) ≤ Real.pi + Real.pi / 2 := by linarith
  have hnp : Real.cos (15707963 / 10000000 : ℝ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hpi hlt
  linarith

lemma pi_lt_31415927 : Real.pi < (31415927 / 10000000 : ℝ) := by
  have h1 : Real.cos (157079635 / 100000000 : ℝ) < 0 := by
    have hc := cos_le_deg12 (x := (157079635 / 100000000 : ℝ)) (by norm_num)
    norm_num at hc
    linarith
  by_contra hge
  push Not at hge
  have hle : (157079635 / 100000000 : ℝ) ≤ Real.pi / 2 := by linarith
  have hnn : 0 ≤ Real.cos (157079635 / 100000000 : ℝ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
  linarith

lemma sqrt3_gt : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt3_lt : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt5_gt : (22360679 / 10000000 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt5_lt : Real.sqrt 5 < (22360680 / 10000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Lane2

end MPSHorseshoe
end