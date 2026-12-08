/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.EndRElim

/-!
# Properties of `Λ_*(v)`, Uniform Strictness, and Certified 6-Row `ℬ(R)` Deficit Bound

Proves 100% unconditionally **Theorem 5.3 (`thm_5_3_lambda_star_props`)**:
1. Exactness `LambdaStar v = v + 1 - π/2 = LambdaTilde v` on `[π/2, π]`;
2. Exactness `LambdaStar v = 1 - cos v = LambdaTilde v` on `[3π/8, π/2]`;
3. Explicit uniform strict margin `0 < etaEnd v ≤ LambdaStar v - (v - sin v)` and
   `StrictMonoOn etaEnd (Ioc 0 (π/2))`;
4. Zero deficit outside `ℬ(R)` and universal 6-row outward-rounded certification
   `deficitE u v R ≤ max 0 (c064 v - LambdaStar v) < 389 / 10000`.
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Reusable 2nd-Derivative MVT Helpers & `Kdual` Certification Helper -/

private lemma le_max_endpoints_of_second_deriv_nonneg {f f' f'' : ℝ → ℝ} {a b v : ℝ}
    (hav : a ≤ v) (hvb : v ≤ b)
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f'' x) :
    f v ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le hav with rfl | hlt1
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hvb with rfl | hlt2
  · exact le_max_right _ _
  have hf'_mono : MonotoneOn f' (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd2 x (interior_subset hx)).deriv]
    exact hnn x (interior_subset hx)
  have hcont1 : ContinuousOn f (Set.Icc a v) := fun x hx => (hd1 x ⟨hx.1, le_trans hx.2 hvb⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Set.Icc v b) := fun x hx => (hd1 x ⟨le_trans hav hx.1, hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hlt1 hcont1
    (fun x hx => hd1 x ⟨hx.1.le, le_trans hx.2.le hvb⟩)
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hlt2 hcont2
    (fun x hx => hd1 x ⟨le_trans hav hx.1.le, hx.2.le⟩)
  have hle_slope : f' c1 ≤ f' c2 :=
    hf'_mono ⟨hc1.1.le, le_trans hc1.2.le hvb⟩ ⟨le_trans hav hc2.1.le, hc2.2.le⟩ (lt_trans hc1.2 hc2.1).le
  rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt1))] at hs1
  rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt2))] at hs2
  have hba : 0 < b - a := by linarith
  have hprod_nn : 0 ≤ (v - a) * (b - v) := mul_nonneg (by linarith) (by linarith)
  have hmul : f' c1 * ((v - a) * (b - v)) ≤ f' c2 * ((v - a) * (b - v)) :=
    mul_le_mul_of_nonneg_right hle_slope hprod_nn
  have h1 : f' c1 * ((v - a) * (b - v)) = (f v - f a) * (b - v) := by rw [← hs1]; ring
  have h2 : f' c2 * ((v - a) * (b - v)) = (f b - f v) * (v - a) := by rw [← hs2]; ring
  have hconv : (b - a) * f v ≤ (b - v) * f a + (v - a) * f b := by linarith
  have hM1 : f a ≤ max (f a) (f b) := le_max_left _ _
  have hM2 : f b ≤ max (f a) (f b) := le_max_right _ _
  nlinarith only [hconv, hM1, hM2, hlt1, hlt2, hba]

private lemma quad_lower_of_second_deriv_ge {f f' f'' : ℝ → ℝ} {a b u0 u m : ℝ}
    (ha0 : a ≤ u0) (h0b : u0 ≤ b) (hau : a ≤ u) (hub : u ≤ b)
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ Set.Icc a b, m ≤ f'' x) :
    f u0 + f' u0 * (u - u0) + (m / 2) * (u - u0) ^ 2 ≤ f u := by
  let g : ℝ → ℝ := fun x => f x - f u0 - f' u0 * (x - u0) - (m / 2) * (x - u0) ^ 2
  let g' : ℝ → ℝ := fun x => f' x - f' u0 - m * (x - u0)
  have hg1 : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := fun x hx => by
    have hA : HasDerivAt (fun t : ℝ => f t - f u0) (f' x) x := (hd1 x hx).sub_const (f u0)
    have hB : HasDerivAt (fun t : ℝ => f' u0 * (t - u0)) (f' u0) x := by
      simpa using ((hasDerivAt_id' x).sub_const u0).const_mul (f' u0)
    have hC : HasDerivAt (fun t : ℝ => (m / 2) * (t - u0) ^ 2) (m * (x - u0)) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t - u0) ^ 2) (2 * (x - u0)) x := by
        have h := ((hasDerivAt_id' x).sub_const u0).pow 2
        convert h using 1; ring
      convert hsq.const_mul (m / 2) using 1; ring
    exact (hA.sub hB).sub hC
  have hg2 : ∀ x ∈ Set.Icc a b, HasDerivAt g' (f'' x - m) x := fun x hx => by
    have hB : HasDerivAt (fun t : ℝ => m * (t - u0)) m x := by
      simpa using ((hasDerivAt_id' x).sub_const u0).const_mul m
    exact ((hd2 x hx).sub_const (f' u0)).sub hB
  have hg'_mono : MonotoneOn g' (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hg2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx; rw [(hg2 x (interior_subset hx)).deriv]; linarith [hm x (interior_subset hx)]
  have hgu0 : g u0 = 0 := by simp [g]
  have hg'u0 : g' u0 = 0 := by simp [g']
  suffices h0 : 0 ≤ g u by dsimp [g] at h0; linarith
  rcases lt_trichotomy u u0 with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc u u0) := fun x hx =>
      (hg1 x ⟨le_trans hau hx.1, le_trans hx.2 h0b⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
      (fun x hx => hg1 x ⟨le_trans hau hx.1.le, le_trans hx.2.le h0b⟩)
    have hc_le : g' c ≤ 0 := by
      rw [← hg'u0]; exact hg'_mono ⟨le_trans hau hc.1.le, le_trans hc.2.le h0b⟩ ⟨ha0, h0b⟩ hc.2.le
    rw [hgu0, eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    nlinarith only [hslope, hc_le, hlt]
  · rw [hgu0]
  · have hcont : ContinuousOn g (Set.Icc u0 u) := fun x hx =>
      (hg1 x ⟨le_trans ha0 hx.1, le_trans hx.2 hub⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont
      (fun x hx => hg1 x ⟨le_trans ha0 hx.1.le, le_trans hx.2.le hub⟩)
    have hc_ge : 0 ≤ g' c := by
      rw [← hg'u0]; exact hg'_mono ⟨ha0, h0b⟩ ⟨le_trans ha0 hc.1.le, le_trans hc.2.le hub⟩ hc.1.le
    rw [hgu0, sub_zero, eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
    nlinarith only [hslope, hc_ge, hgt]

private lemma poly11_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)) hx
    (by simp)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t := by
        convert (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800) using 1; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [poly10_le_cos ht.1])
  linarith

/-- Outward-rounded upper bound for `Kdual ψ = 1 - cos ψ - √(2 sin ψ - sin² ψ) + arcsin (1 - sin ψ)`. -/
private lemma Kdual_le_of_bounds {ψ sLo cLo rLo aHi : ℝ}
    (hs0 : 0 ≤ sLo) (_hs1 : sLo ≤ 1) (hs : sLo ≤ Real.sin ψ) (hsin1 : Real.sin ψ ≤ 1)
    (hc : cLo ≤ Real.cos ψ)
    (hr0 : 0 ≤ rLo) (hr : rLo ^ 2 ≤ 2 * sLo - sLo ^ 2)
    (_ha0 : 0 ≤ aHi) (hapi : aHi ≤ Real.pi / 2) (ha : 1 - sLo ≤ Real.sin aHi) :
    Kdual ψ ≤ 1 - cLo - rLo + aHi := by
  have hsqrt : rLo ≤ √(2 * Real.sin ψ - Real.sin ψ ^ 2) := by
    rw [Real.le_sqrt hr0 (by nlinarith only [hs, hs0, hsin1])]
    have hmono : 2 * sLo - sLo ^ 2 ≤ 2 * Real.sin ψ - Real.sin ψ ^ 2 := by
      nlinarith only [hs, hs0, hsin1]
    linarith
  have harc : Real.arcsin (1 - Real.sin ψ) ≤ aHi := by
    have h1 : Real.arcsin (1 - Real.sin ψ) ≤ Real.arcsin (Real.sin aHi) :=
      Real.arcsin_le_arcsin (by linarith)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hapi] at h1
  unfold Kdual; linarith

/-! ### 2. Parts (1), (2), (3) of Theorem 5.3 -/

private lemma thm_5_3_part1 (v : ℝ) (hv1 : Real.pi / 2 ≤ v) (hv2 : v ≤ Real.pi) :
    LambdaStar v = v + 1 - Real.pi / 2 ∧ LambdaStar v = LambdaTilde v := by
  have hLT : LambdaTilde v = v + 1 - Real.pi / 2 := by
    unfold LambdaTilde; split_ifs with h1 h2
    · linarith [Real.pi_pos]
    · have : v = Real.pi / 2 := le_antisymm h2 hv1
      rw [this, Real.cos_pi_div_two]; ring
    · rfl
  have hle := LambdaStar_le_LambdaTilde (v := v) (by linarith [Real.pi_pos]) hv2
  have hge : LambdaTilde v ≤ LambdaStar v := by
    unfold LambdaStar
    refine le_csInf ⟨Mfunc 0 v - 0 + Real.pi / 2 - 1, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hOut : ¬TrapezoidB0 u v := by
      intro hB; linarith [hB.1, hB.2.2.2, Real.pi_gt_three]
    exact (cor_B_4_halfplane_limit u v hu (by linarith [Real.pi_pos]) hv2).2 hOut
  have heq : LambdaStar v = LambdaTilde v := le_antisymm hle hge
  exact ⟨by rw [heq, hLT], heq⟩

private lemma thm_5_3_part2 (v : ℝ) (hv1 : 3 * Real.pi / 8 ≤ v) (hv2 : v ≤ Real.pi / 2) :
    LambdaStar v = 1 - Real.cos v ∧ LambdaStar v = LambdaTilde v := by
  have hLT : LambdaTilde v = 1 - Real.cos v := by
    unfold LambdaTilde; split_ifs with h1 <;> linarith [Real.pi_pos]
  have hle := LambdaStar_le_LambdaTilde (v := v) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hge : 1 - Real.cos v ≤ LambdaStar v := by
    unfold LambdaStar
    refine le_csInf ⟨Mfunc 0 v - 0 + Real.pi / 2 - 1, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hOut : ¬TrapezoidB0 u v
    · rw [← hLT]
      exact (cor_B_4_halfplane_limit u v hu (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).2 hOut
    · push Not at hOut
      have hu_lo : Real.pi / 2 - 1 < u := hOut.1
      have hu_hi : u < 7 * Real.pi / 24 := by linarith [hOut.2.2.2]
      have huv_gt : Real.pi / 2 < u + v := by linarith [Real.pi_gt_three]
      have huv_lt : u + v < 2 * Real.pi / 3 := by linarith [hOut.2.2.2]
      have hcos_neg : Real.cos (u + v) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt huv_gt (by linarith [Real.pi_pos])
      have hcos_gt : -(1 / 2 : ℝ) < Real.cos (u + v) := by
        rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
        exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ huv_lt
      have hdual := Mfunc_ge_dual (α := u) (β := v) (lam := -2 * Real.cos (u + v)) (mu := 1)
        (by linarith) (by linarith) zero_le_one le_rfl (by nlinarith only [])
      have hcos_mono : Real.cos (u + v) ≤ Real.cos (u + 3 * Real.pi / 8) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      have h1cu : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
      have hq_ge : -2 * Real.cos (u + 3 * Real.pi / 8) * (1 - Real.cos u) - u + Real.pi / 2 - 1 ≤
          -2 * Real.cos (u + v) * (1 - Real.cos u) - u + Real.pi / 2 - 1 := by
        nlinarith only [hcos_mono, h1cu]
      set c := 3 * Real.pi / 8 with hc_def
      let q : ℝ → ℝ := fun x => -2 * Real.cos (x + c) + Real.cos (2 * x + c) + Real.cos c - x + Real.pi / 2 - 1
      let q' : ℝ → ℝ := fun x => 2 * Real.sin (x + c) - 2 * Real.sin (2 * x + c) - 1
      let q'' : ℝ → ℝ := fun x => 2 * Real.cos (x + c) - 4 * Real.cos (2 * x + c)
      have hq_eq : -2 * Real.cos (u + c) * (1 - Real.cos u) - u + Real.pi / 2 - 1 = q u := by
        dsimp [q]
        have hprod : 2 * Real.cos (u + c) * Real.cos u = Real.cos (2 * u + c) + Real.cos c := by
          rw [show 2 * u + c = (u + c) + u by ring, Real.cos_add (u + c) u, Real.cos_add u c, Real.sin_add u c]
          have h1 := Real.sin_sq_add_cos_sq u
          calc 2 * (Real.cos u * Real.cos c - Real.sin u * Real.sin c) * Real.cos u
              = (Real.cos u * Real.cos c - Real.sin u * Real.sin c) * Real.cos u -
                (Real.sin u * Real.cos c + Real.cos u * Real.sin c) * Real.sin u +
                Real.cos c * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
            _ = _ := by rw [h1, mul_one]
        linarith
      have hq_d1 : ∀ x ∈ Set.Icc (Real.pi / 2 - 1) (7 * Real.pi / 24), HasDerivAt q (q' x) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => -2 * Real.cos (t + c)) (2 * Real.sin (x + c)) x := by
          have hc' : HasDerivAt (fun t : ℝ => Real.cos (t + c)) (-Real.sin (x + c)) x := by
            change HasDerivAt (Real.cos ∘ fun t : ℝ => t + c) _ x
            simpa using (Real.hasDerivAt_cos (x + c)).comp x ((hasDerivAt_id' x).add_const c)
          convert hc'.const_mul (-2) using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * t + c)) (-2 * Real.sin (2 * x + c)) x := by
          have hc' : HasDerivAt (fun t : ℝ => Real.cos (2 * t + c)) (-Real.sin (2 * x + c) * 2) x := by
            change HasDerivAt (Real.cos ∘ fun t : ℝ => 2 * t + c) _ x
            exact (Real.hasDerivAt_cos (2 * x + c)).comp x (by simpa using ((hasDerivAt_id' x).const_mul 2).add_const c)
          convert hc' using 1; ring
        have h3 := ((((h1.add h2).add (hasDerivAt_const x (Real.cos c))).sub (hasDerivAt_id' x)).add
          (hasDerivAt_const x (Real.pi / 2))).sub (hasDerivAt_const x 1)
        convert h3 using 1; dsimp [q']; ring
      have hq_d2 : ∀ x ∈ Set.Icc (Real.pi / 2 - 1) (7 * Real.pi / 24), HasDerivAt q' (q'' x) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 2 * Real.sin (t + c)) (2 * Real.cos (x + c)) x := by
          have hs' : HasDerivAt (fun t : ℝ => Real.sin (t + c)) (Real.cos (x + c)) x := by
            change HasDerivAt (Real.sin ∘ fun t : ℝ => t + c) _ x
            simpa using (Real.hasDerivAt_sin (x + c)).comp x ((hasDerivAt_id' x).add_const c)
          convert hs'.const_mul 2 using 1
        have h2 : HasDerivAt (fun t : ℝ => 2 * Real.sin (2 * t + c)) (4 * Real.cos (2 * x + c)) x := by
          have hs' : HasDerivAt (fun t : ℝ => Real.sin (2 * t + c)) (Real.cos (2 * x + c) * 2) x := by
            change HasDerivAt (Real.sin ∘ fun t : ℝ => 2 * t + c) _ x
            exact (Real.hasDerivAt_sin (2 * x + c)).comp x (by simpa using ((hasDerivAt_id' x).const_mul 2).add_const c)
          convert hs'.const_mul 2 using 1; ring
        have h3 := (h1.sub h2).sub (hasDerivAt_const x 1)
        convert h3 using 1; dsimp [q'']; ring
      have hq_dd_ge : ∀ x ∈ Set.Icc (Real.pi / 2 - 1) (7 * Real.pi / 24), (1716 / 1000 : ℝ) ≤ q'' x := fun x hx => by
        have hc1 : -(1 / 2 : ℝ) ≤ Real.cos (x + c) := by
          rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hx.2])
        have hc2 : Real.cos (2 * x + c) ≤ -(679 / 1000 : ℝ) := by
          have hsub : Real.pi - (2 * x + c) ≤ 823 / 1000 := by linarith [hx.1, Real.pi_gt_d4]
          have hnn : 0 ≤ Real.pi - (2 * x + c) := by linarith [hx.2, Real.pi_pos]
          have hmono : Real.cos (823 / 1000 : ℝ) ≤ Real.cos (Real.pi - (2 * x + c)) :=
            Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith [Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hsub
          rw [Real.cos_pi_sub] at hmono
          have h823 := poly6_le_cos (x := (823 / 1000 : ℝ)) (by norm_num)
          norm_num at h823; linarith
        dsimp [q'']; linarith
      set u0 : ℝ := 37961 / 50000 with hu0_def
      have hquad := quad_lower_of_second_deriv_ge (a := Real.pi / 2 - 1) (b := 7 * Real.pi / 24)
        (u0 := u0) (u := u) (m := 1716 / 1000)
        (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4]) hu_lo.le hu_hi.le hq_d1 hq_d2 hq_dd_ge
      have hpi_lo : (6283 / 2000 : ℝ) < Real.pi := by have := Real.pi_gt_d4; norm_num at this; exact this
      have hpi_hi : Real.pi < (3927 / 1250 : ℝ) := by have := Real.pi_lt_d4; norm_num at this; exact this
      have hcos_u0 : Real.cos u0 ≤ 7254 / 10000 := by
        have h := cos_le_poly8 (x := (37961 / 50000 : ℝ)) (by norm_num); norm_num at h; rw [hu0_def]; linarith
      have hcos_u0c : Real.cos (u0 + c) ≤ -(3580 / 10000 : ℝ) := by
        have hsub_le : Real.pi - (u0 + c) ≤ 3011 / 2500 := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hsub_nn : 0 ≤ Real.pi - (u0 + c) := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨hsub_nn, by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]⟩
          ⟨by norm_num, by linarith [hpi_lo]⟩ hsub_le
        rw [Real.cos_pi_sub] at hm
        have hp := poly10_le_cos (x := (3011 / 2500 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hq_u0_ge : (80 / 10000 : ℝ) < q u0 := by
        have hrew : q u0 = -2 * Real.cos (u0 + c) * (1 - Real.cos u0) - u0 + Real.pi / 2 - 1 := by
          dsimp [q]
          have hprod : 2 * Real.cos (u0 + c) * Real.cos u0 = Real.cos (2 * u0 + c) + Real.cos c := by
            rw [show 2 * u0 + c = (u0 + c) + u0 by ring, Real.cos_add (u0 + c) u0, Real.cos_add u0 c, Real.sin_add u0 c]
            have h1 := Real.sin_sq_add_cos_sq u0
            calc 2 * (Real.cos u0 * Real.cos c - Real.sin u0 * Real.sin c) * Real.cos u0
                = (Real.cos u0 * Real.cos c - Real.sin u0 * Real.sin c) * Real.cos u0 -
                  (Real.sin u0 * Real.cos c + Real.cos u0 * Real.sin c) * Real.sin u0 +
                  Real.cos c * (Real.sin u0 ^ 2 + Real.cos u0 ^ 2) := by ring
              _ = _ := by rw [h1, mul_one]
          calc -2 * Real.cos (u0 + c) + Real.cos (2 * u0 + c) + Real.cos c - u0 + Real.pi / 2 - 1
              = -2 * Real.cos (u0 + c) + (Real.cos (2 * u0 + c) + Real.cos c) - u0 + Real.pi / 2 - 1 := by ring
            _ = -2 * Real.cos (u0 + c) + 2 * Real.cos (u0 + c) * Real.cos u0 - u0 + Real.pi / 2 - 1 := by rw [← hprod]
            _ = -2 * Real.cos (u0 + c) * (1 - Real.cos u0) - u0 + Real.pi / 2 - 1 := by ring
        rw [hrew]
        have h1cu0 : 0 ≤ 1 - Real.cos u0 := by linarith [Real.cos_le_one u0]
        have hprod_ge : (1966 / 10000 : ℝ) ≤ -2 * Real.cos (u0 + c) * (1 - Real.cos u0) := by
          nlinarith only [hcos_u0, hcos_u0c, h1cu0]
        rw [hu0_def] at hprod_ge ⊢
        linarith [hprod_ge, hpi_lo]
      have hsin_u0c_lo : (9334 / 10000 : ℝ) ≤ Real.sin (u0 + c) := by
        rw [← Real.sin_pi_sub (u0 + c)]
        have h1 : (301 / 250 : ℝ) ≤ Real.pi - (u0 + c) := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hpi_lo], by linarith [hpi_lo]⟩
          ⟨by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi], by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]⟩ h1
        have hp := poly7_le_sin (x := (301 / 250 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hsin_u0c_hi : Real.sin (u0 + c) ≤ 9338 / 10000 := by
        rw [← Real.sin_pi_sub (u0 + c)]
        have h1 : Real.pi - (u0 + c) ≤ 3011 / 2500 := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hm := Real.strictMonoOn_sin.monotoneOn
          ⟨by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi], by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]⟩
          ⟨by linarith [hpi_lo], by linarith [hpi_lo]⟩ h1
        have hp := sin_le_poly9 (x := (3011 / 2500 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hsin_2u0c_lo : (4303 / 10000 : ℝ) ≤ Real.sin (2 * u0 + c) := by
        rw [← Real.sin_pi_sub (2 * u0 + c)]
        have h1 : (4449 / 10000 : ℝ) ≤ Real.pi - (2 * u0 + c) := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hpi_lo], by linarith [hpi_lo]⟩
          ⟨by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi], by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]⟩ h1
        have hp := poly7_le_sin (x := (4449 / 10000 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hsin_2u0c_hi : Real.sin (2 * u0 + c) ≤ 4307 / 10000 := by
        rw [← Real.sin_pi_sub (2 * u0 + c)]
        have h1 : Real.pi - (2 * u0 + c) ≤ 1113 / 2500 := by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]
        have hm := Real.strictMonoOn_sin.monotoneOn
          ⟨by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi], by rw [hc_def, hu0_def]; linarith [hpi_lo, hpi_hi]⟩
          ⟨by linarith [hpi_lo], by linarith [hpi_lo]⟩ h1
        have hp := sin_le_poly9 (x := (1113 / 2500 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hq'_abs : |q' u0| ≤ 7 / 1000 := by
        dsimp [q']; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hq_pos : 0 ≤ q u := by
        have hsq := sq_nonneg ((1716 / 1000 : ℝ) * (u - u0) + q' u0)
        have habs := abs_le.mp hq'_abs
        nlinarith only [hquad, hq_u0_ge, hsq, habs.1, habs.2]
      linarith
  have heq : LambdaStar v = 1 - Real.cos v := le_antisymm (by rw [← hLT]; exact hle) hge
  exact ⟨heq, by rw [heq, hLT]⟩

private lemma arcsin_le_1002_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 32) :
    Real.arcsin t ≤ (1002 / 1000 : ℝ) * t := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x => (1002 / 1000 : ℝ) * x - Real.arcsin x)
    (f' := fun x => 1002 / 1000 - 1 / √(1 - x ^ 2)) ht0 (by simp)
    (fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => (1002 / 1000 : ℝ) * y) (1002 / 1000) x := by
        simpa using (hasDerivAt_id' x).const_mul (1002 / 1000 : ℝ)
      exact h1.sub (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])))
    (fun x hx => by
      have hrt_gt : (1000 / 1002 : ℝ) ≤ √(1 - x ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [hx.1, hx.2, ht])]
        nlinarith only [hx.1, hx.2, ht]
      have hrt_pos : 0 < √(1 - x ^ 2) := lt_of_lt_of_le (by norm_num) hrt_gt
      rw [sub_nonneg, div_le_iff₀ hrt_pos]
      linarith)
  linarith

private lemma thm_5_3_part3 :
    (∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      0 < etaEnd v ∧ etaEnd v ≤ LambdaStar v - (v - Real.sin v)) ∧
    StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2)) := by
  let g : ℝ → ℝ := fun v => LambdaTilde v - (v - Real.sin v)
  have hg_mono1 : StrictMonoOn (fun v => 2 * Real.sin v * (1 - Real.cos v) - (v - Real.sin v)) (Set.Icc 0 (Real.pi / 6)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 6)) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t) - (t - Real.sin t))
        ((1 - Real.cos x) * (4 * Real.cos x + 1)) x := by
      have hA : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t))
          (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x) x := by
        have h1 := (Real.hasDerivAt_sin x).const_mul 2
        have h2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
        exact h1.mul h2
      have hB := (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)
      convert hA.sub hB using 1
      have h1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
      calc (1 - Real.cos x) * (4 * Real.cos x + 1)
          = 2 * Real.cos x * (1 - Real.cos x) + 2 * (1 - Real.cos x ^ 2) - (1 - Real.cos x) := by ring
        _ = 2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x ^ 2 - (1 - Real.cos x) := by rw [← h1]
        _ = 2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x - (1 - Real.cos x) := by ring
    rw [hd.deriv]
    have hcos_lt : Real.cos x < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1
    have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    nlinarith only [hcos_lt, hcos_nn]
  have hg_mono2 : StrictMonoOn (fun v => 1 - Real.cos v - (v - Real.sin v)) (Set.Icc (Real.pi / 6) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (Real.pi / 6) (Real.pi / 2)) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.cos t - (t - Real.sin t)) (Real.sin x + Real.cos x - 1) x := by
      have hA : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
      have hB := (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)
      convert hA.sub hB using 1; ring
    rw [hd.deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hsq : 1 < (Real.sin x + Real.cos x) ^ 2 := by nlinarith only [Real.sin_sq_add_cos_sq x, hs, hc]
    nlinarith only [hsq, hs, hc]
  have hg_strict : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    dsimp [g]
    have hseam : 2 * Real.sin (Real.pi / 6) * (1 - Real.cos (Real.pi / 6)) = 1 - Real.cos (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]; ring
    rcases le_or_gt y (Real.pi / 6) with hy1 | hy1
    · unfold LambdaTilde
      rw [ite_eq_left_iff.mpr (fun h => absurd (le_trans hxy.le hy1) h),
          ite_eq_left_iff.mpr (fun h => absurd hy1 h)]
      exact hg_mono1 ⟨hx.1, le_trans hxy.le hy1⟩ ⟨hy.1, hy1⟩ hxy
    · rcases le_or_gt (Real.pi / 6) x with hx1 | hx1
      · have hLTx : LambdaTilde x = 1 - Real.cos x := by
          unfold LambdaTilde; split_ifs with h1
          · have : x = Real.pi / 6 := le_antisymm h1 hx1
            rw [this, Real.sin_pi_div_six]; ring
          · rfl
          · linarith [hx.2]
        have hLTy : LambdaTilde y = 1 - Real.cos y := by
          unfold LambdaTilde; split_ifs with h1 <;> linarith [hy.2]
        rw [hLTx, hLTy]
        exact hg_mono2 ⟨hx1, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
      · have h1 := hg_mono1 ⟨hx.1, hx1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hx1
        have h2 := hg_mono2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy1.le, hy.2⟩ hy1
        have hLTx : LambdaTilde x = 2 * Real.sin x * (1 - Real.cos x) := by
          unfold LambdaTilde; exact ite_eq_left_iff.mpr (fun h => absurd hx1.le h)
        have hLTy : LambdaTilde y = 1 - Real.cos y := by
          unfold LambdaTilde; split_ifs with h' <;> linarith [hy.2]
        rw [hLTx, hLTy]; linarith
  have hg_zero : g 0 = 0 := by
    dsimp [g]; unfold LambdaTilde; rw [ite_eq_left_iff.mpr (fun h => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h)]; simp
  have hpart_a : ∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      0 < etaEnd v ∧ etaEnd v ≤ LambdaStar v - (v - Real.sin v) := by
    intro v hv0 hv
    have hcos_lt : Real.cos v < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv0.le, by linarith [Real.pi_pos]⟩ hv0
    have h1c_pos : 0 < 1 - Real.cos v := by linarith
    have h1c_le1 : 1 - Real.cos v ≤ 1 := by
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hv⟩]
    have hg_pos : 0 < g v := by
      rw [← hg_zero]; exact hg_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hv0.le, hv⟩ hv0
    refine ⟨lt_min hg_pos (by positivity), ?_⟩
    set ε := (1 / 4 : ℝ) * (1 - Real.cos v) with hε_def
    have hε0 : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 4 := by linarith
    have hε_lt_v : ε < v := by
      have h1 : 1 - Real.cos v ≤ v ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos hv0.le]
      have h2 : v < 2 := by linarith [Real.pi_lt_d4]
      nlinarith only [hε_def, h1, h2, hv0]
    set ψ := Real.pi / 2 - ε with hψ_def
    have hψ1 : Real.pi / 3 ≤ ψ := by linarith [Real.pi_gt_three]
    have hψ2 : ψ ≤ Real.pi / 2 := by linarith
    have hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2 := fun _ => by linarith
    have hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
        1 - Real.sin (Real.pi - ψ - v) ≤ √3 * (1 - Real.cos v) := fun _ => by
      have hrw : Real.sin (Real.pi - ψ - v) = Real.cos (v - ε) := by
        rw [show Real.pi - ψ - v = Real.pi / 2 - (v - ε) by rw [hψ_def]; ring, Real.sin_pi_div_two_sub]
      rw [hrw]
      have hcos_ge : Real.cos v ≤ Real.cos (v - ε) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨hv0.le, by linarith [Real.pi_pos]⟩ (by linarith)
      have hrt3 : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
      nlinarith only [hcos_ge, hrt3, h1c_pos]
    have hB5 := lem_B_5_lambda_dual v ψ hv0 hv hψ1 hψ2 hLow hHigh
    have hD_ge : (1 / 5 : ℝ) * (1 - Real.cos v) ^ 2 ≤ Ddual v ψ - (v - Real.sin v) := by
      have hexp : Ddual v ψ - (v - Real.sin v) =
          Real.sin ε * (1 - Real.cos v) + Real.sin v * (1 - Real.cos ε) -
          (1 - √(1 - (1 - Real.cos ε) ^ 2)) - Real.arcsin (1 - Real.cos ε) := by
        unfold Ddual Kdual
        rw [hψ_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
            show v - (Real.pi / 2 - ε) = -(Real.pi / 2 - (v + ε)) by ring, Real.cos_neg,
            Real.cos_pi_div_two_sub, Real.sin_add,
            show 2 * Real.cos ε - Real.cos ε ^ 2 = 1 - (1 - Real.cos ε) ^ 2 by ring]
        ring
      rw [hexp]
      set t := 1 - Real.cos ε with ht_def
      have ht0 : 0 ≤ t := by linarith [Real.cos_le_one ε]
      have ht_le : t ≤ ε ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos hε0.le]
      have ht_32 : t ≤ 1 / 32 := by nlinarith only [ht_le, hε0, hε_le]
      have hsin_ε : (989 / 1000 : ℝ) * ε ≤ Real.sin ε := by
        have h1 := sub_cube_le_sin hε0.le
        have hsq : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε0, hε_le]
        nlinarith only [h1, hsq, hε0]
      have hsqrt_le : 1 - √(1 - t ^ 2) ≤ t ^ 2 := by
        have htsq : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht_32]
        have h1 : 1 - t ^ 2 ≤ √(1 - t ^ 2) := by
          rw [Real.le_sqrt (by linarith) (by linarith)]
          nlinarith only [htsq, sq_nonneg t]
        linarith
      have harc_le : Real.arcsin t ≤ (1002 / 1000 : ℝ) * t := arcsin_le_1002_mul ht0 ht_32
      have hsinv_nn : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0.le (by linarith [Real.pi_pos])
      have hterm2 : 0 ≤ Real.sin v * t := mul_nonneg hsinv_nn ht0
      have ht2_le : t ^ 2 ≤ (1 / 64 : ℝ) * ε ^ 2 := by nlinarith only [ht0, ht_le, ht_32]
      nlinarith only [hsin_ε, hsqrt_le, harc_le, hterm2, ht2_le, ht_le, hε_def, h1c_pos]
    unfold etaEnd
    rcases le_or_gt (LambdaTilde v) (Ddual v ψ) with hmin | hmin
    · rw [min_eq_left hmin] at hB5
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right hmin.le] at hB5
      exact le_trans (min_le_right _ _) (by linarith)
  refine ⟨hpart_a, ?_⟩
  intro x hx y hy hxy
  unfold etaEnd
  have h1 : g x < g y := hg_strict ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  have h2 : (1 / 5 : ℝ) * (1 - Real.cos x) ^ 2 < (1 / 5 : ℝ) * (1 - Real.cos y) ^ 2 := by
    have hc := Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
      ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ hxy
    have hx_pos : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    nlinarith only [hc, hx_pos]
  exact min_lt_min h1 h2

/-! ### 3. Part (4): Six-Row Outward-Rounded Certification (Factored per Row for Fast Build) -/

private lemma row_convex_cert {va vb ψ kHi v : ℝ}
    (hva_lo : (43 / 100 : ℝ) ≤ va) (hvb_hi : vb ≤ psi0) (hv : v ∈ Set.Icc va vb)
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2) (hψva : Real.pi / 2 ≤ ψ + va)
    (hK : Kdual ψ ≤ kHi)
    (hAdm : 1 - Real.sin (Real.pi - ψ - vb) ≤ √3 * (1 - Real.cos va))
    (hConv : ∀ x ∈ Set.Icc va vb, Real.cos (x - ψ) ≤ (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3))
    (hQa : (1 / Real.cos va - 1) / 2 - va + Real.cos (va - ψ) + kHi < 389 / 10000)
    (hQb : (1 / Real.cos vb - 1) / 2 - vb + Real.cos (vb - ψ) + kHi < 389 / 10000) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hv_le_pi2 : v ≤ Real.pi / 2 := by linarith [hv.2, psi0_bounds.2, Real.pi_gt_three]
  have hv_uCap : v ≤ uCap := by linarith [hv.2, psi0_bounds.2, uCap_bounds.1]
  have hva_le_vb : va ≤ vb := le_trans hv.1 hv.2
  have hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2 := fun _ => by linarith
  have hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ √3 * (1 - Real.cos v) := fun _ => by
    have hsin_mono : Real.sin (Real.pi - ψ - vb) ≤ Real.sin (Real.pi - ψ - v) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [psi0_bounds.2, Real.pi_gt_three], by linarith⟩
        ⟨by linarith [hv.2, psi0_bounds.2, Real.pi_gt_three], by linarith [hv.1]⟩ (by linarith [hv.2])
    have hcos_anti : Real.cos v ≤ Real.cos va :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
        ⟨hv0.le, by linarith [Real.pi_pos]⟩ hv.1
    have hrt3 : 0 ≤ √3 := Real.sqrt_nonneg 3
    nlinarith only [hAdm, hsin_mono, hcos_anti, hrt3]
  have hB5 := lem_B_5_lambda_dual v ψ hv0 hv_le_pi2 hψ1 hψ2 hLow hHigh
  have hLT : c064 v ≤ LambdaTilde v := lem_B_1_M_dual.2 v hv0.le
  rcases le_or_gt (LambdaTilde v) (Ddual v ψ) with hmin | hmin
  · rw [min_eq_left hmin] at hB5; linarith
  · rw [min_eq_right hmin.le] at hB5
    have hc_le : c064 v ≤ (1 / Real.cos v - 1) / 2 := by
      rw [← muBar_eq_sec_of_le_psi0 (le_trans hv.2 hvb_hi)]
      exact c064_le_muBar_of_le_uCap hv0.le hv_uCap
    let f : ℝ → ℝ := fun x => (1 / Real.cos x - 1) / 2 - x + Real.cos (x - ψ) + kHi
    let f' : ℝ → ℝ := fun x => Real.sin x / (2 * Real.cos x ^ 2) - 1 - Real.sin (x - ψ)
    let f'' : ℝ → ℝ := fun x => (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3) - Real.cos (x - ψ)
    have hd1 : ∀ x ∈ Set.Icc va vb, HasDerivAt f (f' x) x := fun x hx => by
      have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
      have hinv : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
        have h := (Real.hasDerivAt_cos x).fun_inv hcx
        convert h using 1
        · ext t; simp [one_div]
        · ring
      have hA : HasDerivAt (fun t : ℝ => (1 / Real.cos t - 1) / 2) (Real.sin x / (2 * Real.cos x ^ 2)) x := by
        convert (hinv.sub_const 1).div_const 2 using 1; ring
      have hB : HasDerivAt (fun t : ℝ => Real.cos (t - ψ)) (-Real.sin (x - ψ)) x := by
        change HasDerivAt (Real.cos ∘ fun t : ℝ => t - ψ) _ x
        simpa using (Real.hasDerivAt_cos (x - ψ)).comp x ((hasDerivAt_id' x).sub_const ψ)
      have hC := ((hA.sub (hasDerivAt_id' x)).add hB).add (hasDerivAt_const x kHi)
      convert hC using 1; dsimp [f']; ring
    have hd2 : ∀ x ∈ Set.Icc va vb, HasDerivAt f' (f'' x) x := fun x hx => by
      have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, psi0_bounds.2, Real.pi_gt_three]⟩)
      have hden : 2 * Real.cos x ^ 2 ≠ 0 := by positivity
      have hden_d : HasDerivAt (fun t : ℝ => 2 * Real.cos t ^ 2) (-4 * Real.cos x * Real.sin x) x := by
        have hsq := (Real.hasDerivAt_cos x).pow 2
        convert hsq.const_mul 2 using 1; ring
      have hA : HasDerivAt (fun t : ℝ => Real.sin t / (2 * Real.cos t ^ 2))
          ((1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3)) x := by
        convert (Real.hasDerivAt_sin x).div hden_d hden using 1
        have hpyth : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
        field_simp
        rw [hpyth]; ring
      have hB : HasDerivAt (fun t : ℝ => Real.sin (t - ψ)) (Real.cos (x - ψ)) x := by
        change HasDerivAt (Real.sin ∘ fun t : ℝ => t - ψ) _ x
        simpa using (Real.hasDerivAt_sin (x - ψ)).comp x ((hasDerivAt_id' x).sub_const ψ)
      have hC := (hA.sub (hasDerivAt_const x 1)).sub hB
      convert hC using 1; dsimp [f'']; ring
    have hnn : ∀ x ∈ Set.Icc va vb, 0 ≤ f'' x := fun x hx => by dsimp [f'']; linarith [hConv x hx]
    have hfv := le_max_endpoints_of_second_deriv_nonneg hv.1 hv.2 hd1 hd2 hnn
    have hmax : max (f va) (f vb) < 389 / 10000 := max_lt hQa hQb
    have hfv_lt : f v < 389 / 10000 := lt_of_le_of_lt hfv hmax
    dsimp [f] at hfv_lt; unfold Ddual at hB5; linarith

private lemma conv_above_056 {x ψ : ℝ} (hx1 : (14 / 25 : ℝ) ≤ x) (hx2 : x ≤ psi0) :
    Real.cos (x - ψ) ≤ (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3) := by
  have hcx_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
  have hcx_le : Real.cos x ≤ 848 / 1000 := by
    have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hx1
    have hp := cos_le_poly8 (x := (14 / 25 : ℝ)) (by norm_num); norm_num at hp; linarith
  have hsx_ge : (531 / 1000 : ℝ) ≤ Real.sin x := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ hx1
    have hp := poly7_le_sin (x := (14 / 25 : ℝ)) (by norm_num); norm_num at hp; linarith
  have hge1 : (1 : ℝ) ≤ (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3) := by
    rw [one_le_div (by positivity)]
    have hsq1 : (531 / 1000 : ℝ) ^ 2 ≤ Real.sin x ^ 2 := by nlinarith only [hsx_ge]
    have hcub : Real.cos x ^ 3 ≤ (848 / 1000 : ℝ) ^ 3 := by
      have hsq2 : Real.cos x ^ 2 ≤ (848 / 1000 : ℝ) ^ 2 := by nlinarith only [hcx_pos, hcx_le]
      nlinarith only [hcx_pos, hcx_le, hsq2]
    nlinarith only [hsq1, hcub]
  linarith [Real.cos_le_one (x - ψ)]

private lemma row1_cert {v : ℝ} (hv1 : (43 / 100 : ℝ) ≤ v) (hv2 : v ≤ 14 / 25) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hK : Kdual (32 / 25) ≤ -(243835 / 1000000) := by
    have hs := poly11_le_sin (x := (32 / 25 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (32 / 25 : ℝ)) (by norm_num)
    have ha := poly7_le_sin (x := (20999 / 500000 : ℝ)) (by norm_num)
    norm_num at hs hc ha
    have h := Kdual_le_of_bounds (ψ := 32 / 25) (sLo := 958015 / 1000000) (cLo := 286715 / 1000000)
      (rLo := 999118 / 1000000) (aHi := 20999 / 500000)
      (by norm_num) (by norm_num) (by linarith) (Real.sin_le_one _) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    linarith
  have hAdm : 1 - Real.sin (Real.pi - 32 / 25 - 14 / 25) ≤ √3 * (1 - Real.cos (43 / 100)) := by
    have hs : (963 / 1000 : ℝ) ≤ Real.sin (Real.pi - 32 / 25 - 14 / 25) := by
      have h1 : (1301 / 1000 : ℝ) ≤ Real.pi - 32 / 25 - 14 / 25 := by linarith [Real.pi_gt_d4]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d4]⟩ h1
      have hp := poly7_le_sin (x := (1301 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc := cos_le_poly4 (x := (43 / 100 : ℝ)) (by norm_num); norm_num at hc
    have hrt3 : (173 / 100 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith only [hs, hc, hrt3]
  have hConv : ∀ x ∈ Set.Icc (43 / 100 : ℝ) (14 / 25),
      Real.cos (x - 32 / 25) ≤ (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3) := fun x hx => by
    have hcx_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩
    have hcx_le : Real.cos x ≤ 909 / 1000 := by
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_gt_three]⟩ hx.1
      have hp := cos_le_poly4 (x := (43 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hsx_ge : (416 / 1000 : ℝ) ≤ Real.sin x := by
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩ hx.1
      have hp := sub_cube_le_sin (x := (43 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hdiff_cos : Real.cos (x - 32 / 25) ≤ 752 / 1000 := by
      rw [← Real.cos_neg, neg_sub]
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hx.2], by linarith [hx.1, Real.pi_gt_three]⟩ (by linarith [hx.2] : (18 / 25 : ℝ) ≤ 32 / 25 - x)
      have hp := cos_le_poly8 (x := (18 / 25 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hge : (78 / 100 : ℝ) ≤ (1 + Real.sin x ^ 2) / (2 * Real.cos x ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq1 : (416 / 1000 : ℝ) ^ 2 ≤ Real.sin x ^ 2 := by nlinarith only [hsx_ge]
      have hcub : Real.cos x ^ 3 ≤ (909 / 1000 : ℝ) ^ 3 := by
        have hsq2 : Real.cos x ^ 2 ≤ (909 / 1000 : ℝ) ^ 2 := by nlinarith only [hcx_pos, hcx_le]
        nlinarith only [hcx_pos, hcx_le, hsq2]
      nlinarith only [hsq1, hcub]
    linarith
  have hQa : (1 / Real.cos (43 / 100) - 1) / 2 - 43 / 100 + Real.cos (43 / 100 - 32 / 25) + -(243835 / 1000000) < 389 / 10000 := by
    have hc43 := poly6_le_cos (x := (43 / 100 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (17 / 20 : ℝ)) (by norm_num)
    norm_num at hc43 hcd
    have hsec : 1 / Real.cos (43 / 100 : ℝ) ≤ 11002 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (43 / 100 : ℝ) - 32 / 25 = -(17 / 20) by norm_num, Real.cos_neg]; linarith
  have hQb : (1 / Real.cos (14 / 25) - 1) / 2 - 14 / 25 + Real.cos (14 / 25 - 32 / 25) + -(243835 / 1000000) < 389 / 10000 := by
    have hc56 := poly10_le_cos (x := (14 / 25 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (18 / 25 : ℝ)) (by norm_num)
    norm_num at hc56 hcd
    have hsec : 1 / Real.cos (14 / 25 : ℝ) ≤ 11803 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (14 / 25 : ℝ) - 32 / 25 = -(18 / 25) by norm_num, Real.cos_neg]; linarith
  exact row_convex_cert le_rfl (by linarith [psi0_bounds.1]) ⟨hv1, hv2⟩
    (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4]) hK hAdm hConv hQa hQb

private lemma row2_cert {v : ℝ} (hv1 : (14 / 25 : ℝ) ≤ v) (hv2 : v ≤ 59 / 100) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hK : Kdual (249 / 200) ≤ -(266048 / 1000000) := by
    have hs := poly11_le_sin (x := (249 / 200 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (249 / 200 : ℝ)) (by norm_num)
    have ha := poly7_le_sin (x := (5263 / 100000 : ℝ)) (by norm_num)
    norm_num at hs hc ha
    have h := Kdual_le_of_bounds (ψ := 249 / 200) (sLo := 947395 / 1000000) (cLo := 320063 / 1000000)
      (rLo := 998615 / 1000000) (aHi := 5263 / 100000)
      (by norm_num) (by norm_num) (by linarith) (Real.sin_le_one _) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    linarith
  have hAdm : 1 - Real.sin (Real.pi - 249 / 200 - 59 / 100) ≤ √3 * (1 - Real.cos (14 / 25)) := by
    have hs : (965 / 1000 : ℝ) ≤ Real.sin (Real.pi - 249 / 200 - 59 / 100) := by
      have h1 : (653 / 500 : ℝ) ≤ Real.pi - 249 / 200 - 59 / 100 := by linarith [Real.pi_gt_d4]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d4]⟩ h1
      have hp := poly7_le_sin (x := (653 / 500 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc := cos_le_poly4 (x := (14 / 25 : ℝ)) (by norm_num); norm_num at hc
    have hrt3 : (173 / 100 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith only [hs, hc, hrt3]
  have hQa : (1 / Real.cos (14 / 25) - 1) / 2 - 14 / 25 + Real.cos (14 / 25 - 249 / 200) + -(266048 / 1000000) < 389 / 10000 := by
    have hc56 := poly10_le_cos (x := (14 / 25 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (137 / 200 : ℝ)) (by norm_num)
    norm_num at hc56 hcd
    have hsec : 1 / Real.cos (14 / 25 : ℝ) ≤ 11803 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (14 / 25 : ℝ) - 249 / 200 = -(137 / 200) by norm_num, Real.cos_neg]; linarith
  have hQb : (1 / Real.cos (59 / 100) - 1) / 2 - 59 / 100 + Real.cos (59 / 100 - 249 / 200) + -(266048 / 1000000) < 389 / 10000 := by
    have hc59 := poly10_le_cos (x := (59 / 100 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (131 / 200 : ℝ)) (by norm_num)
    norm_num at hc59 hcd
    have hsec : 1 / Real.cos (59 / 100 : ℝ) ≤ 12035 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (59 / 100 : ℝ) - 249 / 200 = -(131 / 200) by norm_num, Real.cos_neg]; linarith
  exact row_convex_cert (by norm_num) (by linarith [psi0_bounds.1]) ⟨hv1, hv2⟩
    (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4]) hK hAdm
    (fun x hx => conv_above_056 hx.1 (by linarith [hx.2, psi0_bounds.1])) hQa hQb

private lemma row3_cert {v : ℝ} (hv1 : (59 / 100 : ℝ) ≤ v) (hv2 : v ≤ 5 / 8) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hK : Kdual (611 / 500) ≤ -(279699 / 1000000) := by
    have hs := poly11_le_sin (x := (611 / 500 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (611 / 500 : ℝ)) (by norm_num)
    have ha := poly7_le_sin (x := (15063 / 250000 : ℝ)) (by norm_num)
    norm_num at hs hc ha
    have h := Kdual_le_of_bounds (ψ := 611 / 500) (sLo := 9397846 / 10000000) (cLo := 3417665 / 10000000)
      (rLo := 9981853 / 10000000) (aHi := 15063 / 250000)
      (by norm_num) (by norm_num) (by linarith) (Real.sin_le_one _) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    linarith
  have hAdm : 1 - Real.sin (Real.pi - 611 / 500 - 5 / 8) ≤ √3 * (1 - Real.cos (59 / 100)) := by
    have hs : (961 / 1000 : ℝ) ≤ Real.sin (Real.pi - 611 / 500 - 5 / 8) := by
      have h1 : (647 / 500 : ℝ) ≤ Real.pi - 611 / 500 - 5 / 8 := by linarith [Real.pi_gt_d4]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d4]⟩ h1
      have hp := poly7_le_sin (x := (647 / 500 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc := cos_le_poly4 (x := (59 / 100 : ℝ)) (by norm_num); norm_num at hc
    have hrt3 : (173 / 100 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith only [hs, hc, hrt3]
  have hQa : (1 / Real.cos (59 / 100) - 1) / 2 - 59 / 100 + Real.cos (59 / 100 - 611 / 500) + -(279699 / 1000000) < 389 / 10000 := by
    have hc59 := poly10_le_cos (x := (59 / 100 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (79 / 125 : ℝ)) (by norm_num)
    norm_num at hc59 hcd
    have hsec : 1 / Real.cos (59 / 100 : ℝ) ≤ 120346 / 100000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (59 / 100 : ℝ) - 611 / 500 = -(79 / 125) by norm_num, Real.cos_neg]; linarith
  have hQb : (1 / Real.cos (5 / 8) - 1) / 2 - 5 / 8 + Real.cos (5 / 8 - 611 / 500) + -(279699 / 1000000) < 389 / 10000 := by
    have hc625 := poly10_le_cos (x := (5 / 8 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (597 / 1000 : ℝ)) (by norm_num)
    norm_num at hc625 hcd
    have hsec : 1 / Real.cos (5 / 8 : ℝ) ≤ 123311 / 100000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (5 / 8 : ℝ) - 611 / 500 = -(597 / 1000) by norm_num, Real.cos_neg]; linarith
  exact row_convex_cert (by norm_num) (by linarith [psi0_bounds.1]) ⟨hv1, hv2⟩
    (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4]) hK hAdm
    (fun x hx => conv_above_056 (by linarith [hx.1]) (by linarith [hx.2, psi0_bounds.1])) hQa hQb

private lemma row4_cert {v : ℝ} (hv1 : (5 / 8 : ℝ) ≤ v) (hv2 : v ≤ psi0) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hK : Kdual (237 / 200) ≤ -(300022 / 1000000) := by
    have hs := poly11_le_sin (x := (237 / 200 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (237 / 200 : ℝ)) (by norm_num)
    have ha := poly7_le_sin (x := (7357 / 100000 : ℝ)) (by norm_num)
    norm_num at hs hc ha
    have h := Kdual_le_of_bounds (ψ := 237 / 200) (sLo := 926498 / 1000000) (cLo := 376297 / 1000000)
      (rLo := 997295 / 1000000) (aHi := 7357 / 100000)
      (by norm_num) (by norm_num) (by linarith) (Real.sin_le_one _) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    linarith
  have hAdm : 1 - Real.sin (Real.pi - 237 / 200 - psi0) ≤ √3 * (1 - Real.cos (5 / 8)) := by
    have hs : (960 / 1000 : ℝ) ≤ Real.sin (Real.pi - 237 / 200 - psi0) := by
      have h1 : (129 / 100 : ℝ) ≤ Real.pi - 237 / 200 - psi0 := by linarith [Real.pi_gt_d4, psi0_bounds.2]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d4, psi0_bounds.1]⟩ h1
      have hp := poly7_le_sin (x := (129 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc := cos_le_poly4 (x := (5 / 8 : ℝ)) (by norm_num); norm_num at hc
    have hrt3 : (173 / 100 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith only [hs, hc, hrt3]
  have hQa : (1 / Real.cos (5 / 8) - 1) / 2 - 5 / 8 + Real.cos (5 / 8 - 237 / 200) + -(300022 / 1000000) < 389 / 10000 := by
    have hc625 := poly10_le_cos (x := (5 / 8 : ℝ)) (by norm_num)
    have hcd := cos_le_poly8 (x := (14 / 25 : ℝ)) (by norm_num)
    norm_num at hc625 hcd
    have hsec : 1 / Real.cos (5 / 8 : ℝ) ≤ 12332 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [show (5 / 8 : ℝ) - 237 / 200 = -(14 / 25) by norm_num, Real.cos_neg]; linarith
  have hQb : (1 / Real.cos psi0 - 1) / 2 - psi0 + Real.cos (psi0 - 237 / 200) + -(300022 / 1000000) < 389 / 10000 := by
    have hsec : 1 / Real.cos psi0 ≤ 127203 / 100000 := by
      rw [div_le_iff₀ cos_psi0_pos]; linarith [cos_psi0_bounds.1]
    have hcd : Real.cos (psi0 - 237 / 200) ≤ 8685 / 10000 := by
      rw [← Real.cos_neg, neg_sub]
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [psi0_bounds.2], by linarith [psi0_bounds.1, Real.pi_gt_three]⟩
        (by linarith [psi0_bounds.2] : (5187 / 10000 : ℝ) ≤ 237 / 200 - psi0)
      have hp := cos_le_poly8 (x := (5187 / 10000 : ℝ)) (by norm_num); norm_num at hp; linarith
    linarith [psi0_bounds.1]
  exact row_convex_cert (by norm_num) le_rfl ⟨hv1, hv2⟩
    (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4]) hK hAdm
    (fun x hx => conv_above_056 (by linarith [hx.1]) hx.2) hQa hQb

private lemma row5_cert {v : ℝ} (hv1 : psi0 < v) (hv2 : v ≤ uCap) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hv0 : 0 ≤ v := by linarith [psi0_bounds.1]
  set ψ : ℝ := 23 / 20 with hψ_def
  have hK : Kdual ψ ≤ -(317320 / 1000000) := by
    have hs := poly11_le_sin (x := (23 / 20 : ℝ)) (by norm_num)
    have hc := poly10_le_cos (x := (23 / 20 : ℝ)) (by norm_num)
    have ha := poly7_le_sin (x := (1747 / 20000 : ℝ)) (by norm_num)
    norm_num at hs hc ha
    have h := Kdual_le_of_bounds (ψ := 23 / 20) (sLo := 912763 / 1000000) (cLo := 408487 / 1000000)
      (rLo := 996187 / 1000000) (aHi := 1747 / 20000)
      (by norm_num) (by norm_num) (by linarith) (Real.sin_le_one _) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    rw [hψ_def]; linarith
  have hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2 := fun _ => by linarith [hψ_def, psi0_bounds.1, Real.pi_gt_three]
  have hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ √3 * (1 - Real.cos v) := fun _ => by
    have hs : (890 / 1000 : ℝ) ≤ Real.sin (Real.pi - ψ - v) := by
      have h1 : (221 / 200 : ℝ) ≤ Real.pi - ψ - v := by linarith [hψ_def, Real.pi_gt_d4, uCap_bounds.2]
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hψ_def, Real.pi_pos], by linarith [hψ_def, Real.pi_lt_d4, psi0_bounds.1]⟩ h1
      have hp := poly7_le_sin (x := (221 / 200 : ℝ)) (by norm_num); norm_num at hp; linarith
    have hc : Real.cos v ≤ 7862 / 10000 := by
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
        ⟨by linarith [psi0_bounds.1], by linarith [uCap_bounds.2, Real.pi_gt_three]⟩ hv1.le
      linarith [cos_psi0_bounds.2]
    have hrt3 : (173 / 100 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith only [hs, hc, hrt3]
  have hB5 := lem_B_5_lambda_dual v ψ (by linarith [psi0_bounds.1]) (by linarith [uCap_bounds.2, Real.pi_gt_three])
    (by linarith [hψ_def, Real.pi_lt_d4]) (by linarith [hψ_def, Real.pi_gt_d4]) hLow hHigh
  rcases le_or_gt (LambdaTilde v) (Ddual v ψ) with hmin | hmin
  · rw [min_eq_left hmin] at hB5; linarith [lem_B_1_M_dual.2 v hv0]
  · rw [min_eq_right hmin.le] at hB5
    have hc_le : c064 v ≤ (v - bSuper) / 2 := by
      rw [← muBar_eq_lin_of_ge_psi0 hv1]; exact c064_le_muBar_of_le_uCap hv0 hv2
    let f : ℝ → ℝ := fun x => (x - bSuper) / 2 - x + Real.cos (x - ψ)
    have hdec : f v ≤ f psi0 := by
      have hcont : ContinuousOn f (Set.Icc psi0 v) := by unfold f; fun_prop
      have hdiff : ∀ x ∈ Set.Ioo psi0 v, HasDerivAt f (-(1 / 2) - Real.sin (x - ψ)) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => (t - bSuper) / 2 - t) (-(1 / 2)) x := by
          convert (((hasDerivAt_id' x).sub_const bSuper).div_const 2).sub (hasDerivAt_id' x) using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => Real.cos (t - ψ)) (-Real.sin (x - ψ)) x := by
          change HasDerivAt (Real.cos ∘ fun t : ℝ => t - ψ) _ x
          simpa using (Real.hasDerivAt_cos (x - ψ)).comp x ((hasDerivAt_id' x).sub_const ψ)
        exact h1.add h2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hv1 hcont hdiff
      have hsin_le : Real.sin (ψ - c) ≤ 49 / 100 := by
        have hle : ψ - c ≤ 484 / 1000 := by rw [hψ_def]; linarith [hc.1, psi0_bounds.1]
        have h1 := sin_le_self_nonneg (x := ψ - c) (by rw [hψ_def]; linarith [hc.2, hv2, uCap_bounds.2])
        calc Real.sin (ψ - c) ≤ ψ - c := h1
          _ ≤ 49 / 100 := by linarith only [hle]
      have hder : -(1 / 2) - Real.sin (c - ψ) ≤ 0 := by
        rw [show c - ψ = -(ψ - c) by ring, Real.sin_neg]; linarith
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hv1))] at hslope
      nlinarith only [hslope, hder, hv1]
    have hcd : Real.cos (psi0 - ψ) ≤ 8853 / 10000 := by
      rw [← Real.cos_neg, neg_sub]
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by rw [hψ_def]; linarith [psi0_bounds.2], by rw [hψ_def]; linarith [psi0_bounds.1, Real.pi_gt_three]⟩
        (by rw [hψ_def]; linarith [psi0_bounds.2] : (4837 / 10000 : ℝ) ≤ ψ - psi0)
      have hp := cos_le_poly8 (x := (4837 / 10000 : ℝ)) (by norm_num); norm_num at hp; linarith
    dsimp [f] at hdec; unfold Ddual at hB5
    linarith [psi0_bounds.1, bSuper_bounds.1]

private lemma row6_cert {v : ℝ} (hv1 : uCap < v) (hv2 : v < 3 * Real.pi / 8) :
    c064 v - LambdaStar v < 389 / 10000 := by
  have hv0 : 0 ≤ v := by linarith [uCap_bounds.1]
  set ψ : ℝ := Real.pi / 3 with hψ_def
  have hK : Kdual ψ ≤ -(3565 / 10000) := by
    have hs : (43301 / 50000 : ℝ) ≤ Real.sin ψ := by
      rw [hψ_def, Real.sin_pi_div_three, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
          Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hc : (1 / 2 : ℝ) ≤ Real.cos ψ := by rw [hψ_def, Real.cos_pi_div_three]
    have ha := poly7_le_sin (x := (168 / 1250 : ℝ)) (by norm_num); norm_num at ha
    have h := Kdual_le_of_bounds (ψ := ψ) (sLo := 43301 / 50000) (cLo := 1 / 2)
      (rLo := 49549 / 50000) (aHi := 168 / 1250)
      (by norm_num) (by norm_num) hs (Real.sin_le_one _) hc
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    linarith
  have hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2 := fun _ => by linarith [hψ_def, uCap_bounds.1, Real.pi_pos]
  have hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ √3 * (1 - Real.cos v) := fun hlt => by
    exfalso; have := lt_of_lt_of_le hlt (min_le_right _ _); linarith [hψ_def]
  have hB5 := lem_B_5_lambda_dual v ψ (by linarith [uCap_bounds.1]) (by linarith [Real.pi_pos])
    (by linarith [hψ_def]) (by linarith [hψ_def, Real.pi_pos]) hLow hHigh
  rcases le_or_gt (LambdaTilde v) (Ddual v ψ) with hmin | hmin
  · rw [min_eq_left hmin] at hB5; linarith [lem_B_1_M_dual.2 v hv0]
  · rw [min_eq_right hmin.le] at hB5
    rw [c064_eq_of_ge_uCap hv1.le]
    unfold Ddual at hB5
    linarith [Real.cos_le_one (v - ψ)]

private lemma thm_5_3_part4_bound (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    max 0 (c064 v - LambdaStar v) < 389 / 10000 := by
  rw [max_lt_iff]; refine ⟨by norm_num, ?_⟩
  rcases le_or_gt (3 * Real.pi / 8) v with hv_hi | hv_lt
  · rcases le_or_gt (Real.pi / 2) v with hv_pi2 | hv_lt2
    · rw [(thm_5_3_part1 v hv_pi2 hvpi).2]; linarith [lem_B_1_M_dual.2 v hv0]
    · rw [(thm_5_3_part2 v hv_hi hv_lt2.le).2]; linarith [lem_B_1_M_dual.2 v hv0]
  have hLS_ge_vsin : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x - Real.sin x ≤ LambdaStar x := fun x hx0 hx => by
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · have h0 : LambdaStar 0 = 0 := by
        apply le_antisymm
        · have h := LambdaStar_le_LambdaTilde le_rfl Real.pi_pos.le
          unfold LambdaTilde at h; rw [ite_eq_left_iff.mpr (fun h' => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h')] at h; simpa using h
        · unfold LambdaStar
          refine le_csInf ⟨Mfunc 0 0 - 0 + Real.pi / 2 - 1, 0, le_rfl, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          have hOut : ¬TrapezoidB0 u 0 := fun hB => by linarith [hB.2.2.1]
          have h := (cor_B_4_halfplane_limit u 0 hu le_rfl Real.pi_pos.le).2 hOut
          unfold LambdaTilde at h; rw [ite_eq_left_iff.mpr (fun h' => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h')] at h; simpa using h
      rw [h0]; simp
    · have h := thm_5_3_part3.1 x hxpos hx; linarith
  rcases le_or_gt v (3 / 10 : ℝ) with hv1 | hv1
  · have hc := c064_le_g1_half_of_le_030 hv0 hv1
    have hLS := hLS_ge_vsin v hv0 (by linarith [Real.pi_gt_three])
    let g1 : ℝ → ℝ := fun x => 2 * Real.sin x * (1 - Real.cos x) - (x - Real.sin x)
    have hmono : g1 v ≤ g1 (3 / 10) := by
      rcases eq_or_lt_of_le hv1 with rfl | hlt
      · exact le_rfl
      have hcont : ContinuousOn g1 (Set.Icc v (3 / 10)) := by unfold g1; fun_prop
      have hdiff : ∀ x ∈ Set.Ioo v (3 / 10), HasDerivAt g1 ((1 - Real.cos x) * (4 * Real.cos x + 1)) x := fun x _ => by
        have hA : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t))
            (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x) x :=
          ((Real.hasDerivAt_sin x).const_mul 2).mul
            (by convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring)
        convert hA.sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) using 1
        have h1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
        calc (1 - Real.cos x) * (4 * Real.cos x + 1)
            = 2 * Real.cos x * (1 - Real.cos x) + 2 * (1 - Real.cos x ^ 2) - (1 - Real.cos x) := by ring
          _ = 2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x ^ 2 - (1 - Real.cos x) := by rw [← h1]
          _ = 2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x - (1 - Real.cos x) := by ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g1 _ hlt hcont hdiff
      have hcc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_gt_three]⟩
      have hder : 0 ≤ (1 - Real.cos c) * (4 * Real.cos c + 1) := mul_nonneg (by linarith [Real.cos_le_one c]) (by linarith)
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      nlinarith only [hslope, hder, hlt]
    have hs30_hi := sin_le_poly5 (x := (3 / 10 : ℝ)) (by norm_num)
    have hc30_lo := one_sub_sq_div_two_le_cos (x := (3 / 10 : ℝ)) (by norm_num)
    have hs30_nn : 0 ≤ Real.sin (3 / 10 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hc30_le1 : Real.cos (3 / 10 : ℝ) ≤ 1 := Real.cos_le_one _
    norm_num at hs30_hi hc30_lo
    dsimp [g1] at hmono
    nlinarith only [hc, hLS, hmono, hs30_hi, hc30_lo, hs30_nn, hc30_le1]
  rcases le_or_gt v (43 / 100 : ℝ) with hv2 | hv2
  · have hc : c064 v ≤ (1 / Real.cos v - 1) / 2 := by
      rw [← muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])]
      exact c064_le_muBar_of_le_uCap hv0 (by linarith [uCap_bounds.1])
    have hLS := hLS_ge_vsin v hv0 (by linarith [Real.pi_gt_three])
    let g2 : ℝ → ℝ := fun x => (1 / Real.cos x - 1) / 2 - (x - Real.sin x)
    have hmono : g2 v ≤ g2 (43 / 100) := by
      rcases eq_or_lt_of_le hv2 with rfl | hlt
      · exact le_rfl
      have hdiff : ∀ x ∈ Set.Icc v (43 / 100), HasDerivAt g2 (Real.sin x / (2 * Real.cos x ^ 2) - (1 - Real.cos x)) x := fun x hx => by
        have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩)
        have hinv : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
          have h := (Real.hasDerivAt_cos x).fun_inv hcx
          convert h using 1
          · ext t; simp [one_div]
          · ring
        convert ((hinv.sub_const 1).div_const 2).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) using 1; ring
      have hcont : ContinuousOn g2 (Set.Icc v (43 / 100)) := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope g2 _ hlt hcont (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
      have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc'.1, Real.pi_pos], by linarith [hc'.2, Real.pi_gt_three]⟩
      have hsc_ge : c - c ^ 3 / 6 ≤ Real.sin c := sub_cube_le_sin (by linarith [hc'.1])
      have h1cc : 1 - Real.cos c ≤ c ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := c) (by linarith [hc'.1])]
      have hder : 0 ≤ Real.sin c / (2 * Real.cos c ^ 2) - (1 - Real.cos c) := by
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have hcsq : Real.cos c ^ 2 ≤ 1 := by nlinarith only [Real.cos_le_one c, hcc]
        have hc_sq : c ^ 2 ≤ (43 / 100 : ℝ) ^ 2 := by nlinarith only [hc'.1, hc'.2, hv1]
        have h1cc_nn : 0 ≤ 1 - Real.cos c := by linarith [Real.cos_le_one c]
        nlinarith only [hsc_ge, h1cc, hcsq, hc_sq, h1cc_nn, hc'.1, hc'.2, hv1]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      nlinarith only [hslope, hder, hlt]
    have hc43_lo := poly6_le_cos (x := (43 / 100 : ℝ)) (by norm_num)
    have hs43_hi := sin_le_poly5 (x := (43 / 100 : ℝ)) (by norm_num)
    norm_num at hc43_lo hs43_hi
    have hsec43 : 1 / Real.cos (43 / 100 : ℝ) ≤ 11002 / 10000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    dsimp [g2] at hmono; linarith
  rcases le_or_gt v (14 / 25 : ℝ) with hv3 | hv3
  · exact row1_cert hv2.le hv3
  rcases le_or_gt v (59 / 100 : ℝ) with hv4 | hv4
  · exact row2_cert hv3.le hv4
  rcases le_or_gt v (5 / 8 : ℝ) with hv5 | hv5
  · exact row3_cert hv4.le hv5
  rcases le_or_gt v psi0 with hv6 | hv6
  · exact row4_cert hv5.le hv6
  rcases le_or_gt v uCap with hv7 | hv7
  · exact row5_cert hv6 hv7
  exact row6_cert hv7 hv_lt

/-- **Theorem 5.3 (`thm_5_3_lambda_star_props`):** 100% unconditional. -/
theorem thm_5_3_lambda_star_props :
    (∀ v : ℝ, Real.pi / 2 ≤ v → v ≤ Real.pi →
      LambdaStar v = v + 1 - Real.pi / 2 ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 3 * Real.pi / 8 ≤ v → v ≤ Real.pi / 2 →
      LambdaStar v = 1 - Real.cos v ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      0 < etaEnd v ∧ etaEnd v ≤ LambdaStar v - (v - Real.sin v)) ∧
    StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2)) ∧
    (∀ R u v : ℝ, 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      (¬TrapezoidB R u v → deficitE u v R = 0) ∧
      deficitE u v R ≤ max 0 (c064 v - LambdaStar v) ∧
      max 0 (c064 v - LambdaStar v) < (389 / 10000 : ℝ)) := by
  refine ⟨thm_5_3_part1, thm_5_3_part2, thm_5_3_part3.1, thm_5_3_part3.2, ?_⟩
  intro R u v hR hu hv0 hvpi
  refine ⟨?_, ?_, thm_5_3_part4_bound v hv0 hvpi⟩
  · intro hOut
    have hB3 := thm_B_3_outside_B R u v hR hu hv0 hvpi hOut
    have hB1 := lem_B_1_M_dual.2 v hv0
    unfold deficitE c064 at *
    exact max_eq_left (by linarith)
  · have h52 := thm_5_2_R_elim.2.2 R u v hR hu hv0 hvpi
    unfold deficitE c064
    exact max_le_max_left 0 (by linarith)

end MPSHorseshoe.Proofs
end
