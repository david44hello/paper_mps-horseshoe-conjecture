/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Pairing1AndLoose

/-!
# Pairing 2 Building Blocks and Regions 1–3 + Region 4 Large `Δ`

Establishes 100% unconditionally:
1. Geodesic ray-crossing lemma `dExt_crosses_ray` and monotonicity `Mfunc_mono_left`, closing `φ_U ∉ (0, Δ)`;
2. Drop-one-side bound and sharp `LambdaExact` lower bound on `(0, 0.31]`;
3. Minkowski / radial-cost lower bound `pairing2_Q_bound`, `pairing2_minkowski_bound`, and `two_F1_sub_ge`;
4. Convexity and slope bounds on `c064` (`c064_convex`, `c064_le_cube`, `c064_slope_ge_of_ge_026`);
5. Complete closure of Pairing 2 in **Region 1** (`α, β ≥ 0.26`), **Region 2** (`α < 0.26, β ≥ 0.40`),
   **Region 3** (`α < 0.26, β < 0.40, α ≤ β/2`), and **Region 4 Large `Δ`** (`Δ ≥ 0.90`).
-/

@[expose] public section

namespace MPSHorseshoe.Proofs

open Real

/-! ### 1. Geodesic Ray-Crossing in `Ω̃_1` and Monotonicity of `Mfunc` -/

/-- Trigonometric helper for straight-chord crossing of a ray `{φ = θ}`:
    for `0 ≤ u, v < π/2` and `0 ≤ a, b` with `0 < a + b ≤ u + v`,
    `cos v * sin a + cos u * sin b ≤ sin (a + b)`. -/
private lemma cos_sin_add_cos_sin_le_sin {u v a b : ℝ}
    (hu0 : 0 ≤ u) (hupi : u < Real.pi / 2) (hv0 : 0 ≤ v) (hvpi : v < Real.pi / 2)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hpos : 0 < a + b) (hle : a + b ≤ u + v) :
    Real.cos v * Real.sin a + Real.cos u * Real.sin b ≤ Real.sin (a + b) := by
  set c := a + b with hc_def
  have hc_lt_pi : c < Real.pi := by linarith
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hpos hc_lt_pi
  rcases le_or_gt |u - v| c with hge | hlt
  · -- `|u - v| ≤ c ≤ u + v`: Cauchy–Schwarz gives `(cos v sin a + cos u sin b)² ≤ A² + B² ≤ sin² c`!
    set A := Real.cos v - Real.cos u * Real.cos c
    set B := Real.cos u * Real.sin c
    have hexp : Real.cos v * Real.sin a + Real.cos u * Real.sin b = A * Real.sin a + B * Real.cos a := by
      rw [show b = c - a by linarith, Real.sin_sub]; dsimp [A, B]; ring
    have hcs : (A * Real.sin a + B * Real.cos a) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have := sq_nonneg (A * Real.cos a - B * Real.sin a)
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hAB : A ^ 2 + B ^ 2 = Real.cos v ^ 2 + Real.cos u ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c := by
      dsimp [A, B]
      have h1 : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by linarith only [Real.sin_sq_add_cos_sq c]
      calc (Real.cos v - Real.cos u * Real.cos c) ^ 2 + (Real.cos u * Real.sin c) ^ 2
          = Real.cos v ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c + Real.cos u ^ 2 * (Real.cos c ^ 2 + Real.sin c ^ 2) := by ring
        _ = Real.cos v ^ 2 + Real.cos u ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c := by
            rw [Real.cos_sq_add_sin_sq c]; ring
    have hfac : Real.sin c ^ 2 - (Real.cos v ^ 2 + Real.cos u ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c) =
        -(Real.cos c - Real.cos (u + v)) * (Real.cos c - Real.cos (u - v)) := by
      rw [Real.cos_add u v, Real.cos_sub u v]
      have h1 : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by linarith only [Real.sin_sq_add_cos_sq c]
      have h2 : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith only [Real.sin_sq_add_cos_sq u]
      have h3 : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith only [Real.sin_sq_add_cos_sq v]
      calc Real.sin c ^ 2 - (Real.cos v ^ 2 + Real.cos u ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c)
          = 1 - Real.cos c ^ 2 - Real.cos v ^ 2 - Real.cos u ^ 2 + 2 * Real.cos u * Real.cos v * Real.cos c := by rw [h1]; ring
        _ = -(Real.cos c ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c + Real.cos u ^ 2 * Real.cos v ^ 2 -
              (1 - Real.cos u ^ 2) * (1 - Real.cos v ^ 2)) := by ring
        _ = -(Real.cos c ^ 2 - 2 * Real.cos u * Real.cos v * Real.cos c + Real.cos u ^ 2 * Real.cos v ^ 2 -
              Real.sin u ^ 2 * Real.sin v ^ 2) := by rw [← h2, ← h3]
        _ = -(Real.cos c - (Real.cos u * Real.cos v - Real.sin u * Real.sin v)) *
              (Real.cos c - (Real.cos u * Real.cos v + Real.sin u * Real.sin v)) := by ring
    have hcos1 : Real.cos (u + v) ≤ Real.cos c :=
      Real.strictAntiOn_cos.antitoneOn ⟨hpos.le, hc_lt_pi.le⟩ ⟨by linarith, by linarith⟩ hle
    have hcos2 : Real.cos c ≤ Real.cos (u - v) := by
      rw [← Real.cos_abs (u - v)]
      have habs_le : |u - v| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs_le⟩ ⟨hpos.le, hc_lt_pi.le⟩ hge
    have hsq_le : (Real.cos v * Real.sin a + Real.cos u * Real.sin b) ^ 2 ≤ Real.sin c ^ 2 := by
      have hp1 : 0 ≤ Real.cos c - Real.cos (u + v) := by linarith
      have hp2 : 0 ≤ Real.cos (u - v) - Real.cos c := by linarith
      have hdiff : 0 ≤ Real.sin c ^ 2 - (A ^ 2 + B ^ 2) := by rw [hAB, hfac]; nlinarith only [hp1, hp2]
      rw [hexp]; linarith
    nlinarith only [hsq_le, hsin_c]
  · -- `c < |u - v|`: WLOG `v < u` (`c < u - v`), then `g(t) = cos v sin t + cos u sin(c - t)` is increasing on `[0, c]`!
    wlog huv : v ≤ u generalizing u v a b
    · have h := this hv0 hvpi hu0 hupi hb0 ha0 (by linarith) (by linarith) rfl (by linarith)
        (by rwa [add_comm b a]) (by rwa [add_comm b a, abs_sub_comm]) (le_of_not_ge huv)
      rw [add_comm b a] at h; linarith
    have hc_lt_uv : c < u - v := by rwa [abs_of_nonneg (by linarith)] at hlt
    let g : ℝ → ℝ := fun t => Real.cos v * Real.sin t + Real.cos u * Real.sin (c - t)
    have hg_c : g c ≤ Real.sin c := by
      dsimp [g]; rw [sub_self, Real.sin_zero, mul_zero, add_zero]
      nlinarith only [Real.cos_le_one v, hsin_c]
    suffices hmono : g a ≤ g c by dsimp [g] at hmono; rw [show c - a = b by linarith] at hmono; linarith
    rcases eq_or_lt_of_le (show a ≤ c by linarith) with heq | hlt_a
    · rw [heq]
    have hdiff : ∀ t ∈ Set.Icc a c, HasDerivAt g (Real.cos v * Real.cos t - Real.cos u * Real.cos (c - t)) t := fun t _ => by
      have h1 := (Real.hasDerivAt_sin t).const_mul (Real.cos v)
      have h2 : HasDerivAt (fun x : ℝ => Real.cos u * Real.sin (c - x)) (Real.cos u * (Real.cos (c - t) * (-1))) t := by
        have hs' : HasDerivAt (fun x : ℝ => Real.sin (c - x)) (Real.cos (c - t) * (-1)) t := by
          change HasDerivAt (Real.sin ∘ fun x : ℝ => c - x) _ t
          exact (Real.hasDerivAt_sin (c - t)).comp t (by convert (hasDerivAt_const t c).sub (hasDerivAt_id' t) using 1; ring)
        exact hs'.const_mul (Real.cos u)
      convert h1.add h2 using 1; ring
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt_a
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
    have hcos_t : Real.cos (u - v) ≤ Real.cos t :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith, by linarith⟩ (by linarith [ht.2])
    have hcos_ct : Real.cos (c - t) ≤ 1 := Real.cos_le_one _
    have hcv_nn : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hvpi.le⟩
    have hcu_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hupi.le⟩
    have htrig : Real.cos u ≤ Real.cos v * Real.cos (u - v) := by
      rw [Real.cos_sub]
      have h1 : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith only [Real.sin_sq_add_cos_sq v]
      have hdiff_t : Real.cos v * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) - Real.cos u =
          Real.sin v * Real.sin (u - v) := by
        rw [Real.sin_sub]
        calc Real.cos v * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) - Real.cos u
            = Real.cos u * (Real.cos v ^ 2 - 1) + Real.sin u * Real.sin v * Real.cos v := by ring
          _ = Real.cos u * (-Real.sin v ^ 2) + Real.sin u * Real.sin v * Real.cos v := by rw [h1]; ring
          _ = Real.sin v * (Real.sin u * Real.cos v - Real.cos u * Real.sin v) := by ring
      have hsv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith [Real.pi_pos])
      have hsuv : 0 ≤ Real.sin (u - v) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      nlinarith only [hdiff_t, hsv, hsuv]
    have hder : 0 ≤ Real.cos v * Real.cos t - Real.cos u * Real.cos (c - t) := by
      nlinarith only [hcos_t, hcos_ct, hcv_nn, hcu_nn, htrig]
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt_a))] at hslope
    nlinarith only [hslope, hder, hlt_a]

/-- Geodesic ray-crossing lemma in `Ω̃_1`: whenever `Y.2 ≤ θ ≤ X.2` (or symmetrically),
    there exists `sZ ≥ 1` with `dExt X (sZ, θ) + dExt (sZ, θ) Y = dExt X Y`. -/
lemma dExt_crosses_ray {X Y : ℝ × ℝ} {θ : ℝ}
    (hX : InOtildeOne X) (hY : InOtildeOne Y) (h1 : Y.2 ≤ θ) (h2 : θ ≤ X.2) :
    ∃ sZ : ℝ, 1 ≤ sZ ∧ dExt X (sZ, θ) + dExt (sZ, θ) Y = dExt X Y := by
  have hX1 : 1 ≤ X.1 := hX
  have hY1 : 1 ≤ Y.1 := hY
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · exact ⟨Y.1, hY1, by rw [dExt_self, add_zero]⟩
  rcases eq_or_lt_of_le h2 with rfl | h2lt
  · exact ⟨X.1, hX1, by rw [dExt_self, zero_add]⟩
  set u := gammaRad X.1 with hu_def
  set v := gammaRad Y.1 with hv_def
  set a := X.2 - θ with ha_def
  set b := θ - Y.2 with hb_def
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hu0 : 0 ≤ u := gammaRad_nonneg X.1
  have hv0 : 0 ≤ v := gammaRad_nonneg Y.1
  have hupi : u < Real.pi / 2 := gammaRad_lt_half_pi hX1
  have hvpi : v < Real.pi / 2 := gammaRad_lt_half_pi hY1
  by_cases hwrap : |X.2 - Y.2| ≤ u + v
  · -- Straight-chord geodesic: intersect straight segment with ray `{φ = θ}`!
    have hab_le : a + b ≤ u + v := by
      have : |X.2 - Y.2| = a + b := by rw [show X.2 - Y.2 = a + b by linarith, abs_of_pos (by linarith)]
      linarith
    have hsin_ab : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsina : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have hsinb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
    set den := X.1 * Real.sin a + Y.1 * Real.sin b with hden_def
    have hden_pos : 0 < den := by positivity
    set sZ := X.1 * Y.1 * Real.sin (a + b) / den with hsZ_def
    have hsZ_ge1 : 1 ≤ sZ := by
      rw [hsZ_def, one_le_div hden_pos]
      have htrig := cos_sin_add_cos_sin_le_sin hu0 hupi hv0 hvpi ha0.le hb0.le (by linarith) hab_le
      rw [cos_gammaRad hX1, cos_gammaRad hY1] at htrig
      have hmul := mul_le_mul_of_nonneg_left htrig (show 0 ≤ X.1 * Y.1 by positivity)
      have hlhs : X.1 * Y.1 * (1 / Y.1 * Real.sin a + 1 / X.1 * Real.sin b) = den := by
        rw [hden_def]; field_simp [show X.1 ≠ 0 by linarith, show Y.1 ≠ 0 by linarith]
      linarith
    -- Check `a ≤ u + gammaRad sZ` and `b ≤ v + gammaRad sZ`!
    have ha_chord : a ≤ u + gammaRad sZ := by
      rcases le_or_gt a u with hle | hgt
      · linarith [gammaRad_nonneg sZ]
      · have hau_nn : 0 < a - u := by linarith
        have hau_lt : a - u < Real.pi / 2 := by linarith
        suffices hcos : 1 / sZ ≤ Real.cos (a - u) by
          rw [← cos_gammaRad hsZ_ge1] at hcos
          by_contra hlt'; push Not at hlt'
          have := Real.strictAntiOn_cos ⟨gammaRad_nonneg sZ, by linarith [gammaRad_lt_half_pi hsZ_ge1, Real.pi_pos]⟩
            ⟨hau_nn.le, by linarith [Real.pi_pos]⟩ (by linarith : gammaRad sZ < a - u)
          linarith
        rw [hsZ_def, one_div_div, div_le_iff₀ (by positivity : 0 < X.1 * Y.1 * Real.sin (a + b))]
        have h1 : Real.sin (a + b) * Real.cos (a - u) - Real.cos u * Real.sin b =
            Real.sin a * Real.cos (a + b - u) := by
          rw [Real.sin_add a b, Real.cos_sub a u, Real.cos_sub (a + b) u, Real.cos_add a b, Real.sin_add a b]
          have hsq := Real.sin_sq_add_cos_sq a
          calc (Real.sin a * Real.cos b + Real.cos a * Real.sin b) * (Real.cos a * Real.cos u + Real.sin a * Real.sin u) -
                Real.cos u * Real.sin b
              = Real.sin a * ((Real.cos a * Real.cos b - Real.sin a * Real.sin b) * Real.cos u +
                  (Real.sin a * Real.cos b + Real.cos a * Real.sin b) * Real.sin u) +
                Real.cos u * Real.sin b * (Real.sin a ^ 2 + Real.cos a ^ 2 - 1) := by ring
            _ = _ := by rw [hsq]; ring
        have hcos_ge : Real.cos v ≤ Real.cos (a + b - u) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨hv0, by linarith [Real.pi_pos]⟩ (by linarith)
        have htrig2 : Real.cos v * Real.sin a + Real.cos u * Real.sin b ≤ Real.sin (a + b) * Real.cos (a - u) := by
          nlinarith only [h1, hcos_ge, hsina]
        rw [cos_gammaRad hX1, cos_gammaRad hY1] at htrig2
        have hmul := mul_le_mul_of_nonneg_left htrig2 (show 0 ≤ X.1 * Y.1 by positivity)
        have hlhs : X.1 * Y.1 * (1 / Y.1 * Real.sin a + 1 / X.1 * Real.sin b) = den := by
          rw [hden_def]; field_simp [show X.1 ≠ 0 by linarith, show Y.1 ≠ 0 by linarith]
        linarith
    have hb_chord : b ≤ v + gammaRad sZ := by
      rcases le_or_gt b v with hle | hgt
      · linarith [gammaRad_nonneg sZ]
      · have hbv_nn : 0 < b - v := by linarith
        have hbv_lt : b - v < Real.pi / 2 := by linarith
        suffices hcos : 1 / sZ ≤ Real.cos (b - v) by
          rw [← cos_gammaRad hsZ_ge1] at hcos
          by_contra hlt'; push Not at hlt'
          have := Real.strictAntiOn_cos ⟨gammaRad_nonneg sZ, by linarith [gammaRad_lt_half_pi hsZ_ge1, Real.pi_pos]⟩
            ⟨hbv_nn.le, by linarith [Real.pi_pos]⟩ (by linarith : gammaRad sZ < b - v)
          linarith
        rw [hsZ_def, one_div_div, div_le_iff₀ (by positivity : 0 < X.1 * Y.1 * Real.sin (a + b))]
        have h1 : Real.sin (a + b) * Real.cos (b - v) - Real.cos v * Real.sin a =
            Real.sin b * Real.cos (a + b - v) := by
          rw [Real.sin_add a b, Real.cos_sub b v, Real.cos_sub (a + b) v, Real.cos_add a b, Real.sin_add a b]
          have hsq := Real.sin_sq_add_cos_sq b
          calc (Real.sin a * Real.cos b + Real.cos a * Real.sin b) * (Real.cos b * Real.cos v + Real.sin b * Real.sin v) -
                Real.cos v * Real.sin a
              = Real.sin b * ((Real.cos a * Real.cos b - Real.sin a * Real.sin b) * Real.cos v +
                  (Real.sin a * Real.cos b + Real.cos a * Real.sin b) * Real.sin v) +
                Real.cos v * Real.sin a * (Real.sin b ^ 2 + Real.cos b ^ 2 - 1) := by ring
            _ = _ := by rw [hsq]; ring
        have hcos_ge : Real.cos u ≤ Real.cos (a + b - v) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨hu0, by linarith [Real.pi_pos]⟩ (by linarith)
        have htrig2 : Real.cos v * Real.sin a + Real.cos u * Real.sin b ≤ Real.sin (a + b) * Real.cos (b - v) := by
          nlinarith only [h1, hcos_ge, hsinb]
        rw [cos_gammaRad hX1, cos_gammaRad hY1] at htrig2
        have hmul := mul_le_mul_of_nonneg_left htrig2 (show 0 ≤ X.1 * Y.1 by positivity)
        have hlhs : X.1 * Y.1 * (1 / Y.1 * Real.sin a + 1 / X.1 * Real.sin b) = den := by
          rw [hden_def]; field_simp [show X.1 ≠ 0 by linarith, show Y.1 ≠ 0 by linarith]
        linarith
    -- Verify `projExt (sZ, θ)` is a convex combination of `projExt X` and `projExt Y`, so norms add!
    set lam := Y.1 * Real.sin b / den with hlam_def
    have hlam0 : 0 < lam := div_pos (by positivity) hden_pos
    have hlam1 : lam < 1 := by rw [hlam_def, div_lt_one hden_pos, hden_def]; linarith [mul_pos (by linarith : 0 < X.1) hsina]
    have hcomb : projExt (sZ, θ) = lam • projExt X + (1 - lam) • projExt Y := by
      have h1ml : 1 - lam = X.1 * Real.sin a / den := by rw [hlam_def, hden_def]; field_simp [ne_of_gt hden_pos]; ring
      apply Complex.ext
      · rw [projExt_re, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, zero_mul, sub_zero, sub_zero, projExt_re, projExt_re, hlam_def, h1ml, hsZ_def]
        rw [show X.2 = θ + a by linarith, show Y.2 = θ - b by linarith,
            Real.cos_add θ a, Real.cos_sub θ b, Real.sin_add a b]
        field_simp [ne_of_gt hden_pos]; ring
      · rw [projExt_im, Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, zero_mul, add_zero, add_zero, projExt_im, projExt_im, hlam_def, h1ml, hsZ_def]
        rw [show X.2 = θ + a by linarith, show Y.2 = θ - b by linarith,
            Real.sin_add θ a, Real.sin_sub θ b, Real.sin_add a b]
        field_simp [ne_of_gt hden_pos]; ring
    refine ⟨sZ, hsZ_ge1, ?_⟩
    rw [dExt_eq_norm_sub (X := X) (Y := (sZ, θ)) (by rw [show X.2 - θ = a from rfl, abs_of_pos ha0]; exact ha_chord),
        dExt_eq_norm_sub (X := (sZ, θ)) (Y := Y) (by rw [show θ - Y.2 = b from rfl, abs_of_pos hb0]; dsimp only; linarith [hb_chord]),
        dExt_eq_norm_sub (X := X) (Y := Y) hwrap, hcomb]
    have hsub1 : projExt X - (lam • projExt X + (1 - lam) • projExt Y) = (1 - lam) • (projExt X - projExt Y) := by
      module
    have hsub2 : (lam • projExt X + (1 - lam) • projExt Y) - projExt Y = lam • (projExt X - projExt Y) := by
      module
    rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_pos hlam0]; ring
  · -- Wrapping geodesic: `u + v < a + b`!
    push Not at hwrap
    have hab_gt : u + v < a + b := by
      have : |X.2 - Y.2| = a + b := by rw [show X.2 - Y.2 = a + b by linarith, abs_of_pos (by linarith)]
      linarith
    have hdXY : dExt X Y = (a + b) + F1 X.1 + F1 Y.1 := by
      rw [dExt_eq_wrap (X := X) (Y := Y) hwrap, show X.2 - Y.2 = a + b by linarith, abs_of_pos (by linarith)]
    rcases le_or_gt u a with hua | hua
    · rcases le_or_gt v b with hvb | hvb
      · -- Both `a ≥ u` and `b ≥ v`: `sZ = 1`!
        refine ⟨1, le_rfl, ?_⟩
        have hd1 : dExt X (1, θ) = a + F1 X.1 := by
          rcases eq_or_lt_of_le hua with hseam | hgt
          · have hs' : |X.2 - θ| = gammaRad X.1 + gammaRad 1 := by rw [show X.2 - θ = a from rfl, abs_of_pos ha0, gammaRad_one, add_zero]; exact hseam.symm
            rw [dExt_eq_chord (X := X) (Y := (1, θ)) hs'.le, dExt_seam_eq hX le_rfl hs', show X.2 - θ = a from rfl, abs_of_pos ha0, F1_one, add_zero]
          · have hg' : gammaRad X.1 + gammaRad 1 < |X.2 - θ| := by rw [show X.2 - θ = a from rfl, abs_of_pos ha0, gammaRad_one, add_zero]; exact hgt
            rw [dExt_eq_wrap (X := X) (Y := (1, θ)) hg', show X.2 - θ = a from rfl, abs_of_pos ha0, F1_one, add_zero]
        have hd2 : dExt (1, θ) Y = b + F1 Y.1 := by
          rcases eq_or_lt_of_le hvb with hseam | hgt
          · have hs' : |θ - Y.2| = gammaRad 1 + gammaRad Y.1 := by rw [show θ - Y.2 = b from rfl, abs_of_pos hb0, gammaRad_one, zero_add]; exact hseam.symm
            rw [dExt_eq_chord (X := (1, θ)) (Y := Y) hs'.le, dExt_seam_eq le_rfl hY hs', show θ - Y.2 = b from rfl, abs_of_pos hb0, F1_one, add_zero]
          · have hg' : gammaRad 1 + gammaRad Y.1 < |θ - Y.2| := by rw [show θ - Y.2 = b from rfl, abs_of_pos hb0, gammaRad_one, zero_add]; exact hgt
            rw [dExt_eq_wrap (X := (1, θ)) (Y := Y) hg', show θ - Y.2 = b from rfl, abs_of_pos hb0, F1_one, add_zero]
        rw [hd1, hd2, hdXY]; ring
      · -- `b < v` (so `a > u` automatically): `Z` on the tangent segment from `Y` to `(1, Y.2 + v)` at angle `θ`!
        set αZ := v - b with hαZ_def
        have hαZ_pos : 0 < αZ := by linarith
        have hαZ_lt : αZ < Real.pi / 2 := by linarith
        have hcαZ : 0 < Real.cos αZ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαZ_lt⟩
        set sZ := 1 / Real.cos αZ with hsZ_def
        have hsZ_ge1 : 1 ≤ sZ := (one_le_div hcαZ).mpr (Real.cos_le_one αZ)
        have hgamZ : gammaRad sZ = αZ := by
          unfold gammaRad; rw [hsZ_def, one_div_one_div, Real.arccos_cos hαZ_pos.le (by linarith [Real.pi_pos])]
        have htanZ : √(sZ ^ 2 - 1) = Real.tan αZ := by rw [← hgamZ]; exact (tan_gammaRad hsZ_ge1).symm
        have hF1Z : F1 sZ = Real.tan αZ - αZ := by unfold F1; rw [htanZ, ← hgamZ]; rfl
        have hd1 : dExt X (sZ, θ) = a + F1 X.1 + F1 sZ := by
          have hg' : u + gammaRad sZ < |X.2 - θ| := by rw [show X.2 - θ = a from rfl, abs_of_pos ha0, hgamZ]; linarith
          rw [dExt_eq_wrap (X := X) (Y := (sZ, θ)) hg', show X.2 - θ = a from rfl, abs_of_pos ha0]
        have hd2 : dExt (sZ, θ) Y = Real.tan v - Real.tan αZ := by
          have hch : |θ - Y.2| ≤ gammaRad sZ + v := by rw [show θ - Y.2 = b from rfl, abs_of_pos hb0, hgamZ]; linarith
          rw [dExt_eq_chord (X := (sZ, θ)) (Y := Y) hch, show θ - Y.2 = b from rfl, abs_of_pos hb0]
          have hYinv : Y.1 = 1 / Real.cos v := by rw [cos_gammaRad hY1, one_div_one_div]
          have hcv : Real.cos v ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hvpi⟩)
          have hsq : sZ ^ 2 + Y.1 ^ 2 - 2 * sZ * Y.1 * Real.cos b = (Real.tan v - Real.tan αZ) ^ 2 := by
            rw [hsZ_def, hYinv, show b = v - αZ by linarith, Real.cos_sub v αZ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
            have h1' : 1 - Real.cos v ^ 2 = Real.sin v ^ 2 := by linarith only [Real.sin_sq_add_cos_sq v]
            have h2' : 1 - Real.cos αZ ^ 2 = Real.sin αZ ^ 2 := by linarith only [Real.sin_sq_add_cos_sq αZ]
            calc (1 / Real.cos αZ) ^ 2 + (1 / Real.cos v) ^ 2 -
                  2 * (1 / Real.cos αZ) * (1 / Real.cos v) * (Real.cos v * Real.cos αZ + Real.sin v * Real.sin αZ)
                = ((1 - Real.cos v ^ 2) * Real.cos αZ ^ 2 - 2 * Real.sin v * Real.cos αZ * Real.cos v * Real.sin αZ +
                    Real.cos v ^ 2 * (1 - Real.cos αZ ^ 2)) / (Real.cos αZ ^ 2 * Real.cos v ^ 2) := by
                  field_simp [ne_of_gt hcαZ, hcv]; ring
              _ = (Real.sin v * Real.cos αZ - Real.cos v * Real.sin αZ) ^ 2 / (Real.cos αZ ^ 2 * Real.cos v ^ 2) := by
                  rw [h1', h2']; ring
              _ = (Real.sin v / Real.cos v - Real.sin αZ / Real.cos αZ) ^ 2 := by
                  field_simp [ne_of_gt hcαZ, hcv]
          have htan_mono : Real.tan αZ ≤ Real.tan v :=
            Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hαZ_lt⟩ ⟨by linarith [Real.pi_pos], hvpi⟩ (by linarith)
          rw [hsq, Real.sqrt_sq (by linarith)]
        have hF1Y : F1 Y.1 = Real.tan v - v := by unfold F1; rw [← tan_gammaRad hY1]; rfl
        refine ⟨sZ, hsZ_ge1, ?_⟩
        rw [hd1, hd2, hdXY, hF1Z, hF1Y]; linarith
    · -- `a < u` (so `b > v` automatically): `Z` on the tangent segment from `X` to `(1, X.2 - u)` at angle `θ`!
      set αZ := u - a with hαZ_def
      have hαZ_pos : 0 < αZ := by linarith
      have hαZ_lt : αZ < Real.pi / 2 := by linarith
      have hcαZ : 0 < Real.cos αZ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαZ_lt⟩
      set sZ := 1 / Real.cos αZ with hsZ_def
      have hsZ_ge1 : 1 ≤ sZ := (one_le_div hcαZ).mpr (Real.cos_le_one αZ)
      have hgamZ : gammaRad sZ = αZ := by
        unfold gammaRad; rw [hsZ_def, one_div_one_div, Real.arccos_cos hαZ_pos.le (by linarith [Real.pi_pos])]
      have htanZ : √(sZ ^ 2 - 1) = Real.tan αZ := by rw [← hgamZ]; exact (tan_gammaRad hsZ_ge1).symm
      have hF1Z : F1 sZ = Real.tan αZ - αZ := by unfold F1; rw [htanZ, ← hgamZ]; rfl
      have hd2 : dExt (sZ, θ) Y = b + F1 sZ + F1 Y.1 := by
        have hg' : gammaRad sZ + v < |θ - Y.2| := by rw [show θ - Y.2 = b from rfl, abs_of_pos hb0, hgamZ]; linarith
        rw [dExt_eq_wrap (X := (sZ, θ)) (Y := Y) hg', show θ - Y.2 = b from rfl, abs_of_pos hb0]
      have hd1 : dExt X (sZ, θ) = Real.tan u - Real.tan αZ := by
        have hch : |X.2 - θ| ≤ u + gammaRad sZ := by rw [show X.2 - θ = a from rfl, abs_of_pos ha0, hgamZ]; linarith
        rw [dExt_eq_chord (X := X) (Y := (sZ, θ)) hch, show X.2 - θ = a from rfl, abs_of_pos ha0]
        have hXinv : X.1 = 1 / Real.cos u := by rw [cos_gammaRad hX1, one_div_one_div]
        have hcu : Real.cos u ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupi⟩)
        have hsq : X.1 ^ 2 + sZ ^ 2 - 2 * X.1 * sZ * Real.cos a = (Real.tan u - Real.tan αZ) ^ 2 := by
          rw [hsZ_def, hXinv, show a = u - αZ by linarith, Real.cos_sub u αZ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
          have h1' : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by linarith only [Real.sin_sq_add_cos_sq u]
          have h2' : 1 - Real.cos αZ ^ 2 = Real.sin αZ ^ 2 := by linarith only [Real.sin_sq_add_cos_sq αZ]
          calc (1 / Real.cos u) ^ 2 + (1 / Real.cos αZ) ^ 2 -
                2 * (1 / Real.cos u) * (1 / Real.cos αZ) * (Real.cos u * Real.cos αZ + Real.sin u * Real.sin αZ)
              = ((1 - Real.cos u ^ 2) * Real.cos αZ ^ 2 - 2 * Real.sin u * Real.cos αZ * Real.cos u * Real.sin αZ +
                  Real.cos u ^ 2 * (1 - Real.cos αZ ^ 2)) / (Real.cos αZ ^ 2 * Real.cos u ^ 2) := by
                field_simp [ne_of_gt hcαZ, hcu]; ring
            _ = (Real.sin u * Real.cos αZ - Real.cos u * Real.sin αZ) ^ 2 / (Real.cos αZ ^ 2 * Real.cos u ^ 2) := by
                rw [h1', h2']; ring
            _ = (Real.sin u / Real.cos u - Real.sin αZ / Real.cos αZ) ^ 2 := by
                field_simp [ne_of_gt hcαZ, hcu]
        have htan_mono : Real.tan αZ ≤ Real.tan u :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hαZ_lt⟩ ⟨by linarith [Real.pi_pos], hupi⟩ (by linarith)
        rw [hsq, Real.sqrt_sq (by linarith)]
      have hF1X : F1 X.1 = Real.tan u - u := by unfold F1; rw [← tan_gammaRad hX1]; rfl
      refine ⟨sZ, hsZ_ge1, ?_⟩
      rw [hd1, hd2, hdXY, hF1Z, hF1X]; linarith

/-- Monotonicity of `Mfunc` in its first argument: `Mfunc α β ≤ Mfunc (α + Δ) β` for `α, β, Δ ≥ 0`. -/
lemma Mfunc_mono_left {α β Δ : ℝ} (hα : 0 ≤ α) (_hβ : 0 ≤ β) (hΔ : 0 ≤ Δ) :
    Mfunc α β ≤ Mfunc (α + Δ) β := by
  conv_rhs => unfold Mfunc
  refine le_csInf (Mfunc_nonempty (α + Δ) β) ?_
  rintro _ ⟨X, hX, rfl⟩
  suffices h : Mfunc α β - dExt (1, 0) X - distHalfPlaneExt β X ≤ distHalfPlaneExt (-(α + Δ)) X by linarith
  conv_rhs => unfold distHalfPlaneExt distExtSet
  refine le_csInf ⟨dExt X (1, -(α + Δ)), (1, -(α + Δ)), halfPlane_mem_base _, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  rcases le_or_gt (-α) Q.2 with hQge | hQlt
  · have hQ_in : InHalfPlaneExt (-α) Q := by
      refine ⟨hQ.1, ?_, ?_⟩
      · have h1 := (abs_lt.mp hQ.2.1).2
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
      · have h1 := (abs_lt.mp hQ.2.1).2
        have hcos : Real.cos (Q.2 + α + Δ) ≤ Real.cos (Q.2 + α) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
        have hQ2 := hQ.2.2; rw [show Q.2 - -(α + Δ) = Q.2 + α + Δ by ring] at hQ2
        rw [sub_neg_eq_add]; nlinarith only [hcos, hQ2, hQ.1]
    have hM := Mfunc_le_of_witness (u := α) (v := β) hX
    have hd := distHalfPlaneExt_le_of_mem hX hQ_in
    dsimp only; linarith
  · rcases le_or_gt (-α) X.2 with hXge | hXlt
    · obtain ⟨sZ, hsZ, heq⟩ := dExt_crosses_ray hX hQ.1 hQlt.le hXge
      have hZ_in : InHalfPlaneExt (-α) (sZ, -α) := ⟨hsZ, by simp [Real.pi_pos], by simp [hsZ]⟩
      have hM := Mfunc_le_of_witness (u := α) (v := β) hX
      have hd := distHalfPlaneExt_le_of_mem hX hZ_in
      dsimp only; linarith [dExt_nonneg (X := (sZ, -α)) (Y := Q) hsZ hQ.1]
    · obtain ⟨sZ, hsZ, heq⟩ := dExt_crosses_ray (X := (1, 0)) (Y := X) (θ := -α) le_rfl hX hXlt.le (by linarith)
      have hZ_in : InHalfPlaneExt (-α) (sZ, -α) := ⟨hsZ, by simp [Real.pi_pos], by simp [hsZ]⟩
      have hM := Mfunc_le_of_witness (u := α) (v := β) (X := (sZ, -α)) hsZ
      have hd0 : distHalfPlaneExt (-α) (sZ, -α) ≤ 0 := by
        simpa [dExt_self] using distHalfPlaneExt_le_of_mem (θ := -α) (X := (sZ, -α)) hsZ hZ_in
      have htri := distHalfPlaneExt_triangle (θ := β) (X := (sZ, -α)) (Y := X) hsZ hX
      dsimp only; linarith [dExt_nonneg hX hQ.1]

/-- Building Block 1: Pairing 2 when `U.2 ∉ (0, Δ)` (`U.2 ≤ 0 ∨ Δ ≤ U.2`). -/
lemma pairing2_outside_interval {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hU : InOtildeOne U) (hV : InOtildeOne V)
    (hOut : U.2 ≤ 0 ∨ Δ ≤ U.2) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  rcases hOut with hle0 | hgeΔ
  · have hd2 : Δ ≤ dExt (1, Δ) U := by
      have h := abs_angle_sub_le_dExt (X := (1, Δ)) (Y := U) le_rfl hU
      dsimp only at h; rw [abs_of_neg (by linarith)] at h; linarith
    have htri : dExt (1, 0) V ≤ dExt (1, 0) U + dExt U V := dExt_triangle le_rfl hU hV
    have hM := Mfunc_le_of_witness (u := α) (v := Δ + β) hV
    have hmono : Mfunc α β ≤ Mfunc α (Δ + β) := by
      rw [Mfunc_symm α β, Mfunc_symm α (Δ + β), add_comm Δ β]
      exact Mfunc_mono_left hβ0 hα0 hΔ.le
    have h54 := thm_5_4_single_attach α β hα0 hβ0
    unfold pairing2Len; linarith
  · have hd1 : Δ ≤ dExt (1, 0) U := by
      have h := abs_angle_sub_le_dExt (X := (1, 0)) (Y := U) le_rfl hU
      dsimp only at h; rw [sub_zero, abs_of_pos (by linarith)] at h; linarith
    have htri : dExt (1, Δ) V ≤ dExt (1, Δ) U + dExt U V := dExt_triangle le_rfl hU hV
    have hshift1 : dExt (1, 0) (V.1, V.2 - Δ) = dExt (1, Δ) V := by
      have := dExt_shift (1, 0) (V.1, V.2 - Δ) Δ
      simpa [zero_add, sub_add_cancel] using this.symm
    have hshift2 : distHalfPlaneExt (-(α + Δ)) (V.1, V.2 - Δ) = distHalfPlaneExt (-α) V := by
      have := distHalfPlaneExt_shift (-(α + Δ)) Δ (V.1, V.2 - Δ)
      simpa [show -(α + Δ) + Δ = -α by ring, sub_add_cancel] using this.symm
    have hshift3 : distHalfPlaneExt β (V.1, V.2 - Δ) = distHalfPlaneExt (Δ + β) V := by
      have := distHalfPlaneExt_shift β Δ (V.1, V.2 - Δ)
      simpa [add_comm β Δ, sub_add_cancel] using this.symm
    have hM := Mfunc_le_of_witness (u := α + Δ) (v := β) (X := (V.1, V.2 - Δ)) hV
    rw [hshift1, hshift2, hshift3] at hM
    have hmono := Mfunc_mono_left hα0 hβ0 hΔ.le
    have h54 := thm_5_4_single_attach α β hα0 hβ0
    unfold pairing2Len; linarith

/-! ### 2. Building Block 2: Drop-One-Side Bound and Sharp `LambdaExact` on `(0, 0.31]` -/

/-- Drop-one-side bound: `d((1, 0), X) + F1 X.1 + X.2 + distHalfPlaneExt β X ≤ pairing2Len Δ α β U V - Δ`
    at `X = (V.1, V.2 - Δ)`? More directly, at `X = (U.1, U.2 - Δ)`! -/
lemma pairing2_drop_left {Δ α β : ℝ} {U V : ℝ × ℝ}
    (_hΔ : 0 < Δ) (hU : InOtildeOne U) (hV : InOtildeOne V) :
    dExt (1, 0) (U.1, U.2 - Δ) + F1 U.1 + (U.2 - Δ) + distHalfPlaneExt β (U.1, U.2 - Δ) ≤
      pairing2Len Δ α β U V - Δ := by
  have hd1 : F1 U.1 + U.2 ≤ dExt (1, 0) U := by
    have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
    unfold phiPlus1 at h; rw [F1_one] at h; linarith
  have hsh1 : dExt (1, 0) (U.1, U.2 - Δ) = dExt (1, Δ) U := by
    have := dExt_shift (1, 0) (U.1, U.2 - Δ) Δ
    simpa [zero_add, sub_add_cancel] using this.symm
  have hsh2 : distHalfPlaneExt β (U.1, U.2 - Δ) = distHalfPlaneExt (Δ + β) U := by
    have := distHalfPlaneExt_shift β Δ (U.1, U.2 - Δ)
    simpa [add_comm β Δ, sub_add_cancel] using this.symm
  have htri : distHalfPlaneExt (Δ + β) U ≤ dExt U V + distHalfPlaneExt (Δ + β) V :=
    distHalfPlaneExt_triangle hU hV
  have hnn := distHalfPlaneExt_nonneg (θ := -α) hV
  unfold pairing2Len; linarith

lemma pairing2_ge_LambdaTilde_right {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) (hU : InOtildeOne U) (hV : InOtildeOne V) :
    LambdaTilde β ≤ pairing2Len Δ α β U V - Δ := by
  have hdrop := pairing2_drop_left (α := α) (β := β) hΔ hU hV
  have hJ := J_pol_ge_LambdaTilde hβ0 hβpi (X := (U.1, U.2 - Δ)) hU
  dsimp only at hJ; linarith [F1_nonneg hU]

private lemma F1_ge_717_mul {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 10) :
    (717 / 1000 : ℝ) * a * √a ≤ F1 (1 + a) := by
  let f : ℝ → ℝ := fun x => F1 (1 + x) - (717 / 1000 : ℝ) * x * √x
  have hf0 : f 0 = 0 := by dsimp [f]; rw [add_zero, F1_one]; simp
  rcases eq_or_lt_of_le ha0 with rfl | hlt
  · rw [add_zero, F1_one]; simp
  have hcont : ContinuousOn f (Set.Icc 0 a) := by
    refine (continuousOn_F1.comp (continuousOn_const.add continuousOn_id) (fun x hx => by simp; linarith [hx.1])).sub ?_
    exact (continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt f (√((1 + x) ^ 2 - 1) / (1 + x) - (3 / 2 : ℝ) * (717 / 1000 : ℝ) * √x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => F1 (1 + t)) (√((1 + x) ^ 2 - 1) / (1 + x)) x := by
      change HasDerivAt (F1 ∘ fun t : ℝ => 1 + t) _ x
      simpa using (hasDerivAt_F1 (by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 1)
    have hrt : HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
      have h := Real.hasDerivAt_sqrt (ne_of_gt hx.1)
      convert h using 1
    have h2 : HasDerivAt (fun t : ℝ => (717 / 1000 : ℝ) * t * √t) ((3 / 2 : ℝ) * (717 / 1000 : ℝ) * √x) x := by
      have hm := ((hasDerivAt_id' x).const_mul (717 / 1000 : ℝ)).mul hrt
      convert hm using 1
      have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
      have hne : √x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.1)
      field_simp; nlinarith only [hsq]
    exact h1.sub h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
  have hc0 : 0 < c := hc.1
  have hrt_c : 0 < √c := Real.sqrt_pos.mpr hc0
  have hsq_eq : √((1 + c) ^ 2 - 1) = √c * √(2 + c) := by
    rw [← Real.sqrt_mul hc0.le]; congr 1; ring
  have hrt2 : (1414 / 1000 : ℝ) < √(2 + c) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hder : 0 ≤ √((1 + c) ^ 2 - 1) / (1 + c) - (3 / 2 : ℝ) * (717 / 1000 : ℝ) * √c := by
    rw [hsq_eq, sub_nonneg, le_div_iff₀ (by linarith)]
    have hc_le : 1 + c ≤ 12 / 10 := by linarith [hc.2]
    nlinarith only [hrt2, hc_le, hrt_c]
  rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hlt)] at hslope
  dsimp [f] at hslope; nlinarith only [hslope, hder, hlt]

private lemma arctan_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x => x - Real.arctan x)
    (f' := fun x => 1 - 1 / (1 + x ^ 2)) ht (by simp)
    (fun x _ => (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x))
    (fun x _ => by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [sq_nonneg x])
  linarith

/-- Sharp `LambdaExact` lower bound on `u ∈ (0, 0.31]` (TeX Eq. `eq:sharp-lambda`). -/
lemma LambdaExact_ge_sharp {u : ℝ} {X : ℝ × ℝ}
    (hu0 : 0 < u) (hu : u ≤ 31 / 100) (hX : InOtildeOne X) :
    min ((230 / 100 : ℝ) * Real.sin u * (1 - Real.cos u)) ((62 / 100 : ℝ) * (1 - Real.cos u)) ≤
      dExt (1, 0) X + F1 X.1 + X.2 + distHalfPlaneExt u X := by
  have hX1 : 1 ≤ X.1 := hX
  have h1cu : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  rcases le_or_gt 0 X.2 with hφ0 | hφneg
  · have hlin := distHalfPlaneExt_ge_linear (θ := u) (X := (1, 0)) le_rfl
    rw [zero_sub, Real.cos_neg, one_mul] at hlin
    have htri := distHalfPlaneExt_triangle (θ := u) (X := (1, 0)) (Y := X) le_rfl hX
    exact le_trans (min_le_right _ _) (by linarith [F1_nonneg hX1])
  · rcases le_or_gt X.2 (-gammaRad X.1) with hle_gam | hgt_gam
    · -- `X.2 ≤ -γ(X.1)`: `d((1,0), X) + X.2 ≥ 0` and `1 - cos u ≤ distHalfPlaneExt u X`!
      have hd0 : -X.2 ≤ dExt (1, 0) X := by
        have h := abs_angle_sub_le_dExt (X := (1, 0)) (Y := X) le_rfl hX
        dsimp only at h; rw [sub_zero, abs_of_neg hφneg] at h; exact h
      have hHv : 1 - Real.cos u ≤ distHalfPlaneExt u X := by
        rcases eq_or_lt_of_le hle_gam with heq | hlt
        · have hlin := distHalfPlaneExt_ge_linear (θ := u) hX
          rw [Real.cos_sub, heq, Real.cos_neg, Real.sin_neg, cos_gammaRad hX1, sin_gammaRad hX1] at hlin
          have h1 : X.1 * (1 / X.1 * Real.cos u + -(√(X.1 ^ 2 - 1) / X.1) * Real.sin u) =
              Real.cos u - √(X.1 ^ 2 - 1) * Real.sin u := by field_simp [show X.1 ≠ 0 by linarith]; ring
          have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith [Real.pi_gt_three])
          have hrt : 0 ≤ √(X.1 ^ 2 - 1) * Real.sin u := mul_nonneg (Real.sqrt_nonneg _) hsu
          linarith
        · rcases le_or_gt (-(Real.pi / 2)) X.2 with hge | hlt2
          · have hlin := distHalfPlaneExt_ge_linear (θ := u) hX
            have hcos_lt : Real.cos X.2 < 1 / X.1 := by
              rw [← cos_gammaRad hX1, ← Real.cos_neg X.2]
              exact Real.strictAntiOn_cos ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
                ⟨by linarith [gammaRad_nonneg X.1], by linarith [Real.pi_pos]⟩ (by linarith)
            have hXcos : X.1 * Real.cos X.2 < 1 := by
              have := mul_lt_mul_of_pos_left hcos_lt (by linarith : 0 < X.1)
              rwa [mul_one_div_cancel (by linarith : X.1 ≠ 0)] at this
            have hXsin : X.1 * Real.sin X.2 ≤ 0 := by
              have hs : Real.sin X.2 ≤ 0 := by
                have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -X.2) (by linarith) (by linarith [Real.pi_pos])
                rw [Real.sin_neg] at this; linarith
              nlinarith only [hs, hX1]
            have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
            have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith [Real.pi_gt_three])
            rw [Real.cos_sub] at hlin
            have hrew : X.1 * (Real.cos X.2 * Real.cos u + Real.sin X.2 * Real.sin u) =
                (X.1 * Real.cos X.2) * Real.cos u + (X.1 * Real.sin X.2) * Real.sin u := by ring
            nlinarith only [hlin, hrew, hXcos, hXsin, hcu, hsu]
          · unfold distHalfPlaneExt distExtSet
            refine le_csInf ⟨dExt X (1, u), (1, u), halfPlane_mem_base u, rfl⟩ ?_
            rintro _ ⟨Q, hQ, rfl⟩
            have hQφ : u - Real.pi / 2 < Q.2 := by linarith [(abs_lt.mp hQ.2.1).1]
            by_cases hwrap : |X.2 - Q.2| ≤ gammaRad X.1 + gammaRad Q.1
            · dsimp only
              have hlt_pi : Q.2 - X.2 < Real.pi := by
                have h1 : Q.2 - X.2 ≤ gammaRad X.1 + gammaRad Q.1 := by
                  rw [abs_sub_comm, abs_of_pos (by linarith)] at hwrap; exact hwrap
                linarith [gammaRad_lt_half_pi hX1, gammaRad_lt_half_pi hQ.1]
              have hcos_neg : Real.cos (X.2 - u) < 0 := by
                rw [← Real.cos_neg, neg_sub]
                exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
              have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              have hlin : 1 - X.1 * Real.cos (X.2 - u) ≤ dExt X Q := by
                have heuc := euclid_le_dExt hX hQ.1
                set dx := (projExt Q).re - (projExt X).re with hdx_def
                set dy := (projExt Q).im - (projExt X).im with hdy_def
                have hdot : dx * Real.cos u + dy * Real.sin u = Q.1 * Real.cos (Q.2 - u) - X.1 * Real.cos (X.2 - u) := by
                  rw [hdx_def, hdy_def, projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_sub Q.2 u, Real.cos_sub X.2 u]; ring
                have hcs : (dx * Real.cos u + dy * Real.sin u) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
                  have := sq_nonneg (dx * Real.sin u - dy * Real.cos u); nlinarith [Real.sin_sq_add_cos_sq u]
                have hnsq : dist (projExt X) (projExt Q) ^ 2 = dx ^ 2 + dy ^ 2 := by
                  rw [dist_eq_norm, norm_sub_rev, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← hdx_def, ← hdy_def]; ring
                have hle : dx * Real.cos u + dy * Real.sin u ≤ dist (projExt X) (projExt Q) := by
                  nlinarith only [hcs, hnsq, dist_nonneg (x := projExt X) (y := projExt Q)]
                linarith [hQ.2.2]
              nlinarith only [hlin, hX1, hcos_neg, hcu]
            · dsimp only
              rw [dExt_eq_wrap (X := X) (Y := Q) (lt_of_not_ge hwrap), abs_sub_comm, abs_of_pos (by linarith)]
              have hpsi := psiPlus1_le_on_halfPlane hQ; unfold psiPlus1 at hpsi
              have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              linarith [F1_nonneg hX1]
      exact le_trans (min_le_right _ _) (by linarith [F1_nonneg hX1])
    · -- `-γ(X.1) < X.2 < 0`: `x = 1 + a > 1`, `y = -b < 0`!
      set a := X.1 * Real.cos X.2 - 1 with ha_def
      set b := -(X.1 * Real.sin X.2) with hb_def
      have ha_pos : 0 < a := by
        have hcos_gt : 1 / X.1 < Real.cos X.2 := by
          rw [← cos_gammaRad hX1, ← Real.cos_neg X.2]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩
            ⟨gammaRad_nonneg X.1, by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos]⟩ (by linarith)
        have h1 := mul_lt_mul_of_pos_left hcos_gt (by linarith : 0 < X.1)
        rw [mul_one_div_cancel (by linarith : X.1 ≠ 0)] at h1; linarith
      have hb_pos : 0 < b := by
        have hs : 0 < Real.sin (-X.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [gammaRad_lt_half_pi hX1, Real.pi_pos])
        rw [Real.sin_neg] at hs; rw [hb_def]; nlinarith only [hs, hX1]
      have hd0 : -X.2 ≤ dExt (1, 0) X := by
        have h := abs_angle_sub_le_dExt (X := (1, 0)) (Y := X) le_rfl hX
        dsimp only at h; rw [sub_zero, abs_of_neg hφneg] at h; exact h
      have h62_ub : (62 / 100 : ℝ) * (1 - Real.cos u) ≤ 3 / 100 := by
        have h1 := one_sub_sq_div_two_le_cos hu0.le
        nlinarith only [h1, hu0, hu]
      rcases le_or_gt ((62 / 100 : ℝ) * (1 - Real.cos u)) (distHalfPlaneExt u X) with hd_big | hd_sm
      · exact le_trans (min_le_right _ _) (by linarith [F1_nonneg hX1])
      rcases lt_or_ge (2 / 10 : ℝ) a with ha_big | ha_le
      · have hs_gt : (12 / 10 : ℝ) < X.1 := by nlinarith only [ha_def, ha_big, Real.cos_le_one X.2, hX1]
        have hF_gt : (3 / 100 : ℝ) < F1 X.1 := by
          have hm := monotoneOn_F1 (by norm_num : (12 / 10 : ℝ) ∈ Set.Ici 1) hX1 hs_gt.le
          have h1 := F1_ge_717_mul (a := 2 / 10) (by norm_num) le_rfl
          have hrt : (4 / 10 : ℝ) < √(2 / 10) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          rw [show (1 : ℝ) + 2 / 10 = 12 / 10 by norm_num] at h1
          nlinarith only [hm, h1, hrt]
        exact le_trans (min_le_right _ _) (by linarith [distHalfPlaneExt_nonneg (θ := u) hX])
      rcases lt_or_ge (1 / 2 : ℝ) b with hb_big | hb_le
      · have hs_gt : √(5 / 4) < X.1 := by
          rw [Real.sqrt_lt' (by linarith)]
          have hsq : X.1 ^ 2 = (1 + a) ^ 2 + b ^ 2 := by
            rw [show 1 + a = X.1 * Real.cos X.2 by linarith, hb_def]
            have h1 := Real.sin_sq_add_cos_sq X.2
            nlinarith only [h1]
          nlinarith only [hsq, ha_pos, hb_big]
        have hF_gt : (3 / 100 : ℝ) < F1 X.1 := by
          have h54 : 1 ≤ √(5 / 4) := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
          have hm := monotoneOn_F1 h54 hX1 hs_gt.le
          have h54_eq : √(5 / 4) = √(1 + (1 / 2) ^ 2) := by norm_num
          have hF54 : F1 (√(5 / 4)) = 1 / 2 - Real.arctan (1 / 2) := by
            rw [h54_eq, F1_sqrt_one_add_sq (by norm_num)]
          have hat : Real.arctan (1 / 2) < 93 / 200 := by
            rw [show (93 / 200 : ℝ) = Real.arctan (Real.tan (93 / 200)) from
              (Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm]
            apply Real.arctan_strictMono; rw [Real.tan_eq_sin_div_cos]
            have hs := poly7_le_sin (x := (93 / 200 : ℝ)) (by norm_num)
            have hc := cos_le_poly8 (x := (93 / 200 : ℝ)) (by norm_num)
            have hc0 : 0 < Real.cos (93 / 200 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
            norm_num at hs hc; rw [lt_div_iff₀ hc0]; linarith
          linarith
        exact le_trans (min_le_right _ _) (by linarith [distHalfPlaneExt_nonneg (θ := u) hX])
      · -- Remaining box: `0 < a ≤ 0.20`, `0 < b ≤ 0.50`, `distHalfPlaneExt u X < 0.62 (1 - cos u)`!
        refine le_trans (min_le_left _ _) ?_
        set su := Real.sin u with hsu_def
        have hsu_pos : 0 < su := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_gt_three])
        have hsu_le : su ≤ 31 / 100 := le_trans (sin_le_self_nonneg hu0.le) hu
        have hcu_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        have hcu_le1 : Real.cos u ≤ 1 := Real.cos_le_one u
        have hlin_u : 1 - (1 + a) * Real.cos u + b * su ≤ distHalfPlaneExt u X := by
          have h := distHalfPlaneExt_ge_linear (θ := u) hX
          rw [Real.cos_sub] at h
          have hrew : X.1 * (Real.cos X.2 * Real.cos u + Real.sin X.2 * su) = (1 + a) * Real.cos u - b * su := by
            rw [ha_def, hb_def]; ring
          linarith
        have ha_lb : (19 / 100 : ℝ) * su ^ 2 + b * su ≤ a := by
          have h1 : (38 / 100 : ℝ) * (1 - Real.cos u) + b * su < a * Real.cos u := by linarith
          have h2 : su ^ 2 / 2 ≤ 1 - Real.cos u := by
            have hpyth : su ^ 2 = (1 - Real.cos u) * (1 + Real.cos u) := by
              have := Real.sin_sq_add_cos_sq u; nlinarith only [this, hsu_def]
            nlinarith only [hpyth, hcu_le1, h1cu]
          nlinarith only [h1, h2, hcu_pos, hcu_le1, ha_pos]
        have hX2_eq : -X.2 = Real.arctan (b / (1 + a)) := by
          have htan : Real.tan (-X.2) = b / (1 + a) := by
            rw [Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg, hb_def, show 1 + a = X.1 * Real.cos X.2 by linarith]
            field_simp [show X.1 ≠ 0 by linarith, show Real.cos X.2 ≠ 0 by nlinarith only [ha_pos, ha_def, hX1]]
          rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [gammaRad_lt_half_pi hX1])]
        have hangle_gap : (5 / 6 : ℝ) * a * b ≤ b + X.2 := by
          have h1 : -X.2 ≤ b / (1 + a) := by rw [hX2_eq]; exact arctan_le_self_nonneg (by positivity)
          have h2 : b - b / (1 + a) = a * b / (1 + a) := by field_simp [show 1 + a ≠ 0 by linarith]; ring
          have h3 : (5 / 6 : ℝ) * a * b ≤ a * b / (1 + a) := by
            have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
            rw [le_div_iff₀ (by linarith)]; nlinarith only [hab_pos, ha_le]
          linarith
        have hF_lb : (717 / 1000 : ℝ) * a * √a ≤ F1 X.1 := by
          have hs_ge : 1 + a ≤ X.1 := by nlinarith only [ha_def, Real.cos_le_one X.2, hX1]
          exact le_trans (F1_ge_717_mul ha_pos.le ha_le) (monotoneOn_F1 (show (1 : ℝ) ≤ 1 + a by linarith) hX1 hs_ge)
        -- Cauchy–Schwarz on `dExt (1, 0) X ≥ √(a² + b²)` with `v = (lam cos u, 1 - lam sin u)`, `lam = 230/100 * su`!
        set lam := (230 / 100 : ℝ) * su with hlam_def
        have hlam0 : 0 ≤ lam := by positivity
        have hlam1 : lam ≤ 1 := by linarith
        have hnorm_v : (lam * Real.cos u) ^ 2 + (1 - lam * su) ^ 2 ≤ (1 + (345 / 1000 : ℝ) * su ^ 2) ^ 2 := by
          have h1 : (lam * Real.cos u) ^ 2 + (1 - lam * su) ^ 2 = 1 + (69 / 100 : ℝ) * su ^ 2 := by
            rw [hlam_def]
            have hpyth := Real.sin_sq_add_cos_sq u
            calc (230 / 100 * su * Real.cos u) ^ 2 + (1 - 230 / 100 * su * su) ^ 2
                = 1 - 460 / 100 * su ^ 2 + (230 / 100) ^ 2 * su ^ 2 * (su ^ 2 + Real.cos u ^ 2) := by ring
              _ = 1 - 460 / 100 * su ^ 2 + (230 / 100) ^ 2 * su ^ 2 * 1 := by rw [hsu_def, hpyth]
              _ = 1 + 69 / 100 * su ^ 2 := by ring
          rw [h1]; nlinarith only [sq_nonneg (su ^ 2)]
        have hcs_euc : a * (lam * Real.cos u) + b * (1 - lam * su) ≤
            (1 + (345 / 1000 : ℝ) * su ^ 2) * dExt (1, 0) X := by
          have heuc : dist (projExt (1, 0)) (projExt X) ≤ dExt (1, 0) X := euclid_le_dExt le_rfl hX
          have hdsq : dist (projExt (1, 0)) (projExt X) ^ 2 = a ^ 2 + b ^ 2 := by
            rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
                show X.1 * Real.cos X.2 = 1 + a by linarith, show X.1 * Real.sin X.2 = -b by linarith]; ring
          have hcs : (a * (lam * Real.cos u) + b * (1 - lam * su)) ^ 2 ≤
              (a ^ 2 + b ^ 2) * ((lam * Real.cos u) ^ 2 + (1 - lam * su) ^ 2) := by
            have := sq_nonneg (a * (1 - lam * su) - b * (lam * Real.cos u)); nlinarith only [this]
          have hsq : (a * (lam * Real.cos u) + b * (1 - lam * su)) ^ 2 ≤
              ((1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X)) ^ 2 := by
            rw [mul_pow, hdsq]; nlinarith only [hcs, hnorm_v, sq_nonneg a, sq_nonneg b]
          have hrhs_nn : 0 ≤ (1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X) :=
            mul_nonneg (by positivity) dist_nonneg
          have hle1 : a * (lam * Real.cos u) + b * (1 - lam * su) ≤
              (1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X) := by
            nlinarith only [hsq, hrhs_nn]
          nlinarith only [hle1, heuc, sq_nonneg su]
        have hd_le_ab : dExt (1, 0) X ≤ dExt (1, 0) X := le_rfl
        -- Wait: we need `dist (projExt (1, 0)) (projExt X) ≤ a + b` BEFORE replacing `dist` by `dExt (1, 0) X`!
        have hcs_ab : a * (lam * Real.cos u) + b * (1 - lam * su) - (345 / 1000 : ℝ) * su ^ 2 * (a + b) ≤ dExt (1, 0) X := by
          have heuc : dist (projExt (1, 0)) (projExt X) ≤ dExt (1, 0) X := euclid_le_dExt le_rfl hX
          have hdsq : dist (projExt (1, 0)) (projExt X) ^ 2 = a ^ 2 + b ^ 2 := by
            rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                projExt_re, projExt_re, projExt_im, projExt_im, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
                show X.1 * Real.cos X.2 = 1 + a by linarith, show X.1 * Real.sin X.2 = -b by linarith]; ring
          have hd_ab : dist (projExt (1, 0)) (projExt X) ≤ a + b := by
            nlinarith only [hdsq, ha_pos, hb_pos, dist_nonneg (x := projExt (1, 0)) (y := projExt X)]
          have hcs : (a * (lam * Real.cos u) + b * (1 - lam * su)) ^ 2 ≤
              (a ^ 2 + b ^ 2) * ((lam * Real.cos u) ^ 2 + (1 - lam * su) ^ 2) := by
            have := sq_nonneg (a * (1 - lam * su) - b * (lam * Real.cos u)); nlinarith only [this]
          have hsq : (a * (lam * Real.cos u) + b * (1 - lam * su)) ^ 2 ≤
              ((1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X)) ^ 2 := by
            rw [mul_pow, hdsq]; nlinarith only [hcs, hnorm_v, sq_nonneg a, sq_nonneg b]
          have hrhs_nn : 0 ≤ (1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X) :=
            mul_nonneg (by positivity) dist_nonneg
          have hle1 : a * (lam * Real.cos u) + b * (1 - lam * su) ≤
              (1 + (345 / 1000 : ℝ) * su ^ 2) * dist (projExt (1, 0)) (projExt X) := by
            nlinarith only [hsq, hrhs_nn]
          nlinarith only [hle1, hd_ab, heuc, sq_nonneg su]
        have hmul_u : lam * (1 - (1 + a) * Real.cos u + b * su) ≤ distHalfPlaneExt u X := by
          have hnn := distHalfPlaneExt_nonneg (θ := u) hX
          nlinarith only [hlam0, hlam1, hlin_u, hnn]
        -- Finish: `0.717 a^(3/2) + (5/6) a b - 0.345 su² (a + b) ≥ 0`!
        have hrta_ge : (435 / 1000 : ℝ) * su ≤ √a := by
          rw [Real.le_sqrt (by positivity) ha_pos.le]
          have hb_su : 0 ≤ b * su := mul_nonneg hb_pos.le hsu_pos.le
          nlinarith only [ha_lb, hb_su, sq_nonneg su]
        have hF_lin : (204 / 1000 : ℝ) * su * a ≤ (717 / 1000 : ℝ) * a * √a - (345 / 1000 : ℝ) * su ^ 2 * a := by
          have h1 : (717 / 1000 : ℝ) * (435 / 1000 : ℝ) * su - (345 / 1000 : ℝ) * su ^ 2 ≥ (204 / 1000 : ℝ) * su := by
            nlinarith only [hsu_pos, hsu_le]
          nlinarith only [hrta_ge, h1, ha_pos]
        have hrem_nn : 0 ≤ (204 / 1000 : ℝ) * su * a + (5 / 6 : ℝ) * a * b - (345 / 1000 : ℝ) * su ^ 2 * b := by
          have h1 : (204 / 1000 : ℝ) * su * ((19 / 100 : ℝ) * su ^ 2 + b * su) ≤ (204 / 1000 : ℝ) * su * a := by
            nlinarith only [ha_lb, hsu_pos]
          have h2 : (5 / 6 : ℝ) * ((19 / 100 : ℝ) * su ^ 2 + b * su) * b ≤ (5 / 6 : ℝ) * a * b := by
            nlinarith only [ha_lb, hb_pos]
          have hpos1 : 0 ≤ su ^ 3 := by positivity
          have hpos2 : 0 ≤ su * b ^ 2 := by positivity
          have hpos3 : 0 ≤ su ^ 2 * b := by positivity
          nlinarith only [h1, h2, hpos1, hpos2, hpos3]
        have hident : lam * (1 - (1 + a) * Real.cos u + b * su) + (a * (lam * Real.cos u) + b * (1 - lam * su)) =
            lam * (1 - Real.cos u) + b := by ring
        linarith only [hcs_ab, hmul_u, hident, hangle_gap, hF_lb, hF_lin, hrem_nn, hlam_def]

/-! ### 3. Building Block 3: Radial Cost `Q(h)`, Minkowski Bound, and `2 F1 s - (s - 1)` -/

lemma pairing2_Q_bound {Δ α β : ℝ} {U V : ℝ × ℝ}
    (_hΔ : 0 < Δ) (hU : InOtildeOne U) (hV : InOtildeOne V)
    (_hU1 : 0 < U.2) (_hU2 : U.2 < Δ) :
    let h := U.1 - 1
    let Δ1 := U.2
    let Δ2 := Δ - U.2
    let S1 := 2 * |Real.sin (Δ1 / 2)|
    let S2 := 2 * |Real.sin (Δ2 / 2)|
    let XM := Mfunc (α + Δ1) (β + Δ2)
    √(h ^ 2 + (1 + h) * S1 ^ 2) + √(h ^ 2 + (1 + h) * S2 ^ 2) + max 0 (XM - h) ≤
      pairing2Len Δ α β U V := by
  intro h Δ1 Δ2 S1 S2 XM
  have h1 : √(h ^ 2 + (1 + h) * S1 ^ 2) ≤ dExt (1, 0) U := by
    have heuc := euclid_le_dExt (X := (1, 0)) (Y := U) le_rfl hU
    have hsq : dist (projExt (1, 0)) (projExt U) ^ 2 = h ^ 2 + (1 + h) * S1 ^ 2 := by
      rw [dist_eq_norm, norm_sub_projExt_sq (1, 0) U, zero_sub, Real.cos_neg]
      have hcos : 1 - Real.cos Δ1 = 2 * Real.sin (Δ1 / 2) ^ 2 := by
        conv_lhs => rw [show Δ1 = 2 * (Δ1 / 2) by ring, Real.cos_two_mul]
        linarith only [Real.sin_sq_add_cos_sq (Δ1 / 2)]
      dsimp [h, S1, Δ1]; rw [mul_pow, sq_abs]
      nlinarith only [hcos]
    rw [← hsq, Real.sqrt_sq dist_nonneg]; exact heuc
  have h2 : √(h ^ 2 + (1 + h) * S2 ^ 2) ≤ dExt (1, Δ) U := by
    have heuc := euclid_le_dExt (X := (1, Δ)) (Y := U) le_rfl hU
    have hsq : dist (projExt (1, Δ)) (projExt U) ^ 2 = h ^ 2 + (1 + h) * S2 ^ 2 := by
      rw [dist_eq_norm, norm_sub_projExt_sq (1, Δ) U]
      have hcos : 1 - Real.cos Δ2 = 2 * Real.sin (Δ2 / 2) ^ 2 := by
        conv_lhs => rw [show Δ2 = 2 * (Δ2 / 2) by ring, Real.cos_two_mul]
        linarith only [Real.sin_sq_add_cos_sq (Δ2 / 2)]
      dsimp [h, S2, Δ2]; rw [mul_pow, sq_abs]
      nlinarith only [hcos]
    rw [← hsq, Real.sqrt_sq dist_nonneg]; exact heuc
  have h3 : max 0 (XM - h) ≤ dExt U V + distHalfPlaneExt (-α) V + distHalfPlaneExt (Δ + β) V := by
    refine max_le (by linarith [dExt_nonneg hU hV, distHalfPlaneExt_nonneg (θ := -α) hV, distHalfPlaneExt_nonneg (θ := Δ + β) hV]) ?_
    set V' : ℝ × ℝ := (V.1, V.2 - Δ1)
    have hM := Mfunc_le_of_witness (u := α + Δ1) (v := β + Δ2) (X := V') hV
    have hdU : dExt (1, 0) (U.1, 0) = h := by
      have hU1' : 1 ≤ U.1 := hU
      have hch : |(0 : ℝ) - 0| ≤ gammaRad 1 + gammaRad U.1 := by
        rw [sub_self, abs_zero]; linarith [gammaRad_nonneg 1, gammaRad_nonneg U.1]
      rw [dExt_eq_chord (X := (1, 0)) (Y := (U.1, 0)) hch]; simp only [sub_self, abs_zero, Real.cos_zero]
      rw [show (1 : ℝ) ^ 2 + U.1 ^ 2 - 2 * 1 * U.1 * 1 = h ^ 2 by dsimp [h]; ring, Real.sqrt_sq (by dsimp [h]; linarith)]
    have htri : dExt (1, 0) V' ≤ h + dExt (U.1, 0) V' := by
      rw [← hdU]; exact dExt_triangle le_rfl hU hV
    have hshUV : dExt (U.1, 0) V' = dExt U V := by
      have := dExt_shift (U.1, 0) V' Δ1
      simpa [V', Δ1, zero_add, sub_add_cancel] using this.symm
    have hshL : distHalfPlaneExt (-(α + Δ1)) V' = distHalfPlaneExt (-α) V := by
      have := distHalfPlaneExt_shift (-(α + Δ1)) Δ1 V'
      simpa [V', show -(α + Δ1) + Δ1 = -α by ring, sub_add_cancel] using this.symm
    have hshR : distHalfPlaneExt (β + Δ2) V' = distHalfPlaneExt (Δ + β) V := by
      have := distHalfPlaneExt_shift (β + Δ2) Δ1 V'
      simpa [V', Δ1, Δ2, show β + (Δ - U.2) + U.2 = Δ + β by ring, sub_add_cancel] using this.symm
    rw [hshUV] at htri; rw [hshL, hshR] at hM; dsimp [XM]; linarith
  unfold pairing2Len; linarith

lemma minkowski_sqrt_bound {h S1 S2 : ℝ} (hh : 0 ≤ h) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) :
    √(4 * h ^ 2 + (1 + h) * (S1 + S2) ^ 2) ≤
      √(h ^ 2 + (1 + h) * S1 ^ 2) + √(h ^ 2 + (1 + h) * S2 ^ 2) := by
  have ha : 0 ≤ h ^ 2 + (1 + h) * S1 ^ 2 := by positivity
  have hb : 0 ≤ h ^ 2 + (1 + h) * S2 ^ 2 := by positivity
  have hmid : h ^ 2 + (1 + h) * (S1 * S2) ≤ √(h ^ 2 + (1 + h) * S1 ^ 2) * √(h ^ 2 + (1 + h) * S2 ^ 2) := by
    rw [← Real.sqrt_mul ha, Real.le_sqrt (by positivity) (by positivity)]
    have hid : (h ^ 2 + (1 + h) * S1 ^ 2) * (h ^ 2 + (1 + h) * S2 ^ 2) - (h ^ 2 + (1 + h) * (S1 * S2)) ^ 2 =
        h ^ 2 * (1 + h) * (S1 - S2) ^ 2 := by ring
    have hpos : 0 ≤ h ^ 2 * (1 + h) * (S1 - S2) ^ 2 := by positivity
    linarith
  have hsq : 4 * h ^ 2 + (1 + h) * (S1 + S2) ^ 2 ≤ (√(h ^ 2 + (1 + h) * S1 ^ 2) + √(h ^ 2 + (1 + h) * S2 ^ 2)) ^ 2 := by
    conv_rhs => rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma two_F1_sub_ge {s : ℝ} (hs : 1 ≤ s) : -(Real.pi / 3 - 1) ≤ 2 * F1 s - (s - 1) := by
  set s0 := 2 / √3 with hs0_def
  have hrt3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs0_gt1 : 1 < s0 := by rw [hs0_def, one_lt_div hrt3, Real.sqrt_lt' (by norm_num)]; norm_num
  have hgam0 : gammaRad s0 = Real.pi / 6 := by
    unfold gammaRad; rw [hs0_def, one_div_div, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hrt0 : √(s0 ^ 2 - 1) = 1 / √3 := by
    have hsq : s0 ^ 2 - 1 = (1 / √3) ^ 2 := by
      rw [hs0_def, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hval0 : 2 * F1 s0 - (s0 - 1) = -(Real.pi / 3 - 1) := by
    unfold F1; rw [hrt0, show Real.arccos (1 / s0) = gammaRad s0 from rfl, hgam0, hs0_def]
    field_simp [ne_of_gt hrt3]; ring
  rw [← hval0]
  let g : ℝ → ℝ := fun x => 2 * F1 x - (x - 1)
  have hcont : ContinuousOn g (Set.Ici 1) := (continuousOn_const.mul continuousOn_F1).sub (continuousOn_id.sub continuousOn_const)
  have hdiff : ∀ x : ℝ, 1 < x → HasDerivAt g (2 * (√(x ^ 2 - 1) / x) - 1) x := fun x hx =>
    ((hasDerivAt_F1 hx).const_mul 2).sub ((hasDerivAt_id' x).sub_const 1)
  have hratio0 : √(s0 ^ 2 - 1) / s0 = 1 / 2 := by rw [hrt0, hs0_def]; field_simp [ne_of_gt hrt3]
  rcases lt_trichotomy s s0 with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
      (hcont.mono (fun y hy => le_trans hs hy.1)) (fun y hy => hdiff y (lt_of_le_of_lt hs hy.1))
    have hc1 : 1 < c := lt_of_le_of_lt hs hc.1
    have hmono : √(c ^ 2 - 1) / c ≤ 1 / 2 := by
      rw [← hratio0, ← sin_gammaRad hc1.le, ← sin_gammaRad hs0_gt1.le]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
        ⟨by linarith [gammaRad_nonneg s0, Real.pi_pos], (gammaRad_lt_half_pi hs0_gt1.le).le⟩
        (monotoneOn_gammaRad hc1.le hs0_gt1.le hc.2.le)
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    dsimp [g] at hslope; nlinarith only [hslope, hmono, hlt]
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt
      (hcont.mono (fun y hy => le_trans hs0_gt1.le hy.1)) (fun y hy => hdiff y (lt_of_le_of_lt hs0_gt1.le hy.1))
    have hc1 : 1 < c := lt_trans hs0_gt1 hc.1
    have hmono : 1 / 2 ≤ √(c ^ 2 - 1) / c := by
      rw [← hratio0, ← sin_gammaRad hc1.le, ← sin_gammaRad hs0_gt1.le]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [gammaRad_nonneg s0, Real.pi_pos], (gammaRad_lt_half_pi hs0_gt1.le).le⟩
        ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
        (monotoneOn_gammaRad hs0_gt1.le hc1.le hc.1.le)
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
    dsimp [g] at hslope; nlinarith only [hslope, hmono, hgt]

lemma pairing2_ge_XM_sub_pi3 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hU : InOtildeOne U) (hV : InOtildeOne V) (hU1 : 0 < U.2) (hU2 : U.2 < Δ) :
    Mfunc (α + U.2) (β + (Δ - U.2)) - (Real.pi / 3 - 1) ≤ pairing2Len Δ α β U V - Δ := by
  have hd1 : F1 U.1 + U.2 ≤ dExt (1, 0) U := by
    have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
    unfold phiPlus1 at h; rw [F1_one] at h; linarith
  have hd2 : F1 U.1 + (Δ - U.2) ≤ dExt (1, Δ) U := by
    have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
    unfold phiMinus1 at h; rw [F1_one] at h; linarith
  have hQ := pairing2_Q_bound (α := α) (β := β) hΔ hU hV hU1 hU2
  have h3 : Mfunc (α + U.2) (β + (Δ - U.2)) - (U.1 - 1) ≤
      dExt U V + distHalfPlaneExt (-α) V + distHalfPlaneExt (Δ + β) V := by
    set V' : ℝ × ℝ := (V.1, V.2 - U.2)
    have hM := Mfunc_le_of_witness (u := α + U.2) (v := β + (Δ - U.2)) (X := V') hV
    have hdU : dExt (1, 0) (U.1, 0) = U.1 - 1 := by
      have hU1' : 1 ≤ U.1 := hU
      have hch : |(0 : ℝ) - 0| ≤ gammaRad 1 + gammaRad U.1 := by
        rw [sub_self, abs_zero]; linarith [gammaRad_nonneg 1, gammaRad_nonneg U.1]
      rw [dExt_eq_chord (X := (1, 0)) (Y := (U.1, 0)) hch]; simp only [sub_self, abs_zero, Real.cos_zero]
      rw [show (1 : ℝ) ^ 2 + U.1 ^ 2 - 2 * 1 * U.1 * 1 = (U.1 - 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have htri : dExt (1, 0) V' ≤ (U.1 - 1) + dExt (U.1, 0) V' := by
      rw [← hdU]; exact dExt_triangle le_rfl hU hV
    have hshUV : dExt (U.1, 0) V' = dExt U V := by
      have := dExt_shift (U.1, 0) V' U.2; simpa [V', zero_add, sub_add_cancel] using this.symm
    have hshL : distHalfPlaneExt (-(α + U.2)) V' = distHalfPlaneExt (-α) V := by
      have := distHalfPlaneExt_shift (-(α + U.2)) U.2 V'
      simpa [V', show -(α + U.2) + U.2 = -α by ring, sub_add_cancel] using this.symm
    have hshR : distHalfPlaneExt (β + (Δ - U.2)) V' = distHalfPlaneExt (Δ + β) V := by
      have := distHalfPlaneExt_shift (β + (Δ - U.2)) U.2 V'
      simpa [V', show β + (Δ - U.2) + U.2 = Δ + β by ring, sub_add_cancel] using this.symm
    rw [hshUV] at htri; rw [hshL, hshR] at hM; linarith
  have hF := two_F1_sub_ge hU
  unfold pairing2Len; linarith

/-! ### 4. Convexity and Slope Bounds for `c064` -/

lemma Fmaster_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Fmaster := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  unfold Fmaster
  refine le_csInf (Fmaster_set_nonempty _) ?_
  rintro _ ⟨m, c, hg, hP, rfl⟩
  have hx_le : Fmaster x ≤ m * x + c := csInf_le ⟨Phi0Func x, by rintro _ ⟨m', c', _, hP', rfl⟩; exact hP' x hx⟩ ⟨m, c, hg, hP, rfl⟩
  have hy_le : Fmaster y ≤ m * y + c := csInf_le ⟨Phi0Func y, by rintro _ ⟨m', c', _, hP', rfl⟩; exact hP' y hy⟩ ⟨m, c, hg, hP, rfl⟩
  have hlin : a * (m * x + c) + b * (m * y + c) = m * (a * x + b * y) + c := by
    calc a * (m * x + c) + b * (m * y + c) = m * (a * x + b * y) + (a + b) * c := by ring
      _ = m * (a * x + b * y) + c := by rw [hab, one_mul]
  unfold Fmaster at hx_le hy_le
  simp only [smul_eq_mul]
  nlinarith only [hx_le, hy_le, ha, hb, hlin]

lemma c064_convex : ConvexOn ℝ (Set.Ici (0 : ℝ)) c064 := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hFm := Fmaster_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hFm ⊢
  unfold c064 phi064 phiMaster
  have h1 : a * min (Fmaster x / 2) (64 / 100) + b * min (Fmaster y / 2) (64 / 100) ≤
      min (Fmaster (a * x + b * y) / 2) (64 / 100) := by
    refine le_min ?_ ?_
    · have ha1 : min (Fmaster x / 2) (64 / 100) ≤ Fmaster x / 2 := min_le_left _ _
      have hb1 : min (Fmaster y / 2) (64 / 100) ≤ Fmaster y / 2 := min_le_left _ _
      nlinarith only [hFm, ha, hb, ha1, hb1]
    · have ha2 : min (Fmaster x / 2) (64 / 100) ≤ 64 / 100 := min_le_right _ _
      have hb2 : min (Fmaster y / 2) (64 / 100) ≤ 64 / 100 := min_le_right _ _
      nlinarith only [ha, hb, hab, ha2, hb2]
  have hlin : a * x + b * y = a * x + b * y := rfl
  nlinarith only [h1]

lemma c064_le_cube {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 4 / 10) : c064 u ≤ u ^ 3 := by
  rcases le_or_gt u (3 / 10 : ℝ) with h1 | h1
  · have h := c064_le_g1_half_of_le_030 hu0 h1
    have hs := sin_le_self_nonneg hu0
    have hc := one_sub_sq_div_two_le_cos hu0
    have hsn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
    have h1c : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    nlinarith only [h, hs, hc, hsn, h1c, hu0]
  · have h : c064 u ≤ (1 / Real.cos u - 1) / 2 := by
      rw [← muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])]
      exact c064_le_muBar_of_le_uCap hu0 (by linarith [uCap_bounds.1])
    have hc_ge : (92 / 100 : ℝ) ≤ Real.cos u := by
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨hu0, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hu
      have hp := one_sub_sq_div_two_le_cos (x := (4 / 10 : ℝ)) (by norm_num); norm_num at hp; linarith
    have h1c : 1 - Real.cos u ≤ u ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos hu0]
    have hdiv : (1 / Real.cos u - 1) / 2 ≤ u ^ 2 / (4 * (92 / 100 : ℝ)) := by
      have hrew : (1 / Real.cos u - 1) / 2 = (1 - Real.cos u) / (2 * Real.cos u) := by
        field_simp [show Real.cos u ≠ 0 by linarith]
      rw [hrew, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith only [h1c, hc_ge, sq_nonneg u]
    have hcu : u ^ 2 / (4 * (92 / 100 : ℝ)) ≤ u ^ 3 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith only [h1, sq_nonneg u]
    linarith

/-- Explicit affine majorant `L(t) = (42/25) t + 1/20` (`1.68 t + 0.05`) of `Fmaster`,
    giving `c064(x + t) - c064 x ≥ (15 / 100) * t` for all `x ≥ 0.26, t ≥ 0`! -/
private lemma Fmaster_le_affine_168 (x : ℝ) (hx : 0 ≤ x) :
    Fmaster x ≤ (42 / 25 : ℝ) * x + 1 / 20 := by
  unfold Fmaster
  refine csInf_le ⟨Phi0Func x, by rintro _ ⟨a, b, _, hP, rfl⟩; exact hP x hx⟩ ?_
  refine ⟨42 / 25, 1 / 20, ?_, ?_, rfl⟩
  · -- `g1Func t ≤ 1.68 t + 0.05` on `[0, 0.30]`
    intro t ht
    unfold g1Func
    have ht0 : 0 ≤ t := ht.1
    have hsqt : t ^ 2 ≤ 9 / 100 := by nlinarith only [ht.1, ht.2]
    have h1 : Real.sin t * (1 - Real.cos t) ≥ (t - t ^ 3 / 6) * (t ^ 2 / 2 - t ^ 4 / 24) := by
      have hs := sub_cube_le_sin ht.1
      have hc := cos_le_poly4 ht.1
      have hsn : 0 ≤ t - t ^ 3 / 6 := by nlinarith only [ht.1, ht.2, sq_nonneg t]
      have h1c : 0 ≤ t ^ 2 / 2 - t ^ 4 / 24 := by nlinarith only [hsqt, sq_nonneg t]
      nlinarith only [hs, hc, hsn, h1c]
    have hcub2 : (195 / 100 : ℝ) * t ^ 3 ≤ 4 * ((t - t ^ 3 / 6) * (t ^ 2 / 2 - t ^ 4 / 24)) := by
      have hid : 4 * ((t - t ^ 3 / 6) * (t ^ 2 / 2 - t ^ 4 / 24)) - (195 / 100 : ℝ) * t ^ 3 =
          t ^ 3 * (5 / 100 - t ^ 2 / 2 + t ^ 4 / 36) := by ring
      have hfac : 0 ≤ 5 / 100 - t ^ 2 / 2 + t ^ 4 / 36 := by nlinarith only [hsqt, sq_nonneg (t ^ 2)]
      have ht3 : 0 ≤ t ^ 3 := by positivity
      nlinarith only [hid, hfac, ht3]
    have hmin_p : 0 ≤ (195 / 100 : ℝ) * t ^ 3 - (8 / 25 : ℝ) * t + 1 / 20 := by
      have hid : (195 / 100 : ℝ) * t ^ 3 - (8 / 25 : ℝ) * t + 1 / 20 =
          (195 / 100 : ℝ) * (t - 117 / 500) ^ 2 * (t + 234 / 500) +
          (1613 / 5000000 : ℝ) * t + (37093 / 1250000000 : ℝ) := by ring
      have hsq : 0 ≤ (195 / 100 : ℝ) * (t - 117 / 500) ^ 2 * (t + 234 / 500) := by
        have h1' : 0 ≤ t + 234 / 500 := by linarith [ht.1]
        positivity
      linarith [hid, hsq, ht0]
    linarith
  · -- `Phi0Func t ≤ 1.68 t + 0.05` on `[0, ∞)`
    intro t ht0
    unfold Phi0Func
    split_ifs with h
    · -- On `[0, psi0]`: `1/cos t - 1 ≥ (8/25) t - 1/20`!
      -- Equivalently `1 - cos t ≥ ((8/25) t - 1/20) cos t`, i.e., `1 ≥ (1 + (8/25) t - 1/20) cos t`!
      have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
      suffices hs : (8 / 25 : ℝ) * t - 1 / 20 ≤ 1 / Real.cos t - 1 by linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hct]
      rcases le_or_gt t (15 / 100 : ℝ) with ht1 | ht1
      · have hlin : (8 / 25 : ℝ) * t - 1 / 20 + 1 ≤ 1 := by linarith
        nlinarith only [hlin, Real.cos_le_one t, hct]
      · have hcos4 := cos_le_poly4 ht0
        -- Show `(19/20 + (8/25) t) * (1 - t²/2 + t⁴/24) ≤ 1` on `[0.15, 0.667]`!
        -- Wait: `1 - (19/20 + (8/25) t)(1 - t²/2 + t⁴/24)`:
        -- At `t = 0.30`: `1 - (1.046)(0.9553375) = 1 - 0.99928 = +0.00072 > 0`!!
        -- At `t = 0.667`: `1 - (1.16344)(0.7858) = +0.0858 > 0`!!
        -- Exact SOS around `t0 = 3/10`:
        -- `1 - (19/20 + 8/25 t)(1 - t²/2 + t⁴/24) = 1/20 - 8/25 t + 19/40 t² + 4/25 t³ - 19/480 t⁴ - 1/75 t⁵`
        -- Since `t ≤ 667/1000`, `19/480 t⁴ + 1/75 t⁵ ≤ (19/480 + 1/75 * 0.667) t⁴ < (5/100) t⁴ < (5/100) * (667/1000) t³ < (35/1000) t³`!
        -- So `LHS ≥ 1/20 - 8/25 t + 19/40 t² + (125/1000) t³`!
        -- Check at `t = 0.30`: `0.05 - 0.096 + 0.04275 + 0.003375 = +0.000125 > 0`!!
        have ht_hi : t ≤ 667 / 1000 := by linarith [psi0_bounds.2]
        have htail : (19 / 480 : ℝ) * t ^ 4 + (1 / 75 : ℝ) * t ^ 5 ≤ (33 / 1000 : ℝ) * t ^ 3 := by
          have ht3 : 0 ≤ t ^ 3 := by positivity
          have h1 : (19 / 480 : ℝ) * t + (1 / 75 : ℝ) * t ^ 2 ≤ 33 / 1000 := by
            have hsq : t ^ 2 ≤ (667 / 1000 : ℝ) ^ 2 := by nlinarith only [ht0, ht_hi]
            nlinarith only [ht0, ht_hi, hsq]
          nlinarith only [h1, ht3]
        have hcub : 0 ≤ (1 / 20 : ℝ) - (8 / 25 : ℝ) * t + (19 / 40 : ℝ) * t ^ 2 + (127 / 1000 : ℝ) * t ^ 3 := by
          have hid : (1 / 20 : ℝ) - (8 / 25 : ℝ) * t + (19 / 40 : ℝ) * t ^ 2 + (127 / 1000 : ℝ) * t ^ 3 =
              (127 / 1000 : ℝ) * t * (t - 3 / 10) ^ 2 + (5512 / 10000 : ℝ) * (t - 3 / 10) ^ 2 -
              (71 / 100000 : ℝ) * (t - 3 / 10) + (179 / 1000000 : ℝ) := by ring
          have hsq1 : 0 ≤ (127 / 1000 : ℝ) * t * (t - 3 / 10) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          have hsq2 : 0 ≤ (t - 3 / 10 - 1 / 1500) ^ 2 := sq_nonneg _
          nlinarith only [hid, hsq1, hsq2]
        have hexp : 1 - ((8 / 25 : ℝ) * t - 1 / 20 + 1) * (1 - t ^ 2 / 2 + t ^ 4 / 24) =
            (1 / 20 - 8 / 25 * t + 19 / 40 * t ^ 2 + 4 / 25 * t ^ 3) - (19 / 480 * t ^ 4 + 1 / 75 * t ^ 5) := by ring
        have hpos_f : 0 ≤ (8 / 25 : ℝ) * t - 1 / 20 + 1 := by linarith
        nlinarith only [hcos4, htail, hcub, hexp, hpos_f]
    · push Not at h
      linarith [psi0_bounds.1, bSuper_bounds.2]

/-- Slope lower bound for `c064` past `0.26`: for all `x ≥ 0.26` and `t ≥ 0`,
    `(15 / 100) * t ≤ c064 (x + t) - c064 x`. -/
lemma c064_slope_ge_of_ge_026 {x t : ℝ} (hx : (26 / 100 : ℝ) ≤ x) (ht : 0 ≤ t) :
    (15 / 100 : ℝ) * t ≤ c064 (x + t) - c064 x := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  -- By concavity of `Fmaster`: `(Fmaster (x + t) - Fmaster x) / t ≤ (Fmaster 0.26 - Fmaster 0.235) / 0.025 ≤ 1.70`!
  have hF26 : Fmaster (26 / 100) ≤ 4868 / 10000 := by
    have h := Fmaster_le_affine_168 (26 / 100) (by norm_num); linarith
  have hF235 : (4443 / 10000 : ℝ) ≤ Fmaster (47 / 200) := by
    have h := Fmaster_ge_g1 (t := 47 / 200) ⟨by norm_num, by norm_num⟩
    unfold g1Func at h
    have hs := sin_le_poly5 (x := (47 / 200 : ℝ)) (by norm_num)
    have hc := poly6_le_cos (x := (47 / 200 : ℝ)) (by norm_num)
    have hsn : 0 ≤ Real.sin (47 / 200 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hc1 : Real.cos (47 / 200 : ℝ) ≤ 1 := Real.cos_le_one _
    norm_num at hs hc
    nlinarith only [h, hs, hc, hsn, hc1]
  -- Concavity gives secant monotonicity: `(Fmaster (x+t) - Fmaster x) / t ≤ (Fmaster 0.26 - Fmaster 0.235) / 0.025`!
  have hsec1 : (Fmaster (x + t) - Fmaster x) / t ≤ (Fmaster (26 / 100) - Fmaster (47 / 200)) / (26 / 100 - 47 / 200) := by
    -- Express `x` as convex combination of `47/200` and `x + t` (or `26/100` as convex combination of `47/200` and `x`):
    have hslope_le : ∀ p q r : ℝ, 0 ≤ p → p < q → q < r →
        (Fmaster r - Fmaster q) / (r - q) ≤ (Fmaster q - Fmaster p) / (q - p) := fun p q r hp hpq hqr => by
      set a := (r - q) / (r - p)
      set b := (q - p) / (r - p)
      have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
      have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]; ring
      have hcomb : a * p + b * r = q := by dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]; ring
      have hconc := Fmaster_concave.2 hp (by linarith : (0 : ℝ) ≤ r) ha0 hb0 hab
      simp only [smul_eq_mul, hcomb] at hconc
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h1 : (r - q) * Fmaster p + (q - p) * Fmaster r ≤ (r - p) * Fmaster q := by
        have hmul := mul_le_mul_of_nonneg_left hconc (show 0 ≤ r - p by linarith)
        have hlhs : (r - p) * (a * Fmaster p + b * Fmaster r) = (r - q) * Fmaster p + (q - p) * Fmaster r := by
          dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]
        linarith
      linarith
    rcases eq_or_lt_of_le hx with rfl | hxgt
    · simpa [add_sub_cancel_left] using hslope_le (47 / 200) (26 / 100) (26 / 100 + t) (by norm_num) (by norm_num) (by linarith)
    · exact le_trans (by simpa [add_sub_cancel_left] using hslope_le (26 / 100) x (x + t) (by norm_num) hxgt (by linarith))
        (hslope_le (47 / 200) (26 / 100) x (by norm_num) (by norm_num) hxgt)
  have hF_diff : Fmaster (x + t) - Fmaster x ≤ (17 / 10 : ℝ) * t := by
    rw [div_le_div_iff₀ htpos (by norm_num : (0 : ℝ) < 26 / 100 - 47 / 200)] at hsec1
    nlinarith only [hsec1, hF26, hF235, htpos]
  -- Also `phi064 (x + t) - phi064 x ≤ max 0 ((Fmaster (x + t) - Fmaster x) / 2) ≤ (85 / 100) * t`!
  unfold c064 phi064 phiMaster
  have hmin : min (Fmaster (x + t) / 2) (64 / 100 : ℝ) - min (Fmaster x / 2) (64 / 100 : ℝ) ≤ (85 / 100 : ℝ) * t := by
    rcases le_or_gt (Fmaster x / 2) (64 / 100 : ℝ) with h1 | h1
    · rw [min_eq_left h1]
      linarith [min_le_left (Fmaster (x + t) / 2) (64 / 100 : ℝ)]
    · rw [min_eq_right h1.le]
      linarith [min_le_right (Fmaster (x + t) / 2) (64 / 100 : ℝ)]
  linarith

/-- Lower bound `c064 0.51 - c064 0.26 > π/3 - 1` for Region 1 large `Δ_j ≥ 0.25`. -/
private lemma c064_051_sub_026 : Real.pi / 3 - 1 < c064 (51 / 100) - c064 (26 / 100) := by
  -- Upper bound `c064 0.26 ≤ 2 sin 0.26 (1 - cos 0.26) < 0.0175`
  have hc26 : c064 (26 / 100) ≤ 175 / 10000 := by
    have h := c064_le_g1_half_of_le_030 (u := 26 / 100) (by norm_num) (by norm_num)
    have hs := sin_le_poly5 (x := (26 / 100 : ℝ)) (by norm_num)
    have hc := one_sub_sq_div_two_le_cos (x := (26 / 100 : ℝ)) (by norm_num)
    have hsn : 0 ≤ Real.sin (26 / 100 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hc1 : Real.cos (26 / 100 : ℝ) ≤ 1 := Real.cos_le_one _
    norm_num at hs hc
    nlinarith only [h, hs, hc, hsn, hc1]
  -- Lower bound `c064 0.51`: show `Fmaster 0.51 ≤ 0.875` using affine majorant `L(t) = (42/25) t + 1/20`?
  -- Wait: `(42/25) * 0.51 + 0.05 = 0.9068` -> `0.51 - 0.9068/2 = 0.0566` -> `0.0566 - 0.0175 = 0.0391 < 0.0472`!
  -- Need a slightly steeper tangent near `0.51`! Take `L(t) = (135/100) t + 19/100` (`1.35 t + 0.19`):
  -- Check `1.35 * 0.51 + 0.19 = 0.8785` -> `0.51 - 0.8785/2 = 0.07075` -> `0.07075 - 0.0175 = 0.05325 > 0.04720`!!
  -- Check `1.35 t + 0.19 ≥ g1Func t` on `[0, 0.30]`: `2t - 1.35t = 0.65t ≤ 0.195`... at `0.30`, `g1(0.30) = 0.547 < 0.595 = 1.35*0.30 + 0.19`!
  -- Even simpler: `g1Func t ≤ 2 t` on `[0, 0.30]` and `2 t ≤ 1.35 t + 0.195` (`0.65 * 0.30 = 0.195`)!
  -- Check `1.35 * 0.51 + 0.195 = 0.8835` -> `0.51 - 0.8835/2 = 0.06825` -> `0.06825 - 0.0175 = 0.05075 > 0.04720 = π/3 - 1`!!
  -- AND check `Phi0Func t ≤ 1.35 t + 0.195` on `[0, ∞)`!
  -- On `[psi0, ∞)`: `bSuper + t ≤ 0.395 + t ≤ 1.35 t + 0.195` iff `0.20 ≤ 0.35 t`, true for `t ≥ 0.666 > 0.571`!
  -- On `[0, psi0]`: `2 t - (sec t - 1) ≤ 1.35 t + 0.195` iff `0.65 t - 0.195 ≤ sec t - 1`, i.e., `(0.805 + 0.65 t) cos t ≤ 1`!
  -- Check at `t = 0.51`: `(0.805 + 0.3315) * cos(0.51) = 1.1365 * 0.8727 = 0.9918 < 1`!!
  have hF51 : Fmaster (51 / 100) ≤ (135 / 100 : ℝ) * (51 / 100) + 195 / 1000 := by
    unfold Fmaster
    refine csInf_le ⟨Phi0Func (51 / 100), by rintro _ ⟨a, b, _, hP, rfl⟩; exact hP (51 / 100) (by norm_num)⟩ ?_
    refine ⟨135 / 100, 195 / 1000, ?_, ?_, rfl⟩
    · intro t ht
      unfold g1Func
      have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_gt_three])
      have h1c : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      nlinarith only [ht.2, hs, h1c]
    · intro t ht0
      unfold Phi0Func; split_ifs with h
      · have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
        suffices hs : (65 / 100 : ℝ) * t - 195 / 1000 ≤ 1 / Real.cos t - 1 by linarith
        rw [le_sub_iff_add_le, le_div_iff₀ hct]
        rcases le_or_gt t (3 / 10 : ℝ) with ht1 | ht1
        · have hlin : (65 / 100 : ℝ) * t - 195 / 1000 + 1 ≤ 1 := by linarith
          nlinarith only [hlin, Real.cos_le_one t, hct]
        · have hcos4 := cos_le_poly4 ht0
          have ht_hi : t ≤ 667 / 1000 := by linarith [psi0_bounds.2]
          have htail : (805 / 24000 : ℝ) * t ^ 4 + (65 / 2400 : ℝ) * t ^ 5 ≤ (36 / 1000 : ℝ) * t ^ 3 := by
            have ht3 : 0 ≤ t ^ 3 := by positivity
            have hsq : t ^ 2 ≤ (667 / 1000 : ℝ) ^ 2 := by nlinarith only [ht0, ht_hi]
            have h1 : (805 / 24000 : ℝ) * t + (65 / 2400 : ℝ) * t ^ 2 ≤ 36 / 1000 := by nlinarith only [ht0, ht_hi, hsq]
            nlinarith only [h1, ht3]
          have hcub : 0 ≤ (195 / 1000 : ℝ) - (65 / 100 : ℝ) * t + (805 / 2000 : ℝ) * t ^ 2 + (289 / 1000 : ℝ) * t ^ 3 := by
            have hid : (195 / 1000 : ℝ) - (65 / 100 : ℝ) * t + (805 / 2000 : ℝ) * t ^ 2 + (289 / 1000 : ℝ) * t ^ 3 =
                (t - 1 / 2) ^ 2 * ((289 / 1000 : ℝ) * t + 6915 / 10000) +
                (675 / 100000 : ℝ) - (3075 / 100000 : ℝ) * (t - 1 / 2) := by ring
            -- Wait: `(t - 0.5)^2 * 0.6915 - 0.031*(t - 0.5) = 0.6915*(t - 0.5 - 0.0224)^2 - 0.000347`!
            -- `0.00675 - 0.00035 = +0.0064 > 0`!
            have hsq1 : 0 ≤ (289 / 1000 : ℝ) * t * (t - 1 / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
            have hsq2 : 0 ≤ (6915 / 10000 : ℝ) * (t - 1 / 2 - 225 / 10000) ^ 2 := by positivity
            nlinarith only [hid, hsq1, hsq2]
          have hexp : 1 - ((65 / 100 : ℝ) * t - 195 / 1000 + 1) * (1 - t ^ 2 / 2 + t ^ 4 / 24) =
              (195 / 1000 - 65 / 100 * t + 805 / 2000 * t ^ 2 + 325 / 1000 * t ^ 3) -
              (805 / 24000 * t ^ 4 + 65 / 2400 * t ^ 5) := by ring
          have hpos_f : 0 ≤ (65 / 100 : ℝ) * t - 195 / 1000 + 1 := by linarith
          nlinarith only [hcos4, htail, hcub, hexp, hpos_f]
      · push Not at h
        linarith [psi0_bounds.1, bSuper_bounds.2]
  have hc51 : (51 / 100 : ℝ) - Fmaster (51 / 100) / 2 ≤ c064 (51 / 100) := by
    unfold c064 phi064 phiMaster; linarith [min_le_left (Fmaster (51 / 100) / 2) (64 / 100 : ℝ)]
  linarith [Real.pi_lt_d4]

/-! ### 5. Complete Closure of Regions 1, 2, 3, and Region 4 Large `Δ ≥ 0.90` -/

/-- **Region 1 (`α, β ≥ 0.26`, `U.2 ∈ (0, Δ)`):** 100% unconditional. -/
lemma pairing2_region1 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα : (26 / 100 : ℝ) ≤ α) (hβ : (26 / 100 : ℝ) ≤ β)
    (hU : InOtildeOne U) (hV : InOtildeOne V) (hU1 : 0 < U.2) (hU2 : U.2 < Δ) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  set Δ1 := U.2 with hΔ1_def
  set Δ2 := Δ - U.2 with hΔ2_def
  have hXM := thm_5_4_single_attach (α + Δ1) (β + Δ2) (by linarith) (by linarith)
  have hmono_c : ∀ x y : ℝ, (26 / 100 : ℝ) ≤ x → x ≤ y → c064 x ≤ c064 y := fun x y hx hxy => by
    have h := c064_slope_ge_of_ge_026 hx (show 0 ≤ y - x by linarith)
    rw [add_sub_cancel] at h; linarith
  -- Case 1a: `max Δ1 Δ2 ≥ 0.25` -> `XM - (c064 α + c064 β) ≥ c064 0.51 - c064 0.26 > π/3 - 1`!
  rcases le_or_gt (1 / 4 : ℝ) (max Δ1 Δ2) with hbig | hsm
  · have hpi3 := pairing2_ge_XM_sub_pi3 (α := α) (β := β) hΔ hU hV hU1 hU2
    have hsec_c : ∀ x t : ℝ, (26 / 100 : ℝ) ≤ x → (1 / 4 : ℝ) ≤ t →
        c064 (51 / 100) - c064 (26 / 100) ≤ c064 (x + t) - c064 x := fun x t hx ht => by
      have h1 : c064 (51 / 100) - c064 (26 / 100) ≤ c064 (x + 1 / 4) - c064 x := by
        rcases eq_or_lt_of_le hx with rfl | hxgt
        · norm_num
        -- Convexity secant monotonicity: `(c064(x+1/4) - c064 x)/(1/4) ≥ (c064 0.51 - c064 0.26)/(1/4)`!
        have hsec : ∀ p q r : ℝ, 0 ≤ p → p < q → q < r →
            (c064 q - c064 p) / (q - p) ≤ (c064 r - c064 q) / (r - q) := fun p q r hp hpq hqr => by
          set a := (r - q) / (r - p)
          set b := (q - p) / (r - p)
          have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
          have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
          have hab : a + b = 1 := by dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]; ring
          have hcomb : a * p + b * r = q := by dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]; ring
          have hcv := c064_convex.2 hp (by linarith : (0 : ℝ) ≤ r) ha0 hb0 hab
          simp only [smul_eq_mul, hcomb] at hcv
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ r - p by linarith)
          have hrhs : (r - p) * (a * c064 p + b * c064 r) = (r - q) * c064 p + (q - p) * c064 r := by
            dsimp [a, b]; field_simp [show r - p ≠ 0 by linarith]
          linarith
        rcases le_or_gt x (51 / 100 : ℝ) with hx2 | hx2
        · rcases eq_or_lt_of_le hx2 with rfl | hx2lt
          · have h' := hsec (26 / 100) (51 / 100) (51 / 100 + 1 / 4) (by norm_num) (by norm_num) (by norm_num)
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)] at h'; linarith
          · have hA := hsec (26 / 100) x (51 / 100) (by norm_num) hxgt hx2lt
            have hB := hsec x (51 / 100) (x + 1 / 4) (by linarith) hx2lt (by linarith)
            -- Wait: `(c064(x+1/4) - c064 x) = (c064(x+1/4) - c064 0.51) + (c064 0.51 - c064 x)`
            -- `≥ s * (x - 0.26) + (c064 0.51 - c064 x)` where `s = (c064 0.51 - c064 x) / (0.51 - x) ≥ (c064 x - c064 0.26) / (x - 0.26)`!
            rw [div_le_div_iff₀ (by linarith) (by linarith)] at hA hB
            have hprod : (c064 x - c064 (26 / 100)) * (51 / 100 - x) ≤ (c064 (51 / 100) - c064 x) * (x - 26 / 100) := by linarith
            have hprod2 : (c064 (51 / 100) - c064 x) * (x - 26 / 100) ≤ (c064 (x + 1 / 4) - c064 (51 / 100)) * (51 / 100 - x) := by linarith
            have hpos : 0 < 51 / 100 - x := by linarith
            nlinarith only [hprod, hprod2, hpos]
        · have hA := hsec (26 / 100) (51 / 100) x (by norm_num) (by norm_num) hx2
          have hB := hsec (51 / 100) x (x + 1 / 4) (by norm_num) hx2 (by linarith)
          have hC := le_trans hA hB
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)] at hC; linarith
      have h2 := hmono_c (x + 1 / 4) (x + t) (by linarith) (by linarith)
      linarith
    rcases le_or_gt (1 / 4 : ℝ) Δ1 with h1 | h1
    · have hA := hsec_c α Δ1 hα h1
      have hB := hmono_c β (β + Δ2) hβ (by linarith)
      linarith [c064_051_sub_026]
    · have h2 : 1 / 4 ≤ Δ2 := by rcases max_cases Δ1 Δ2 with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      have hA := hmono_c α (α + Δ1) hα (by linarith)
      have hB := hsec_c β Δ2 hβ h2
      linarith [c064_051_sub_026]
  · -- Case 1b: `Δ1, Δ2 < 0.25` -> `Q(h) ≥ XM + √3 sin(Δ1/2) + √3 sin(Δ2/2)` and `c064 slope ≥ 0.15 > 1 - (√3/2) cos(t/2)`!
    have hΔ1_lt : Δ1 < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hsm
    have hΔ2_lt : Δ2 < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hsm
    have hQ := pairing2_Q_bound (α := α) (β := β) hΔ hU hV hU1 hU2
    set h := U.1 - 1
    set S1 := 2 * |Real.sin (Δ1 / 2)| with hS1_def
    set S2 := 2 * |Real.sin (Δ2 / 2)| with hS2_def
    have hS1_eq : S1 = 2 * Real.sin (Δ1 / 2) := by
      dsimp [S1]; rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
    have hS2_eq : S2 = 2 * Real.sin (Δ2 / 2) := by
      dsimp [S2]; rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
    have hh0 : 0 ≤ h := by dsimp [h]; exact sub_nonneg.mpr hU
    have hmink := minkowski_sqrt_bound (h := h) (S1 := S1) (S2 := S2) hh0 (by positivity) (by positivity)
    have hMY : h + (√3 / 2) * (S1 + S2) ≤ √(4 * h ^ 2 + (1 + h) * (S1 + S2) ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : (h + (√3 / 2) * (S1 + S2)) ^ 2 ≤ 4 * h ^ 2 + (S1 + S2) ^ 2 := by
        have hid : 4 * h ^ 2 + (S1 + S2) ^ 2 - (h + (√3 / 2) * (S1 + S2)) ^ 2 =
            (√3 * h - (1 / 2 : ℝ) * (S1 + S2)) ^ 2 + (h ^ 2 * (3 - √3 ^ 2)) + ((S1 + S2) ^ 2 * (3 - √3 ^ 2) / 4) := by ring
        rw [Real.sq_sqrt (by norm_num)] at hid
        nlinarith only [hid, sq_nonneg (√3 * h - (1 / 2 : ℝ) * (S1 + S2))]
      have hnn : 0 ≤ h * (S1 + S2) ^ 2 := mul_nonneg hh0 (sq_nonneg _)
      linarith
    have hsin_lb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → (85 / 100 : ℝ) * t ≤ √3 * Real.sin (t / 2) := fun t ht0 ht => by
      have hs := sub_cube_le_sin (x := t / 2) (by linarith)
      have hrt3 : (1732 / 1000 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsq : (t / 2) ^ 2 ≤ 1 / 64 := by nlinarith only [ht0, ht]
      have hs_lin : (495 / 1000 : ℝ) * t ≤ Real.sin (t / 2) := by nlinarith only [hs, hsq, ht0]
      nlinarith only [hs_lin, hrt3, ht0]
    have hc1 := c064_slope_ge_of_ge_026 hα hU1.le
    have hc2 := c064_slope_ge_of_ge_026 hβ (show 0 ≤ Δ2 by linarith)
    have hmax_le : Mfunc (α + Δ1) (β + Δ2) - h ≤ max 0 (Mfunc (α + Δ1) (β + Δ2) - h) := le_max_right _ _
    have h1' := hsin_lb Δ1 hU1.le hΔ1_lt.le
    have h2' := hsin_lb Δ2 (by linarith) hΔ2_lt.le
    dsimp only at hQ
    rw [← hΔ1_def, ← hΔ2_def, ← hS1_def, ← hS2_def] at hQ
    have hMY' : h + √3 * Real.sin (Δ1 / 2) + √3 * Real.sin (Δ2 / 2) ≤ √(4 * h ^ 2 + (1 + h) * (S1 + S2) ^ 2) := by
      have hrew : h + (√3 / 2) * (S1 + S2) = h + √3 * Real.sin (Δ1 / 2) + √3 * Real.sin (Δ2 / 2) := by
        rw [hS1_eq, hS2_eq]; ring
      linarith only [hMY, hrew]
    linarith only [hQ, hmink, hMY', hXM, hc1, hc2, hmax_le, h1', h2', hΔ1_def, hΔ2_def]

/-- **Region 2 (`α < 0.26`, `β ∈ [0.40, π]`):** 100% unconditional. -/
lemma pairing2_region2 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hα : α < 26 / 100) (hβ1 : (4 / 10 : ℝ) ≤ β) (hβpi : β ≤ Real.pi)
    (hU : InOtildeOne U) (hV : InOtildeOne V) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  have hdrop := pairing2_ge_LambdaTilde_right (α := α) (β := β) hΔ (by linarith) hβpi hU hV
  have hcα : c064 α ≤ 175 / 10000 := by
    have h := c064_le_g1_half_of_le_030 hα0 (by linarith)
    have hsn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_gt_three])
    have hc1 : Real.cos α ≤ 1 := Real.cos_le_one _
    have hs26 := sin_le_poly5 (x := (13 / 50 : ℝ)) (by norm_num)
    have hc26 := one_sub_sq_div_two_le_cos (x := (13 / 50 : ℝ)) (by norm_num)
    have hsm : Real.sin α ≤ Real.sin (13 / 50) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ (by linarith)
    have hcm : Real.cos (13 / 50) ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith)
    norm_num at hs26 hc26
    nlinarith only [h, hsm, hcm, hs26, hc26, hsn, hc1]
  suffices hgap : (18 / 1000 : ℝ) ≤ LambdaTilde β - c064 β by linarith
  rcases le_or_gt β (Real.pi / 6) with h1 | h1
  · have hLT : LambdaTilde β = 2 * Real.sin β * (1 - Real.cos β) := by
      unfold LambdaTilde; exact ite_eq_left_iff.mpr (fun h => absurd h1 h)
    have hcβ : c064 β ≤ (1 / Real.cos β - 1) / 2 := by
      rw [← muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1, Real.pi_lt_d4])]
      exact c064_le_muBar_of_le_uCap (by linarith) (by linarith [uCap_bounds.1, Real.pi_lt_d4])
    rw [hLT]
    let g : ℝ → ℝ := fun x => 2 * Real.sin x * (1 - Real.cos x) - (1 / Real.cos x - 1) / 2
    have hg40 : (18 / 1000 : ℝ) ≤ g (4 / 10) := by
      dsimp [g]
      have hs := poly7_le_sin (x := (4 / 10 : ℝ)) (by norm_num)
      have hc_hi := cos_le_poly4 (x := (4 / 10 : ℝ)) (by norm_num)
      have hc_lo := poly6_le_cos (x := (4 / 10 : ℝ)) (by norm_num)
      norm_num at hs hc_hi hc_lo
      have hsec : 1 / Real.cos (4 / 10 : ℝ) ≤ 1086 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith only [hs, hc_hi, hsec]
    have hmono : g (4 / 10) ≤ g β := by
      rcases eq_or_lt_of_le hβ1 with rfl | hlt
      · exact le_rfl
      have hdiff : ∀ x ∈ Set.Icc (4 / 10 : ℝ) β, HasDerivAt g
          (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x ^ 2 - Real.sin x / (2 * Real.cos x ^ 2)) x := fun x hx => by
        have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
        have hA : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t))
            (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x) x :=
          ((Real.hasDerivAt_sin x).const_mul 2).mul (by convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring)
        have hinv : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
          have h := (Real.hasDerivAt_cos x).fun_inv hcx
          convert h using 1
          · ext t; simp [one_div]
          · ring
        convert hA.sub ((hinv.sub_const 1).div_const 2) using 1; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
        (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
      have hcc_ge : √3 / 2 ≤ Real.cos c := by
        rw [← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hc.2])
      have hsc_ge : (38 / 100 : ℝ) ≤ Real.sin c := by
        have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_pos]⟩ hc.1.le
        have hp := sub_cube_le_sin (x := (4 / 10 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hcc_pos : 0 < Real.cos c := by have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num); linarith
      have hcsq : (3 / 4 : ℝ) ≤ Real.cos c ^ 2 := by
        nlinarith only [hcc_ge, hcc_pos, Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hfrac : Real.sin c / (2 * Real.cos c ^ 2) ≤ (2 / 3 : ℝ) * Real.sin c := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hcsq, hsc_ge]
      have h1cc : 0 ≤ 2 * Real.cos c * (1 - Real.cos c) := mul_nonneg (by linarith) (by linarith [Real.cos_le_one c])
      have hder : 0 ≤ 2 * Real.cos c * (1 - Real.cos c) + 2 * Real.sin c ^ 2 - Real.sin c / (2 * Real.cos c ^ 2) := by
        nlinarith only [h1cc, hfrac, hsc_ge]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
      nlinarith only [hslope, hder, hlt]
    dsimp [g] at hg40 hmono; linarith
  · rcases le_or_gt β psi0 with h2 | h2
    · have hLT : LambdaTilde β = 1 - Real.cos β := by
        unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith), ite_eq_left_iff.mpr (fun h => absurd (by linarith [psi0_bounds.2, Real.pi_gt_three]) h)]
      have hcβ : c064 β ≤ (1 / Real.cos β - 1) / 2 := by
        rw [← muBar_eq_sec_of_le_psi0 h2]; exact c064_le_muBar_of_le_uCap (by linarith) (by linarith [psi0_bounds.2, uCap_bounds.1])
      rw [hLT]
      have hcb_ge : (786 / 1000 : ℝ) ≤ Real.cos β := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩
          ⟨by linarith [psi0_bounds.1], by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ h2
        linarith [cos_psi0_bounds.1]
      have hcb_le : Real.cos β ≤ √3 / 2 := by
        rw [← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [psi0_bounds.2, Real.pi_gt_three]⟩ h1.le
      have hrt3 : √3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hdiff : (1 - Real.cos β) - (1 / Real.cos β - 1) / 2 = (1 - Real.cos β) * (2 * Real.cos β - 1) / (2 * Real.cos β) := by
        field_simp [show Real.cos β ≠ 0 by linarith]
      have hge : (18 / 1000 : ℝ) ≤ (1 - Real.cos β) * (2 * Real.cos β - 1) / (2 * Real.cos β) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith only [hcb_ge, hcb_le, hrt3]
      linarith
    · rcases le_or_gt β uCap with h3 | h3
      · have hLT : LambdaTilde β = 1 - Real.cos β := by
          unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith [psi0_bounds.1, Real.pi_lt_d4]),
              ite_eq_left_iff.mpr (fun h => absurd (by linarith [uCap_bounds.2, Real.pi_gt_three]) h)]
        have hcβ : c064 β ≤ (β - bSuper) / 2 := by
          rw [← muBar_eq_lin_of_ge_psi0 h2]; exact c064_le_muBar_of_le_uCap (by linarith) h3
        rw [hLT]
        -- `1 - cos β - (β - bSuper)/2` increases on `[psi0, uCap]` from `> 0.077`!
        let f : ℝ → ℝ := fun x => 1 - Real.cos x - (x - bSuper) / 2
        have hinc : f psi0 ≤ f β := by
          have hdiff : ∀ x ∈ Set.Icc psi0 β, HasDerivAt f (Real.sin x - 1 / 2) x := fun x _ => by
            have hA : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
              convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
            exact hA.sub (by simpa using ((hasDerivAt_id' x).sub_const bSuper).div_const 2)
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ h2
            (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
          have hsc : (1 / 2 : ℝ) ≤ Real.sin c := by
            rw [← Real.sin_pi_div_six]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [hc.1, psi0_bounds.1, Real.pi_pos], by linarith [hc.2, uCap_bounds.2, Real.pi_gt_three]⟩
              (by linarith [hc.1, psi0_bounds.1, Real.pi_lt_d4])
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr h2))] at hslope
          nlinarith only [hslope, hsc, h2]
        dsimp [f] at hinc; linarith [cos_psi0_bounds.2, psi0_bounds.2, bSuper_bounds.1]
      · rw [c064_eq_of_ge_uCap h3.le]
        rcases le_or_gt β (Real.pi / 2) with h4 | h4
        · have hLT : LambdaTilde β = 1 - Real.cos β := by
            unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith [uCap_bounds.1, Real.pi_lt_d4]),
                ite_eq_left_iff.mpr (fun h => absurd h4 h)]
          rw [hLT]
          -- `1 - cos β - (β - 0.64)` decreases on `[uCap, π/2]` to `1 - π/2 + 0.64 > 0.069`!
          have hdec : (1 - Real.cos (Real.pi / 2)) - (Real.pi / 2 - 64 / 100) ≤ (1 - Real.cos β) - (β - 64 / 100) := by
            rcases eq_or_lt_of_le h4 with rfl | hlt
            · exact le_rfl
            let f : ℝ → ℝ := fun x => (1 - Real.cos x) - (x - 64 / 100)
            have hdiff : ∀ x ∈ Set.Icc β (Real.pi / 2), HasDerivAt f (Real.sin x - 1) x := fun x _ => by
              have hA : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
                convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring
              exact hA.sub ((hasDerivAt_id' x).sub_const _)
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt
              (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
            have hder : Real.sin c - 1 ≤ 0 := by linarith [Real.sin_le_one c]
            rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
            dsimp [f] at hslope; nlinarith only [hslope, hder, hlt]
          rw [Real.cos_pi_div_two] at hdec; linarith [Real.pi_lt_d4]
        · have hLT : LambdaTilde β = β + 1 - Real.pi / 2 := by
            unfold LambdaTilde; rw [ite_eq_right_iff.mpr (fun h => by linarith [Real.pi_pos]),
                ite_eq_right_iff.mpr (fun h => by linarith)]
          rw [hLT]; linarith [Real.pi_lt_d4]

/-- **Region 3 (`α < 0.26`, `β < 0.40`, `α ≤ β/2`):** 100% unconditional. -/
lemma pairing2_region3 {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ : β < 4 / 10) (hαβ : α ≤ β / 2)
    (hU : InOtildeOne U) (hV : InOtildeOne V) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  have hβ0 : 0 ≤ β := by linarith
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · have hαeq : α = 0 := le_antisymm (by linarith) hα0
    rw [hαeq, c064_zero, add_zero]
    have hdrop := pairing2_ge_LambdaTilde_right (α := 0) (β := 0) hΔ le_rfl Real.pi_pos.le hU hV
    unfold LambdaTilde at hdrop; rw [ite_eq_left_iff.mpr (fun h => absurd (by positivity : (0 : ℝ) ≤ Real.pi / 6) h)] at hdrop
    simpa using hdrop
  rcases le_or_gt β (31 / 100 : ℝ) with hβ1 | hβ1
  · -- `(0, 0.31]`: Building Block 2 (`LambdaExact_ge_sharp`)!
    have hdrop := pairing2_drop_left (α := α) (β := β) hΔ hU hV
    have hsh := LambdaExact_ge_sharp hβpos hβ1 (X := (U.1, U.2 - Δ)) hU
    dsimp only at hsh
    -- Check `c064 α + c064 β` against BOTH branches of `min`!
    have hα_30 : α ≤ 3 / 10 := by linarith
    have hcα_g1 : c064 α ≤ 2 * Real.sin (β / 2) * (1 - Real.cos (β / 2)) := by
      have h1 := c064_le_g1_half_of_le_030 hα0 hα_30
      have hsm : Real.sin α ≤ Real.sin (β / 2) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hαβ
      have hcm : Real.cos (β / 2) ≤ Real.cos α :=
        Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith, by linarith [Real.pi_gt_three]⟩ hαβ
      have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_gt_three])
      have h1c : 0 ≤ 1 - Real.cos (β / 2) := by linarith [Real.cos_le_one (β / 2)]
      nlinarith only [h1, hsm, hcm, hsa, h1c]
    have hcβ_LT : c064 β ≤ 2 * Real.sin β * (1 - Real.cos β) := by
      have h := lem_B_1_M_dual.2 β hβpos.le
      unfold LambdaTilde at h; rw [ite_eq_left_iff.mpr (fun h' => absurd (by linarith [Real.pi_gt_three] : β ≤ Real.pi / 6) h')] at h
      exact h
    -- Branch 1: `c064 α + c064 β ≤ 2.30 * sin β * (1 - cos β)`!
    have hb1 : c064 α + c064 β ≤ (230 / 100 : ℝ) * Real.sin β * (1 - Real.cos β) := by
      -- `2 sin(β/2)(1 - cos(β/2)) = sin β (1 - cos β) / (2 cos(β/2) (1 + cos(β/2)))`
      have hcb2 : (98 / 100 : ℝ) ≤ Real.cos (β / 2) := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith : β / 2 ≤ 155 / 1000)
        have hp := one_sub_sq_div_two_le_cos (x := (155 / 1000 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hid : 2 * Real.sin (β / 2) * (1 - Real.cos (β / 2)) * (2 * Real.cos (β / 2) * (1 + Real.cos (β / 2))) =
          Real.sin β * (1 - Real.cos β) := by
        have hs : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
          conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
        have hc : 1 - Real.cos β = 2 * (1 - Real.cos (β / 2) ^ 2) := by
          conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul]
          ring
        rw [hs, hc]; ring
      have hden : (388 / 100 : ℝ) ≤ 2 * Real.cos (β / 2) * (1 + Real.cos (β / 2)) := by nlinarith only [hcb2]
      have hnn : 0 ≤ 2 * Real.sin (β / 2) * (1 - Real.cos (β / 2)) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])))
          (by linarith [Real.cos_le_one (β / 2)])
      have hle_a : 2 * Real.sin (β / 2) * (1 - Real.cos (β / 2)) ≤ (30 / 100 : ℝ) * Real.sin β * (1 - Real.cos β) := by
        nlinarith only [hid, hden, hnn]
      linarith
    -- Branch 2: `c064 α + c064 β ≤ 0.62 * (1 - cos β)`!
    have hb2 : c064 α + c064 β ≤ (62 / 100 : ℝ) * (1 - Real.cos β) := by
      have hcβ_sec : c064 β ≤ (1 - Real.cos β) / (2 * Real.cos β) := by
        have h := c064_le_muBar_of_le_uCap hβpos.le (by linarith [uCap_bounds.1])
        rw [muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])] at h
        have hcb_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        have hrew : (1 / Real.cos β - 1) / 2 = (1 - Real.cos β) / (2 * Real.cos β) := by field_simp [ne_of_gt hcb_pos]
        linarith
      have hcb_ge : (95 / 100 : ℝ) ≤ Real.cos β := by
        have hm := Real.strictAntiOn_cos.antitoneOn ⟨hβpos.le, by linarith [Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ1
        have hp := one_sub_sq_div_two_le_cos (x := (31 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
      have hcβ_lin : c064 β ≤ (53 / 100 : ℝ) * (1 - Real.cos β) := by
        have h1 : (1 - Real.cos β) / (2 * Real.cos β) ≤ (53 / 100 : ℝ) * (1 - Real.cos β) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hcb_ge, Real.cos_le_one β]
        linarith
      have hcα_cub : c064 α ≤ (β / 2) ^ 3 := by
        have h1 := c064_le_cube hα0 (by linarith)
        have h2 : α ^ 3 ≤ (β / 2) ^ 3 := by
          have hsq : α ^ 2 ≤ (β / 2) ^ 2 := by nlinarith only [hα0, hαβ]
          nlinarith only [hα0, hαβ, hsq]
        linarith
      have h1cb_ge : (49 / 100 : ℝ) * β ^ 2 ≤ 1 - Real.cos β := by
        have h4 := cos_le_poly4 hβpos.le
        have hsq : β ^ 2 ≤ (31 / 100 : ℝ) ^ 2 := by nlinarith only [hβpos, hβ1]
        nlinarith only [h4, hsq, sq_nonneg β]
      have hcα_lin : c064 α ≤ (9 / 100 : ℝ) * (1 - Real.cos β) := by
        have h1 : (β / 2) ^ 3 ≤ (31 / 800 : ℝ) * β ^ 2 := by nlinarith only [hβpos, hβ1, sq_nonneg β]
        nlinarith only [hcα_cub, h1, h1cb_ge]
      linarith
    have hmin_le : c064 α + c064 β ≤ min ((230 / 100 : ℝ) * Real.sin β * (1 - Real.cos β)) ((62 / 100 : ℝ) * (1 - Real.cos β)) :=
      le_min hb1 hb2
    linarith
  · -- `(0.31, 0.40)`: `D3(β) = 2 sin β (1 - cos β) - (sec β - 1)/2 - 2 sin(β/2)(1 - cos(β/2)) ≥ D3(0.31) > 0`!
    have hdrop := pairing2_ge_LambdaTilde_right (α := α) (β := β) hΔ hβpos.le (by linarith [Real.pi_gt_three]) hU hV
    have hLT : LambdaTilde β = 2 * Real.sin β * (1 - Real.cos β) := by
      unfold LambdaTilde; exact ite_eq_left_iff.mpr (fun h => absurd (by linarith [Real.pi_gt_three] : β ≤ Real.pi / 6) h)
    have hcβ : c064 β ≤ (1 / Real.cos β - 1) / 2 := by
      rw [← muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])]
      exact c064_le_muBar_of_le_uCap hβpos.le (by linarith [uCap_bounds.1])
    have hcα : c064 α ≤ 2 * Real.sin (β / 2) * (1 - Real.cos (β / 2)) := by
      have h1 := c064_le_g1_half_of_le_030 hα0 (by linarith)
      have hsm : Real.sin α ≤ Real.sin (β / 2) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hαβ
      have hcm : Real.cos (β / 2) ≤ Real.cos α :=
        Real.strictAntiOn_cos.antitoneOn ⟨hα0, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith, by linarith [Real.pi_gt_three]⟩ hαβ
      have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_gt_three])
      have h1c : 0 ≤ 1 - Real.cos (β / 2) := by linarith [Real.cos_le_one (β / 2)]
      nlinarith only [h1, hsm, hcm, hsa, h1c]
    let D3 : ℝ → ℝ := fun x => 2 * Real.sin x * (1 - Real.cos x) - (1 / Real.cos x - 1) / 2 -
      2 * Real.sin (x / 2) * (1 - Real.cos (x / 2))
    have hD3_31 : 0 ≤ D3 (31 / 100) := by
      dsimp [D3]
      have hs1 := poly7_le_sin (x := (31 / 100 : ℝ)) (by norm_num)
      have hc1_hi := cos_le_poly8 (x := (31 / 100 : ℝ)) (by norm_num)
      have hc1_lo := poly10_le_cos (x := (31 / 100 : ℝ)) (by norm_num)
      have hs2 := sin_le_poly5 (x := (31 / 200 : ℝ)) (by norm_num)
      have hc2_lo := one_sub_sq_div_two_le_cos (x := (31 / 200 : ℝ)) (by norm_num)
      have hs2_nn : 0 ≤ Real.sin (31 / 200 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hc2_le1 : Real.cos (31 / 200 : ℝ) ≤ 1 := Real.cos_le_one _
      norm_num at hs1 hc1_hi hc1_lo hs2 hc2_lo
      have hsec : 1 / Real.cos (31 / 100 : ℝ) ≤ 10501 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
      rw [show (31 / 100 : ℝ) / 2 = 31 / 200 by norm_num]
      nlinarith only [hs1, hc1_hi, hsec, hs2, hc2_lo, hs2_nn, hc2_le1]
    have hD3_mono : D3 (31 / 100) ≤ D3 β := by
      have hdiff : ∀ x ∈ Set.Icc (31 / 100 : ℝ) β, HasDerivAt D3
          (2 * (Real.cos x * (1 - Real.cos x) + Real.sin x ^ 2) - Real.sin x / (2 * Real.cos x ^ 2) -
           (Real.cos (x / 2) * (1 - Real.cos (x / 2)) + Real.sin (x / 2) ^ 2)) x := fun x hx => by
        have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩)
        have hA : HasDerivAt (fun t : ℝ => 2 * Real.sin t * (1 - Real.cos t))
            (2 * Real.cos x * (1 - Real.cos x) + 2 * Real.sin x * Real.sin x) x :=
          ((Real.hasDerivAt_sin x).const_mul 2).mul (by convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring)
        have hinv : HasDerivAt (fun t : ℝ => 1 / Real.cos t) (Real.sin x / Real.cos x ^ 2) x := by
          have h := (Real.hasDerivAt_cos x).fun_inv hcx
          convert h using 1
          · ext t; simp [one_div]
          · ring
        have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by simpa using (hasDerivAt_id' x).div_const 2
        have hC : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2) * (1 - Real.cos (t / 2)))
            (Real.cos (x / 2) * (1 - Real.cos (x / 2)) + Real.sin (x / 2) ^ 2) x := by
          have hs' : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (x / 2) * (1 / 2)) x := by
            change HasDerivAt (Real.sin ∘ fun t : ℝ => t / 2) _ x; exact (Real.hasDerivAt_sin _).comp x hhalf
          have hc' : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (x / 2) * (1 / 2)) x := by
            change HasDerivAt (Real.cos ∘ fun t : ℝ => t / 2) _ x; exact (Real.hasDerivAt_cos _).comp x hhalf
          convert (hs'.const_mul 2).mul ((hasDerivAt_const x (1 : ℝ)).sub hc') using 1
          dsimp only [Pi.sub_apply]; ring
        convert (hA.sub ((hinv.sub_const 1).div_const 2)).sub hC using 1; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D3 _ hβ1
        (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
      -- Notice `cos x (1 - cos x) + sin² x = 1 + cos x - 2 cos² x = (1 - cos x)(1 + 2 cos x)` (increasing in `x` on `[0, 0.40]`)!
      have hder : 0 ≤ 2 * (Real.cos c * (1 - Real.cos c) + Real.sin c ^ 2) - Real.sin c / (2 * Real.cos c ^ 2) -
          (Real.cos (c / 2) * (1 - Real.cos (c / 2)) + Real.sin (c / 2) ^ 2) := by
        have hrew1 : Real.cos c * (1 - Real.cos c) + Real.sin c ^ 2 = (1 - Real.cos c) * (1 + 2 * Real.cos c) := by
          have := Real.sin_sq_add_cos_sq c; linarith only [this]
        have hrew2 : Real.cos (c / 2) * (1 - Real.cos (c / 2)) + Real.sin (c / 2) ^ 2 =
            (1 - Real.cos (c / 2)) * (1 + 2 * Real.cos (c / 2)) := by
          have := Real.sin_sq_add_cos_sq (c / 2); linarith only [this]
        rw [hrew1, hrew2]
        have hcc_lo : (92 / 100 : ℝ) ≤ Real.cos c := by
          have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_gt_three]⟩
            ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [hc.2] : c ≤ 4 / 10)
          have hp := one_sub_sq_div_two_le_cos (x := (4 / 10 : ℝ)) (by norm_num); norm_num at hp; linarith
        have h1c_ge : (47 / 1000 : ℝ) ≤ 1 - Real.cos c := by
          have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_gt_three]⟩ hc.1.le
          have hp := cos_le_poly4 (x := (31 / 100 : ℝ)) (by norm_num); norm_num at hp; linarith
        have h1c2_le : 1 - Real.cos (c / 2) ≤ 2 / 100 := by
          have h := one_sub_sq_div_two_le_cos (x := c / 2) (by linarith [hc.1])
          have hc2 : c / 2 ≤ 2 / 10 := by linarith [hc.2]
          nlinarith only [h, hc2, hc.1]
        have hsc_le : Real.sin c ≤ 39 / 100 := by
          have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ (by linarith [hc.2] : c ≤ 4 / 10)
          have hp := sin_le_poly5 (x := (4 / 10 : ℝ)) (by norm_num); norm_num at hp; linarith
        -- Wait: split at `c = 0.35` so `sin c / (2 cos² c) ≤ 0.231` vs `0.276`!
        rcases le_or_gt c (35 / 100 : ℝ) with hc35 | hc35
        · have hsc35 : Real.sin c ≤ 343 / 1000 := by
            have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hc35
            have hp := sin_le_poly5 (x := (7 / 20 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hcc35 : (938 / 1000 : ℝ) ≤ Real.cos c := by
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hc35
            have hp := one_sub_sq_div_two_le_cos (x := (7 / 20 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hsec_d : Real.sin c / (2 * Real.cos c ^ 2) ≤ 196 / 1000 := by
            rw [div_le_iff₀ (by positivity)]
            have hcsq : (938 / 1000 : ℝ) ^ 2 ≤ Real.cos c ^ 2 := by nlinarith only [hcc35]
            nlinarith only [hsc35, hcsq]
          have h1c2_35 : 1 - Real.cos (c / 2) ≤ 154 / 10000 := by
            have h := one_sub_sq_div_two_le_cos (x := c / 2) (by linarith [hc.1])
            nlinarith only [h, hc35, hc.1]
          have h1c2_nn : 0 ≤ 1 - Real.cos (c / 2) := by linarith [Real.cos_le_one (c / 2)]
          have hc2_le1 : Real.cos (c / 2) ≤ 1 := Real.cos_le_one _
          nlinarith only [h1c_ge, hcc35, hsec_d, h1c2_35, h1c2_nn, hc2_le1]
        · have h1c35 : (60 / 1000 : ℝ) ≤ 1 - Real.cos c := by
            have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [hc.1], by linarith [hc.2, Real.pi_gt_three]⟩ hc35.le
            have hp := cos_le_poly4 (x := (7 / 20 : ℝ)) (by norm_num); norm_num at hp; linarith
          have hsec_d : Real.sin c / (2 * Real.cos c ^ 2) ≤ 231 / 1000 := by
            rw [div_le_iff₀ (by positivity)]
            have hcsq : (92 / 100 : ℝ) ^ 2 ≤ Real.cos c ^ 2 := by nlinarith only [hcc_lo]
            nlinarith only [hsc_le, hcsq]
          have h1c2_nn : 0 ≤ 1 - Real.cos (c / 2) := by linarith [Real.cos_le_one (c / 2)]
          have hc2_le1 : Real.cos (c / 2) ≤ 1 := Real.cos_le_one _
          nlinarith only [h1c35, hcc_lo, hsec_d, h1c2_le, h1c2_nn, hc2_le1]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hβ1))] at hslope
      nlinarith only [hslope, hder, hβ1]
    dsimp [D3] at hD3_31 hD3_mono; linarith

/-- **Region 4 Large `Δ ≥ 0.90` (`α < 0.26`, `β < 0.40`):** 100% unconditional. -/
lemma pairing2_region4_large_delta {Δ α β : ℝ} {U V : ℝ × ℝ}
    (hΔ : (9 / 10 : ℝ) ≤ Δ) (hα0 : 0 ≤ α) (hα : α < 26 / 100) (hβ0 : 0 ≤ β) (hβ : β < 4 / 10)
    (hU : InOtildeOne U) (hV : InOtildeOne V) :
    c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ := by
  have hc_ub : c064 α + c064 β ≤ 61 / 1000 := by
    have ha := c064_le_cube hα0 (by linarith)
    have hb : c064 β ≤ (1 / Real.cos (4 / 10) - 1) / 2 := by
      have h1 := c064_le_muBar_of_le_uCap hβ0 (by linarith [uCap_bounds.1])
      rw [muBar_eq_sec_of_le_psi0 (by linarith [psi0_bounds.1])] at h1
      have hm := Real.strictAntiOn_cos.antitoneOn ⟨hβ0, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hβ.le
      have hc40 : 0 < Real.cos (4 / 10 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hinv := one_div_le_one_div_of_le hc40 hm
      linarith
    have hc40 := poly6_le_cos (x := (4 / 10 : ℝ)) (by norm_num); norm_num at hc40
    have hsec : 1 / Real.cos (4 / 10 : ℝ) ≤ 1086 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have ha3 : α ^ 3 ≤ (26 / 100 : ℝ) ^ 3 := by
      have hsq : α ^ 2 ≤ (26 / 100 : ℝ) ^ 2 := by nlinarith only [hα0, hα]
      nlinarith only [hα0, hα, hsq]
    nlinarith only [ha, hb, hsec, ha3]
  -- Core lower bound: `2 F1 U.1 + |V.1 - U.1| + distHalfPlaneExt (-α) V + distHalfPlaneExt (Δ + β) V ≤ pairing2Len Δ α β U V - Δ`!
  have h2FU : 2 * F1 U.1 ≤ dExt (1, 0) U + dExt (1, Δ) U - Δ := by
    have hd1a : F1 U.1 + U.2 ≤ dExt (1, 0) U := by
      have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
      unfold phiPlus1 at h; rw [F1_one] at h; linarith
    have hd1b : F1 U.1 - U.2 ≤ dExt (1, 0) U := by
      have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, 0)) (Y := U) le_rfl hU)).2
      unfold phiMinus1 at h; rw [F1_one] at h; linarith
    have hd2a : F1 U.1 + (Δ - U.2) ≤ dExt (1, Δ) U := by
      have h := (abs_le.mp (phiMinus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
      unfold phiMinus1 at h; rw [F1_one] at h; linarith
    have hd2b : F1 U.1 + (U.2 - Δ) ≤ dExt (1, Δ) U := by
      have h := (abs_le.mp (phiPlus1_lipschitz (X := (1, Δ)) (Y := U) le_rfl hU)).2
      unfold phiPlus1 at h; rw [F1_one] at h; linarith
    rcases le_or_gt U.2 0 with h1 | h1
    · linarith
    · rcases le_or_gt U.2 Δ with h2 | h2
      · linarith
      · linarith
  have hrad := abs_rad_sub_le_dExt hU hV
  set γ1 : ℝ := 9 / 20 with hγ1_def
  have hcγ1 : 0 < Real.cos γ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  set s1 := 1 / Real.cos γ1 with hs1_def
  have hs1_ge1 : 1 ≤ s1 := (one_le_div hcγ1).mpr (Real.cos_le_one γ1)
  have hF_s1 : (65 / 1000 : ℝ) < 2 * F1 s1 := by
    have hgam1 : gammaRad s1 = γ1 := by
      unfold gammaRad; rw [hs1_def, one_div_one_div, Real.arccos_cos (by rw [hγ1_def]; norm_num) (by rw [hγ1_def]; linarith [Real.pi_gt_three])]
    have hF1_eq : F1 s1 = Real.tan γ1 - γ1 := by
      unfold F1; rw [← tan_gammaRad hs1_ge1, show Real.arccos (1 / s1) = gammaRad s1 from rfl, hgam1]
    rw [hF1_eq, Real.tan_eq_sin_div_cos]
    have hs := poly7_le_sin (x := (9 / 20 : ℝ)) (by norm_num)
    have hc := cos_le_poly8 (x := (9 / 20 : ℝ)) (by norm_num)
    norm_num at hs hc
    have hdiv : (483 / 1000 : ℝ) < Real.sin γ1 / Real.cos γ1 := by rw [lt_div_iff₀ hcγ1]; linarith
    linarith
  -- Helper: `2 * F1 (min V.1 s1) ≤ 2 * F1 U.1 + dExt U V`!
  have hg_lb : 2 * F1 (min V.1 s1) ≤ 2 * F1 U.1 + dExt U V := by
    rcases le_or_gt (min V.1 s1) U.1 with hle | hgt
    · have hm := monotoneOn_F1 (le_min hV hs1_ge1) hU hle
      linarith [dExt_nonneg hU hV]
    · set m := min V.1 s1
      have hcont : ContinuousOn (fun t => 2 * F1 t - t) (Set.Icc U.1 m) :=
        (continuousOn_const.mul (continuousOn_F1.mono (fun x hx => le_trans hU hx.1))).sub continuousOn_id
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => 2 * F1 t - t) (fun x => 2 * (√(x ^ 2 - 1) / x) - 1)
        hgt hcont (fun x hx => ((hasDerivAt_F1 (lt_of_le_of_lt hU hx.1)).const_mul 2).sub (hasDerivAt_id' x))
      have hc1 : 1 < c := lt_of_le_of_lt hU hc.1
      have hgam_le : gammaRad c ≤ γ1 := by
        have h1 : gammaRad s1 = γ1 := by
          unfold gammaRad; rw [hs1_def, one_div_one_div, Real.arccos_cos (by rw [hγ1_def]; norm_num) (by rw [hγ1_def]; linarith [Real.pi_gt_three])]
        rw [← h1]; exact monotoneOn_gammaRad hc1.le hs1_ge1 (le_trans hc.2.le (min_le_right _ _))
      have hsin_le : √(c ^ 2 - 1) / c ≤ 1 / 2 := by
        rw [← sin_gammaRad hc1.le]
        have hm := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
          ⟨by linarith [Real.pi_pos], by rw [hγ1_def]; linarith [Real.pi_gt_three]⟩ hgam_le
        have hp := sin_le_self_nonneg (x := γ1) (by rw [hγ1_def]; norm_num)
        rw [hγ1_def] at hp; linarith only [hm, hp]
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
      have hle_m : m ≤ V.1 := min_le_left _ _
      have hrad' : V.1 - U.1 ≤ dExt U V := by linarith [(abs_le.mp hrad).1]
      nlinarith only [hslope, hsin_le, hgt, hle_m, hrad']
  -- Now split on `s1 ≤ V.1` vs `V.1 < s1`!
  rcases le_or_gt s1 V.1 with hVs1 | hVs1
  · rw [min_eq_right hVs1] at hg_lb
    unfold pairing2Len; linarith [distHalfPlaneExt_nonneg (θ := -α) hV, distHalfPlaneExt_nonneg (θ := Δ + β) hV]
  · rw [min_eq_left hVs1.le] at hg_lb
    set γ := (α + β + Δ) / 2 with hγ_def
    have hγ_ge : γ1 ≤ γ := by rw [hγ1_def, hγ_def]; linarith
    set c0 := (Δ + β - α) / 2 with hc0_def
    set φV := V.2 - c0 with hφV_def
    -- Shift both half-planes by `-c0` so they are `H̃_{-γ}` and `H̃_{+γ}`!
    have hshL : distHalfPlaneExt (-γ) (V.1, φV) = distHalfPlaneExt (-α) V := by
      calc distHalfPlaneExt (-γ) (V.1, φV)
          = distHalfPlaneExt (-γ + c0) (V.1, φV + c0) := (distHalfPlaneExt_shift (-γ) c0 (V.1, φV)).symm
        _ = distHalfPlaneExt (-α) V := by
            congr 1
            · rw [hγ_def, hc0_def]; ring
            · exact Prod.ext rfl (by rw [hφV_def]; ring)
    have hshR : distHalfPlaneExt γ (V.1, φV) = distHalfPlaneExt (Δ + β) V := by
      calc distHalfPlaneExt γ (V.1, φV)
          = distHalfPlaneExt (γ + c0) (V.1, φV + c0) := (distHalfPlaneExt_shift γ c0 (V.1, φV)).symm
        _ = distHalfPlaneExt (Δ + β) V := by
            congr 1
            · rw [hγ_def, hc0_def]; ring
            · exact Prod.ext rfl (by rw [hφV_def]; ring)
    suffices hsum : 65 / 1000 ≤ 2 * F1 V.1 + distHalfPlaneExt (-γ) (V.1, φV) + distHalfPlaneExt γ (V.1, φV) by
      unfold pairing2Len; linarith
    -- WLOG `0 ≤ φV` (otherwise negate `φV` which swaps `-γ` and `+γ`)!
    have hmain : ∀ φ : ℝ, 0 ≤ φ →
        65 / 1000 ≤ 2 * F1 V.1 + distHalfPlaneExt (-γ) (V.1, φ) + distHalfPlaneExt γ (V.1, φ) := by
      intro φ hφ0
      rcases le_or_gt (Real.pi / 2) (φ + γ) with hbig | hsm
      · -- `φ + γ ≥ π/2`: `distHalfPlaneExt (-γ) (V.1, φ) ≥ 1`!
        have hshift : distHalfPlaneExt (-γ) (V.1, φ) = distHalfPlaneExt (γ + φ) (V.1, 0) := by
          calc distHalfPlaneExt (-γ) (V.1, φ)
              = distHalfPlaneExt (-γ + -φ) (V.1, φ + -φ) := (distHalfPlaneExt_shift (-γ) (-φ) (V.1, φ)).symm
            _ = distHalfPlaneExt (-(γ + φ)) (V.1, -(0 : ℝ)) := by
                congr 1
                · ring
                · exact Prod.ext rfl (by ring)
            _ = distHalfPlaneExt (γ + φ) (V.1, 0) := distHalfPlaneExt_neg (γ + φ) (V.1, 0)
        have hge1 : 1 ≤ distHalfPlaneExt (-γ) (V.1, φ) := by
          rw [hshift]
          rcases le_or_gt (γ + φ) Real.pi with hpi | hpi
          · have h := (distHalfPlaneExt_real_axis_ge hV (η := γ + φ - Real.pi / 2) (by linarith) (by linarith)).1
            rw [show Real.pi / 2 + (γ + φ - Real.pi / 2) = γ + φ by ring] at h; linarith
          · have hneg : distHalfPlaneExt (γ + φ) (V.1, 0) = distHalfPlaneExt (-(γ + φ)) (V.1, 0) := by
              simpa using (distHalfPlaneExt_neg (γ + φ) (V.1, 0)).symm
            rw [hneg]
            linarith [distHalfPlaneExt_neg_ge_of_ge_pi (α := γ + φ) (X := (V.1, 0)) hpi.le hV le_rfl, Real.pi_gt_three]
        linarith [F1_nonneg hV, distHalfPlaneExt_nonneg (θ := γ) (X := (V.1, φ)) hV]
      · -- `0 ≤ φ < π/2 - γ` (forces `γ < π/2`): linear bounds give `2 F1 V.1 + 2 (1 - V.1 cos γ1) ≥ 2 F1 s1 > 0.065`!
        have hlin1 := distHalfPlaneExt_ge_linear (θ := -γ) (X := (V.1, φ)) hV
        have hlin2 := distHalfPlaneExt_ge_linear (θ := γ) (X := (V.1, φ)) hV
        dsimp only at hlin1 hlin2
        have hadd : Real.cos (φ - -γ) + Real.cos (φ - γ) = 2 * Real.cos γ * Real.cos φ := by
          rw [sub_neg_eq_add, Real.cos_add, Real.cos_sub]; ring
        have hcosγ_le : Real.cos γ ≤ Real.cos γ1 :=
          Real.strictAntiOn_cos.antitoneOn ⟨by rw [hγ1_def]; norm_num, by rw [hγ1_def]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ hγ_ge
        have hcosγ_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        have hV1 : 1 ≤ V.1 := hV
        have hprod_le : V.1 * Real.cos γ * Real.cos φ ≤ V.1 * Real.cos γ1 := by
          have h1 : Real.cos γ * Real.cos φ ≤ Real.cos γ1 := by
            have := Real.cos_le_one φ; nlinarith only [hcosγ_le, hcosγ_nn, this]
          nlinarith only [h1, hV1]
        -- `h(s) = 2 F1 s + 2 (1 - s cos γ1)` decreases on `[V.1, s1]` to `2 F1 s1 > 0.065`!
        let h : ℝ → ℝ := fun s => 2 * F1 s + 2 * (1 - s * Real.cos γ1)
        have hh_dec : h s1 ≤ h V.1 := by
          have hcont : ContinuousOn h (Set.Icc V.1 s1) :=
            (continuousOn_const.mul (continuousOn_F1.mono (fun x hx => le_trans hV hx.1))).add
              (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun x => 2 * (√(x ^ 2 - 1) / x - Real.cos γ1))
            hVs1 hcont (fun x hx => by
              have h1 := (hasDerivAt_F1 (lt_of_le_of_lt hV hx.1)).const_mul 2
              have h2 : HasDerivAt (fun t : ℝ => 2 * (1 - t * Real.cos γ1)) (-2 * Real.cos γ1) x := by
                convert ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).mul_const (Real.cos γ1))).const_mul 2 using 1; ring
              convert h1.add h2 using 1; ring)
          have hc1 : 1 < c := lt_of_le_of_lt hV hc.1
          have hgam_le : gammaRad c ≤ γ1 := by
            have h1 : gammaRad s1 = γ1 := by
              unfold gammaRad; rw [hs1_def, one_div_one_div, Real.arccos_cos (by rw [hγ1_def]; norm_num) (by rw [hγ1_def]; linarith [Real.pi_gt_three])]
            rw [← h1]; exact monotoneOn_gammaRad hc1.le hs1_ge1 hc.2.le
          have hsin_le : √(c ^ 2 - 1) / c ≤ Real.cos γ1 := by
            rw [← sin_gammaRad hc1.le]
            have hm := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [gammaRad_nonneg c, Real.pi_pos], (gammaRad_lt_half_pi hc1.le).le⟩
              ⟨by linarith [Real.pi_pos], by rw [hγ1_def]; linarith [Real.pi_gt_three]⟩ hgam_le
            have hs45 := sin_le_poly5 (x := (9 / 20 : ℝ)) (by norm_num)
            have hc45 := one_sub_sq_div_two_le_cos (x := (9 / 20 : ℝ)) (by norm_num)
            norm_num at hs45 hc45; linarith
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hVs1))] at hslope
          nlinarith only [hslope, hsin_le, hVs1]
        have hh_s1 : h s1 = 2 * F1 s1 := by dsimp [h]; rw [hs1_def, one_div_mul_cancel (ne_of_gt hcγ1)]; ring
        have hsum_lin : 2 * (1 - V.1 * Real.cos γ1) ≤ distHalfPlaneExt (-γ) (V.1, φ) + distHalfPlaneExt γ (V.1, φ) := by
          have hcomb : V.1 * Real.cos (φ - -γ) + V.1 * Real.cos (φ - γ) = 2 * (V.1 * Real.cos γ * Real.cos φ) := by
            calc V.1 * Real.cos (φ - -γ) + V.1 * Real.cos (φ - γ)
                = V.1 * (Real.cos (φ - -γ) + Real.cos (φ - γ)) := by ring
              _ = V.1 * (2 * Real.cos γ * Real.cos φ) := by rw [hadd]
              _ = 2 * (V.1 * Real.cos γ * Real.cos φ) := by ring
          linarith only [hlin1, hlin2, hcomb, hprod_le]
        dsimp [h] at hh_dec hh_s1; linarith
    rcases le_or_gt 0 φV with hφ0 | hφneg
    · exact hmain φV hφ0
    · have h := hmain (-φV) (by linarith)
      have h1 : distHalfPlaneExt (-γ) (V.1, -φV) = distHalfPlaneExt γ (V.1, φV) := distHalfPlaneExt_neg γ (V.1, φV)
      have h2 : distHalfPlaneExt γ (V.1, -φV) = distHalfPlaneExt (-γ) (V.1, φV) := by
        simpa using distHalfPlaneExt_neg (-γ) (V.1, φV)
      rw [h1, h2] at h; linarith

end MPSHorseshoe.Proofs
end
