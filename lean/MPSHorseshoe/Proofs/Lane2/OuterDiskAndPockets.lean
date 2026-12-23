/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.Auxiliary
public import MPSHorseshoe.Proofs.Lane2.TrigBounds

/-!
# Outer-Disk Containment (Proposition 2.1), Covered Arcs & Pockets (Lemma 6.1), and `ℋ¹` Geometry

Proofs with Mathlib's `MeasureTheory.Measure.hausdorffMeasure`:
- `prop_2_1_outer_disk_proof` (Proposition 2.1);
- `lem_6_1_pockets_proof` (Lemma 6.1);
- Reusable `ℋ¹` contraction and lower-bound lemmas (`horseshoeSet_isCompetitor`,
  `horseshoeSet_H1_le`, `projClosedDisk_H1_lt_of_not_subset`, `circleSet_H1_ge`,
  `projCircle_lipschitz_omegaExt`) for Theorem 3.1 and Section 8 closure.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Elementary `unitPt` and Horseshoe Geometry -/

lemma norm_unitPt (θ : ℝ) : ‖unitPt θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [unitPt]
  have h : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [h, Real.sqrt_one]

lemma unitPt_add (a b : ℝ) : unitPt (a + b) = unitPt a * unitPt b := by
  apply Complex.ext
  · simp [unitPt, Real.cos_add]
  · simp [unitPt, Real.sin_add]; ring

lemma unitPt_sub (a b : ℝ) : unitPt (a - b) = unitPt a * unitPt (-b) := by
  rw [sub_eq_add_neg, unitPt_add]

lemma unitPt_two_pi_sub (a : ℝ) : unitPt (2 * Real.pi - a) = unitPt (-a) := by
  apply Complex.ext <;> simp [unitPt, Real.cos_sub, Real.sin_sub]

lemma dist_unitPt_eq (a b : ℝ) : dist (unitPt a) (unitPt b) = 2 * |Real.sin ((a - b) / 2)| := by
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp only [unitPt, Complex.sub_re, Complex.sub_im]
  have h1 : (Real.cos a - Real.cos b) * (Real.cos a - Real.cos b) +
      (Real.sin a - Real.sin b) * (Real.sin a - Real.sin b) =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    have hc : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    have hsq : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((a - b) / 2)
      have h2 : 2 * ((a - b) / 2) = a - b := by ring
      rw [h2] at this
      have hcs := Real.cos_sq_add_sin_sq ((a - b) / 2)
      nlinarith
    have ha := Real.cos_sq_add_sin_sq a
    have hb := Real.cos_sq_add_sin_sq b
    rw [mul_pow, sq_abs]
    nlinarith
  rw [h1, Real.sqrt_sq (by positivity)]

lemma lipschitzWith_unitPt : LipschitzWith 1 unitPt := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [dist_unitPt_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  have hNonneg : ∀ u : ℝ, 0 ≤ u → |Real.sin u| ≤ u := by
    intro u hu
    rw [abs_le]
    refine ⟨?_, Real.sin_le hu⟩
    have hMono : MonotoneOn (fun t : ℝ => t + Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.add Real.continuous_sin).continuousOn
      · exact fun t _ => ((hasDerivAt_id t).add (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt (fun x : ℝ => x + Real.sin x) (1 + Real.cos t) t :=
          (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        linarith [Real.neg_one_le_cos t]
    have h0 := hMono (le_rfl : (0 : ℝ) ≤ 0) hu hu
    simp only [Real.sin_zero, add_zero] at h0
    linarith
  have h : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := by
    rcases le_total 0 ((a - b) / 2) with h0 | h0
    · rw [abs_of_nonneg h0]; exact hNonneg _ h0
    · rw [abs_of_nonpos h0, ← abs_neg, ← Real.sin_neg]
      exact hNonneg _ (by linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma continuous_unitPt : Continuous unitPt :=
  lipschitzWith_unitPt.continuous

lemma alphaStar_mem {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < alphaStar R r ∧ alphaStar R r < Real.pi / 2 := by
  unfold alphaStar
  have h0 : 0 < (R - r) / R := div_pos (by linarith) (by linarith)
  have h1 : (R - r) / R < 1 := (div_lt_one (by linarith)).2 (by linarith)
  constructor
  · exact Real.arccos_pos.2 h1
  · exact Real.arccos_lt_pi_div_two.2 h0

lemma cos_alphaStar {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    Real.cos (alphaStar R r) = (R - r) / R := by
  unfold alphaStar
  exact Real.cos_arccos (by have : 0 < (R - r) / R := div_pos (by linarith) (by linarith); linarith)
    (le_of_lt ((div_lt_one (by linarith)).2 (by linarith)))

lemma sin_alphaStar {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    Real.sin (alphaStar R r) = Real.sqrt (2 * R * r - r ^ 2) / R := by
  unfold alphaStar
  rw [Real.sin_arccos]
  have hRpos : 0 < R := by linarith
  have h : 1 - ((R - r) / R) ^ 2 = (2 * R * r - r ^ 2) / R ^ 2 := by
    field_simp; ring
  rw [h, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hRpos)]

lemma tStar_pos {R r : ℝ} (hr : 0 < r) (hR : r < R) : 0 < tStar R r := by
  unfold tStar
  have h : r ^ 2 < 2 * R * r - r ^ 2 := by nlinarith
  have h2 : r < Real.sqrt (2 * R * r - r ^ 2) := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (le_of_lt hr)).symm
      _ < Real.sqrt (2 * R * r - r ^ 2) := Real.sqrt_lt_sqrt (by positivity) h
  linarith

lemma halfG1_eq_alpha_form {R : ℝ} (hR : 1 < R) :
    halfG1 R = alphaStar R 1 - 1 + (1 - Real.sin (alphaStar R 1)) / Real.cos (alphaStar R 1) := by
  unfold halfG1 r1Val F1 R1Val
  have hρ : 0 < R - 1 := by linarith
  have hRpos : 0 < R := by linarith
  have hα := alphaStar_mem (by norm_num : (0 : ℝ) < 1) hR
  have hcos := cos_alphaStar (by norm_num : (0 : ℝ) < 1) hR
  have hsin := sin_alphaStar (by norm_num : (0 : ℝ) < 1) hR
  have hcos_pos : 0 < Real.cos (alphaStar R 1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα.2⟩
  have hinv : 1 / (R / (R - 1)) = (R - 1) / R := by field_simp
  have hsq : Real.sqrt ((R / (R - 1)) ^ 2 - 1) = Real.sqrt (2 * R - 1) / (R - 1) := by
    have h1 : (R / (R - 1)) ^ 2 - 1 = (2 * R - 1) / (R - 1) ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by linarith), Real.sqrt_sq (le_of_lt hρ)]
  rw [hinv, hsq]
  have hαdef : Real.arccos ((R - 1) / R) = alphaStar R 1 := rfl
  rw [hαdef, hsin, hcos]
  have h2R : 2 * R * 1 - 1 ^ 2 = 2 * R - 1 := by ring
  rw [h2R]
  field_simp
  ring

lemma halfG1_pos {R : ℝ} (hR : 1 < R) : 0 < halfG1 R := by
  rw [halfG1_eq_alpha_form hR]
  have hα := alphaStar_mem (by norm_num : (0 : ℝ) < 1) hR
  -- Show `f(x) = x - 1 + (1 - sin x) / cos x` has `f(0) = 0` and `f'(x) > 0` on `(0, π/2)`.
  let f : ℝ → ℝ := fun x => x - 1 + (1 - Real.sin x) / Real.cos x
  have hDeriv : ∀ x ∈ Set.Icc (0 : ℝ) (alphaStar R 1),
      HasDerivAt f (Real.sin x / (1 + Real.sin x)) x := by
    intro x hx
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hα.2⟩
    have hcos_ne : Real.cos x ≠ 0 := ne_of_gt hcos_pos
    have h1 : HasDerivAt (fun t => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t => 1 - Real.sin t) (-Real.cos x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_sin x)
      convert h using 1; ring
    have h3 : HasDerivAt (fun t => (1 - Real.sin t) / Real.cos t)
        ((-Real.cos x * Real.cos x - (1 - Real.sin x) * (-Real.sin x)) / Real.cos x ^ 2) x :=
      h2.div (Real.hasDerivAt_cos x) hcos_ne
    have h4 := h1.add h3
    convert h4 using 1
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos]))⟩
    have h1sin_ne : 1 + Real.sin x ≠ 0 := by linarith
    have hcs := Real.cos_sq_add_sin_sq x
    field_simp
    nlinarith
  have hStrict : StrictMonoOn f (Set.Icc 0 (alphaStar R 1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hDeriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (by linarith [hα.2, Real.pi_pos]))
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have := hStrict ⟨le_rfl, le_of_lt hα.1⟩ ⟨le_of_lt hα.1, le_rfl⟩ hα.1
  simpa [f, hf0] using this

lemma G1_pos {R : ℝ} (hR : 1 < R) : 0 < G1 R := by
  unfold G1; linarith [halfG1_pos hR]

lemma horseshoeLen_add_G1 {R : ℝ} (hR : 1 < R) :
    horseshoeLen R 1 + (R - 1) * G1 R = 2 * Real.pi * (R - 1) := by
  unfold horseshoeLen tStar G1
  rw [halfG1_eq_alpha_form hR]
  have hcos := cos_alphaStar (by norm_num : (0 : ℝ) < 1) hR
  have hsin := sin_alphaStar (by norm_num : (0 : ℝ) < 1) hR
  have hRpos : 0 < R := by linarith
  have hρpos : 0 < R - 1 := by linarith
  rw [hcos, hsin]
  have h2R : 2 * R * 1 - 1 ^ 2 = 2 * R - 1 := by ring
  rw [h2R]
  field_simp
  ring

lemma horseshoeLen_lt_two_pi_rho {R : ℝ} (hR : 1 < R) :
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) := by
  have h1 := horseshoeLen_add_G1 hR
  have h2 := G1_pos hR
  nlinarith

/-! ### `horseshoeSet R r` Is a Valid Competitor with `H1 ≤ ENNReal.ofReal (horseshoeLen R r)` -/

lemma horseshoeSet_isCompetitor {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    IsCompetitor R r (horseshoeSet R r) := by
  have hα := alphaStar_mem hr hR
  have ht := tStar_pos hr hR
  have hρ : 0 < R - r := by linarith
  let arc : Set ℂ := (fun θ => (R - r) • unitPt θ) '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r)
  let seg1 : Set ℂ := (fun t => (R - r) • unitPt (alphaStar R r) + t • unitPt (alphaStar R r - Real.pi / 2)) ''
    Set.Icc (0 : ℝ) (tStar R r)
  let seg2 : Set ℂ := (fun t => (R - r) • unitPt (-alphaStar R r) + t • unitPt (-alphaStar R r + Real.pi / 2)) ''
    Set.Icc (0 : ℝ) (tStar R r)
  have hEqSet : horseshoeSet R r = arc ∪ seg1 ∪ seg2 := by
    ext z
    simp only [horseshoeSet, arc, seg1, seg2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ((⟨θ, hθ, rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩)
      · exact Or.inl (Or.inl ⟨θ, hθ, rfl⟩)
      · exact Or.inl (Or.inr ⟨t, ht', rfl⟩)
      · exact Or.inr ⟨t, ht', rfl⟩
    · rintro ((⟨θ, hθ, rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩)
      · exact Or.inl (Or.inl ⟨θ, hθ, rfl⟩)
      · exact Or.inl (Or.inr ⟨t, ht', rfl⟩)
      · exact Or.inr ⟨t, ht', rfl⟩
  have harc_comp : IsCompact arc :=
    isCompact_Icc.image (continuous_unitPt.const_smul (R - r))
  have hseg1_comp : IsCompact seg1 :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hseg2_comp : IsCompact seg2 :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have harc_conn : IsConnected arc :=
    (isConnected_Icc (by linarith [hα.2])).image _ (continuous_unitPt.const_smul (R - r)).continuousOn
  have hseg1_conn : IsConnected seg1 :=
    (isConnected_Icc (le_of_lt ht)).image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hseg2_conn : IsConnected seg2 :=
    (isConnected_Icc (le_of_lt ht)).image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hMeet1 : (arc ∩ seg1).Nonempty := by
    refine ⟨(R - r) • unitPt (alphaStar R r), ?_, ?_⟩
    · exact ⟨alphaStar R r, ⟨le_rfl, by linarith [hα.2]⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, le_of_lt ht⟩, by simp⟩
  have hMeet2 : ((arc ∪ seg1) ∩ seg2).Nonempty := by
    refine ⟨(R - r) • unitPt (-alphaStar R r), Or.inl ?_, ?_⟩
    · refine ⟨2 * Real.pi - alphaStar R r, ⟨by linarith [hα.2], le_rfl⟩, ?_⟩
      dsimp only
      rw [unitPt_two_pi_sub]
    · exact ⟨0, ⟨le_rfl, le_of_lt ht⟩, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hEqSet]; exact (harc_comp.union hseg1_comp).union hseg2_comp
  · rw [hEqSet]
    have h12 : IsConnected (arc ∪ seg1) :=
      ⟨harc_conn.nonempty.mono Set.subset_union_left,
       harc_conn.isPreconnected.union' hMeet1 hseg1_conn.isPreconnected⟩
    exact ⟨h12.nonempty.mono Set.subset_union_left,
      h12.isPreconnected.union' hMeet2 hseg2_conn.isPreconnected⟩
  · intro Q hQ
    rw [circleSet, Metric.mem_sphere, dist_zero_right] at hQ
    have hQne : Q ≠ 0 := by intro h0; rw [h0, norm_zero] at hQ; linarith
    let φ : ℝ := Complex.arg Q
    have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc Q
    have hQeq : Q = R • unitPt φ := by
      have h1 := Complex.norm_mul_exp_arg_mul_I Q
      rw [hQ] at h1
      rw [← h1]
      apply Complex.ext <;> simp [unitPt, φ, Complex.exp_mul_I, Complex.real_smul,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    by_cases hBig : alphaStar R r ≤ |φ|
    · -- Covered by the circular arc.
      let θ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
      have hθ_mem : θ ∈ Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r) := by
        simp only [θ]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hBig
          exact ⟨hBig, by linarith [hφ_mem.2, hα.2]⟩
        · push Not at h0
          rw [abs_of_neg h0] at hBig
          exact ⟨by linarith [hφ_mem.1, hα.2], by linarith⟩
      have huEq : unitPt θ = unitPt φ := by
        simp only [θ]
        split_ifs with h0
        · rfl
        · apply Complex.ext <;> simp [unitPt, Real.cos_add, Real.sin_add]
      refine ⟨(R - r) • unitPt θ, ?_, ?_⟩
      · rw [hEqSet]; exact Or.inl (Or.inl ⟨θ, hθ_mem, rfl⟩)
      · rw [hQeq, huEq, dist_eq_norm, ← sub_smul, norm_smul, norm_unitPt, mul_one,
          Real.norm_eq_abs]
        have : R - r - R = -r := by ring
        rw [this, abs_neg, abs_of_pos hr]
    · -- `|φ| < alphaStar R r`: covered by `seg1` (for `0 ≤ φ`) or `seg2` (for `φ < 0`).
      push Not at hBig
      have hcosα := cos_alphaStar hr hR
      have hsinα := sin_alphaStar hr hR
      -- Common helper: for any `ψ ∈ [0, α]`, `∃ t ∈ [0, tStar R r]` with
      -- `(R cos(α - ψ) - (R - r))^2 + (R sin(α - ψ) - t)^2 ≤ r^2`.
      have hSegCover : ∀ ψ : ℝ, 0 ≤ ψ → ψ < alphaStar R r →
          ∃ t ∈ Set.Icc (0 : ℝ) (tStar R r),
            (R * Real.cos (alphaStar R r - ψ) - (R - r)) ^ 2 +
            (R * Real.sin (alphaStar R r - ψ) - t) ^ 2 ≤ r ^ 2 := by
        intro ψ hψ0 hψα
        let θ : ℝ := alphaStar R r - ψ
        have hθ0 : 0 < θ := by linarith
        have hθα : θ ≤ alphaStar R r := by linarith
        by_cases hProj : R * Real.sin θ ≤ tStar R r
        · refine ⟨R * Real.sin θ, ⟨by
            have hsin_pos : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ0, by linarith [hα.2]⟩
            nlinarith, hProj⟩, ?_⟩
          have hcos_ge : Real.cos (alphaStar R r) ≤ Real.cos θ :=
            Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ0) (by linarith [hα.2]) hθα
          have h1 : 0 ≤ R * Real.cos θ - (R - r) := by
            have hRne : R ≠ 0 := by linarith
            have : R * Real.cos (alphaStar R r) = R - r := by rw [hcosα]; field_simp
            nlinarith
          have h2 : R * Real.cos θ - (R - r) ≤ r := by
            have := Real.cos_le_one θ; nlinarith
          nlinarith
        · push Not at hProj
          refine ⟨tStar R r, ⟨le_of_lt ht, le_rfl⟩, ?_⟩
          have htLtR : tStar R r < R := by
            have hRne : R ≠ 0 := by linarith
            have : tStar R r + r = R * Real.sin (alphaStar R r) := by
              rw [hsinα]; unfold tStar; field_simp; ring
            have := Real.sin_le_one (alphaStar R r)
            nlinarith
          let θ1 : ℝ := Real.arcsin (tStar R r / R)
          have hsinθ1 : Real.sin θ1 = tStar R r / R :=
            Real.sin_arcsin (by have : 0 < tStar R r / R := div_pos ht (by linarith); linarith)
              (le_of_lt ((div_lt_one (by linarith)).2 htLtR))
          have hθ1_pos : 0 < θ1 := by
            have h0eq : (0 : ℝ) = Real.arcsin 0 := by simp
            rw [h0eq]
            exact Real.arcsin_lt_arcsin (by norm_num) (div_pos ht (by linarith))
              (le_of_lt ((div_lt_one (by linarith)).2 htLtR))
          have hθ1_lt_θ : θ1 < θ := by
            have h1 : Real.sin θ1 < Real.sin θ := by
              rw [hsinθ1]; exact (div_lt_iff₀ (by linarith)).2 (by linarith [hProj])
            by_contra hge
            push Not at hge
            have hle : Real.sin θ ≤ Real.sin θ1 :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.arcsin_le_pi_div_two (tStar R r / R)]) hge
            linarith
          have hcosθ1_le : Real.cos θ1 ≤ 1 := Real.cos_le_one θ1
          have hcosθ1_pos : 0 ≤ Real.cos θ1 :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, Real.arcsin_le_pi_div_two _⟩
          have hsin_α_θ1 : 0 < Real.sin (alphaStar R r - θ1) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])
          have hsin_α_θ : 0 ≤ Real.sin (alphaStar R r - θ) :=
            Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hα.2]⟩
          have hsin_θ_θ1 : 0 ≤ Real.sin (θ - θ1) :=
            Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hα.2]⟩
          -- Define `h(x) := (R - r) * cos x + tStar R r * sin x`
          let hlin (x : ℝ) : ℝ := (R - r) * Real.cos x + tStar R r * Real.sin x
          have hIdent : Real.sin (alphaStar R r - θ1) * hlin θ =
              Real.sin (alphaStar R r - θ) * hlin θ1 + Real.sin (θ - θ1) * hlin (alphaStar R r) := by
            simp only [hlin, Real.sin_sub]
            have hc1 := Real.cos_sq_add_sin_sq (alphaStar R r)
            have hc2 := Real.cos_sq_add_sin_sq θ
            have hc3 := Real.cos_sq_add_sin_sq θ1
            ring
          -- Note `hlin x ≥ hlin α ↔ (R cos x - (R - r))² + (R sin x - tStar)² ≤ r²`.
          have hQuadEq : ∀ x : ℝ,
              (R * Real.cos x - (R - r)) ^ 2 + (R * Real.sin x - tStar R r) ^ 2 - r ^ 2 =
              2 * R * (hlin (alphaStar R r) - hlin x) := by
            intro x
            have h1 : (R - r) ^ 2 + (tStar R r) ^ 2 - r ^ 2 =
                2 * R * hlin (alphaStar R r) - R ^ 2 := by
              simp only [hlin, hcosα, hsinα]
              unfold tStar
              have hsq : Real.sqrt (2 * R * r - r ^ 2) ^ 2 = 2 * R * r - r ^ 2 :=
                Real.sq_sqrt (by nlinarith)
              have hRne : R ≠ 0 := by linarith
              have hC : R * ((R - r) / R) = R - r := mul_div_cancel₀ _ hRne
              have hS : R * (Real.sqrt (2 * R * r - r ^ 2) / R) = Real.sqrt (2 * R * r - r ^ 2) :=
                mul_div_cancel₀ _ hRne
              calc (R - r) ^ 2 + (Real.sqrt (2 * R * r - r ^ 2) - r) ^ 2 - r ^ 2
                  = (R - r) ^ 2 + Real.sqrt (2 * R * r - r ^ 2) ^ 2 - 2 * r * Real.sqrt (2 * R * r - r ^ 2) := by ring
                _ = (R - r) ^ 2 + (2 * R * r - r ^ 2) - 2 * r * Real.sqrt (2 * R * r - r ^ 2) := by rw [hsq]
                _ = 2 * ((R - r) ^ 2 + (2 * R * r - r ^ 2) - r * Real.sqrt (2 * R * r - r ^ 2)) - R ^ 2 := by ring
                _ = 2 * ((R - r) ^ 2 + Real.sqrt (2 * R * r - r ^ 2) ^ 2 - r * Real.sqrt (2 * R * r - r ^ 2)) - R ^ 2 := by rw [hsq]
                _ = 2 * ((R - r) * (R * ((R - r) / R)) + (Real.sqrt (2 * R * r - r ^ 2) - r) *
                      (R * (Real.sqrt (2 * R * r - r ^ 2) / R))) - R ^ 2 := by rw [hC, hS]; ring
                _ = 2 * R * ((R - r) * ((R - r) / R) + (Real.sqrt (2 * R * r - r ^ 2) - r) *
                      (Real.sqrt (2 * R * r - r ^ 2) / R)) - R ^ 2 := by ring
            have hcs := Real.cos_sq_add_sin_sq x
            simp only [hlin] at h1 ⊢
            calc (R * Real.cos x - (R - r)) ^ 2 + (R * Real.sin x - tStar R r) ^ 2 - r ^ 2
                = R ^ 2 * (Real.cos x ^ 2 + Real.sin x ^ 2) + ((R - r) ^ 2 + tStar R r ^ 2 - r ^ 2) -
                    2 * R * ((R - r) * Real.cos x + tStar R r * Real.sin x) := by ring
              _ = R ^ 2 * 1 + (2 * R * ((R - r) * Real.cos (alphaStar R r) + tStar R r * Real.sin (alphaStar R r)) - R ^ 2) -
                    2 * R * ((R - r) * Real.cos x + tStar R r * Real.sin x) := by rw [hcs, h1]
              _ = 2 * R * ((R - r) * Real.cos (alphaStar R r) + tStar R r * Real.sin (alphaStar R r) -
                    ((R - r) * Real.cos x + tStar R r * Real.sin x)) := by ring
          have hBase1 : hlin (alphaStar R r) ≤ hlin θ1 := by
            have hq := hQuadEq θ1
            have hL : (R * Real.cos θ1 - (R - r)) ^ 2 + (R * Real.sin θ1 - tStar R r) ^ 2 ≤ r ^ 2 := by
              rw [hsinθ1]
              have hRne : R ≠ 0 := by linarith
              have h0 : R * (tStar R r / R) - tStar R r = 0 := by rw [mul_div_cancel₀ _ hRne, sub_self]
              rw [h0]
              have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
              rw [h0sq, add_zero]
              have hcos_ge : Real.cos (alphaStar R r) ≤ Real.cos θ1 :=
                Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ1_pos) (by linarith [hα.2]) (by linarith)
              have hA : 0 ≤ R * Real.cos θ1 - (R - r) := by
                have hRcos : R * Real.cos (alphaStar R r) = R - r := by
                  rw [hcosα, mul_div_cancel₀ _ hRne]
                have hMul : R * Real.cos (alphaStar R r) ≤ R * Real.cos θ1 :=
                  mul_le_mul_of_nonneg_left hcos_ge (by linarith)
                linarith
              have hB : R * Real.cos θ1 - (R - r) ≤ r := by
                have hMul : R * Real.cos θ1 ≤ R * 1 := mul_le_mul_of_nonneg_left hcosθ1_le (by linarith)
                linarith
              have hSqLe : (R * Real.cos θ1 - (R - r)) ^ 2 ≤ r ^ 2 := by nlinarith
              exact hSqLe
            have hNeg : 2 * R * (hlin (alphaStar R r) - hlin θ1) ≤ 0 := by linarith
            have h2R : (0 : ℝ) < 2 * R := by linarith
            have hDiff : hlin (alphaStar R r) - hlin θ1 ≤ 0 := nonpos_of_mul_nonpos_right hNeg h2R
            linarith
          have hSumSin : Real.sin (alphaStar R r - θ1) ≤ Real.sin (alphaStar R r - θ) + Real.sin (θ - θ1) := by
            have hAdd : alphaStar R r - θ1 = (alphaStar R r - θ) + (θ - θ1) := by ring
            rw [hAdd, Real.sin_add]
            have hc1 : Real.sin (alphaStar R r - θ) * Real.cos (θ - θ1) ≤ Real.sin (alphaStar R r - θ) * 1 :=
              mul_le_mul_of_nonneg_left (Real.cos_le_one _) hsin_α_θ
            have hc2 : Real.cos (alphaStar R r - θ) * Real.sin (θ - θ1) ≤ 1 * Real.sin (θ - θ1) :=
              mul_le_mul_of_nonneg_right (Real.cos_le_one _) hsin_θ_θ1
            linarith
          have hlin_α_nn : 0 ≤ hlin (alphaStar R r) := by
            simp only [hlin, hcosα, hsinα]
            have h1 : 0 ≤ (R - r) * ((R - r) / R) := mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
            have h2 : 0 ≤ tStar R r * (Real.sqrt (2 * R * r - r ^ 2) / R) :=
              mul_nonneg (le_of_lt ht) (div_nonneg (Real.sqrt_nonneg _) (by linarith))
            linarith
          have hMain : hlin (alphaStar R r) ≤ hlin θ := by
            have h1 : Real.sin (alphaStar R r - θ1) * hlin (alphaStar R r) ≤
                Real.sin (alphaStar R r - θ1) * hlin θ := by
              rw [hIdent]
              have hStep1 : Real.sin (alphaStar R r - θ1) * hlin (alphaStar R r) ≤
                  (Real.sin (alphaStar R r - θ) + Real.sin (θ - θ1)) * hlin (alphaStar R r) :=
                mul_le_mul_of_nonneg_right hSumSin hlin_α_nn
              have hStep2 : Real.sin (alphaStar R r - θ) * hlin (alphaStar R r) ≤
                  Real.sin (alphaStar R r - θ) * hlin θ1 :=
                mul_le_mul_of_nonneg_left hBase1 hsin_α_θ
              linarith
            exact le_of_mul_le_mul_left h1 hsin_α_θ1
          have hQ := hQuadEq θ
          have hProd : 2 * R * (hlin (alphaStar R r) - hlin θ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
      by_cases hφ0 : 0 ≤ φ
      · rw [abs_of_nonneg hφ0] at hBig
        obtain ⟨t, htMem, hSq⟩ := hSegCover φ hφ0 hBig
        refine ⟨(R - r) • unitPt (alphaStar R r) + t • unitPt (alphaStar R r - Real.pi / 2), ?_, ?_⟩
        · rw [hEqSet]; exact Or.inl (Or.inr ⟨t, htMem, rfl⟩)
        · rw [hQeq, dist_eq_norm]
          have hRot : ‖(R - r) • unitPt (alphaStar R r) + t • unitPt (alphaStar R r - Real.pi / 2) - R • unitPt φ‖ ^ 2 =
              (R * Real.cos (alphaStar R r - φ) - (R - r)) ^ 2 + (R * Real.sin (alphaStar R r - φ) - t) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [unitPt, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
            have hca := Real.cos_sq_add_sin_sq (alphaStar R r)
            have hcp := Real.cos_sq_add_sin_sq φ
            have hcd := Real.cos_sub (alphaStar R r) φ
            have hsd := Real.sin_sub (alphaStar R r) φ
            have hcsd := Real.cos_sq_add_sin_sq (alphaStar R r - φ)
            rw [hcd, hsd]
            set ca := Real.cos (alphaStar R r)
            set sa := Real.sin (alphaStar R r)
            set cp := Real.cos φ
            set sp := Real.sin φ
            calc ((R - r) * ca + t * sa - R * cp) * ((R - r) * ca + t * sa - R * cp) +
                ((R - r) * sa + t * -ca - R * sp) * ((R - r) * sa + t * -ca - R * sp)
                = ((R - r) ^ 2 + t ^ 2) * (ca ^ 2 + sa ^ 2) + R ^ 2 * (cp ^ 2 + sp ^ 2) -
                    2 * R * (R - r) * (ca * cp + sa * sp) - 2 * R * t * (sa * cp - ca * sp) := by ring
              _ = ((R - r) ^ 2 + t ^ 2) * 1 + R ^ 2 * 1 -
                    2 * R * (R - r) * (ca * cp + sa * sp) - 2 * R * t * (sa * cp - ca * sp) := by rw [hca, hcp]
              _ = R ^ 2 * ((ca * cp + sa * sp) ^ 2 + (sa * cp - ca * sp) ^ 2) +
                    ((R - r) ^ 2 + t ^ 2) - 2 * R * (R - r) * (ca * cp + sa * sp) - 2 * R * t * (sa * cp - ca * sp) := by
                    have h1 : (ca * cp + sa * sp) ^ 2 + (sa * cp - ca * sp) ^ 2 = (ca ^ 2 + sa ^ 2) * (cp ^ 2 + sp ^ 2) := by ring
                    rw [h1, hca, hcp]; ring
              _ = (R * (ca * cp + sa * sp) - (R - r)) ^ 2 + (R * (sa * cp - ca * sp) - t) ^ 2 := by ring
          exact le_of_sq_le_sq (hRot.symm ▸ hSq) (le_of_lt hr)
      · push Not at hφ0
        rw [abs_of_neg hφ0] at hBig
        obtain ⟨t, htMem, hSq⟩ := hSegCover (-φ) (by linarith) hBig
        refine ⟨(R - r) • unitPt (-alphaStar R r) + t • unitPt (-alphaStar R r + Real.pi / 2), ?_, ?_⟩
        · rw [hEqSet]; exact Or.inr ⟨t, htMem, rfl⟩
        · rw [hQeq, dist_eq_norm]
          have hRot : ‖(R - r) • unitPt (-alphaStar R r) + t • unitPt (-alphaStar R r + Real.pi / 2) - R • unitPt φ‖ ^ 2 =
              (R * Real.cos (alphaStar R r - (-φ)) - (R - r)) ^ 2 + (R * Real.sin (alphaStar R r - (-φ)) - t) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [unitPt, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero, Real.cos_neg, Real.sin_neg, neg_neg,
              Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
            have hca := Real.cos_sq_add_sin_sq (alphaStar R r)
            have hcp := Real.cos_sq_add_sin_sq φ
            have hcd := Real.cos_sub (alphaStar R r) (-φ)
            have hsd := Real.sin_sub (alphaStar R r) (-φ)
            simp only [Real.cos_neg, Real.sin_neg] at hcd hsd
            rw [hcd, hsd]
            set ca := Real.cos (alphaStar R r)
            set sa := Real.sin (alphaStar R r)
            set cp := Real.cos φ
            set sp := Real.sin φ
            calc ((R - r) * ca + t * sa - R * cp) * ((R - r) * ca + t * sa - R * cp) +
                ((R - r) * -sa + t * ca - R * sp) * ((R - r) * -sa + t * ca - R * sp)
                = ((R - r) ^ 2 + t ^ 2) * (ca ^ 2 + sa ^ 2) + R ^ 2 * (cp ^ 2 + sp ^ 2) -
                    2 * R * (R - r) * (ca * cp - sa * sp) - 2 * R * t * (sa * cp + ca * sp) := by ring
              _ = ((R - r) ^ 2 + t ^ 2) * 1 + R ^ 2 * 1 -
                    2 * R * (R - r) * (ca * cp - sa * sp) - 2 * R * t * (sa * cp + ca * sp) := by rw [hca, hcp]
              _ = R ^ 2 * ((ca * cp - sa * sp) ^ 2 + (sa * cp + ca * sp) ^ 2) +
                    ((R - r) ^ 2 + t ^ 2) - 2 * R * (R - r) * (ca * cp - sa * sp) - 2 * R * t * (sa * cp + ca * sp) := by
                    have h1 : (ca * cp - sa * sp) ^ 2 + (sa * cp + ca * sp) ^ 2 = (ca ^ 2 + sa ^ 2) * (cp ^ 2 + sp ^ 2) := by ring
                    rw [h1, hca, hcp]; ring
              _ = (R * (ca * cp + sa * -sp) - (R - r)) ^ 2 + (R * (sa * cp - ca * -sp) - t) ^ 2 := by ring
          exact le_of_sq_le_sq (hRot.symm ▸ hSq) (le_of_lt hr)

/-- `ℋ¹(Σ_H(R, r)) ≤ ENNReal.ofReal (L_H(R, r))`. -/
lemma horseshoeSet_H1_le {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    H1 (horseshoeSet R r) ≤ ENNReal.ofReal (horseshoeLen R r) := by
  have hα := alphaStar_mem hr hR
  have ht := tStar_pos hr hR
  have hρ : 0 < R - r := by linarith
  let fArc : ℝ → ℂ := fun θ => (R - r) • unitPt θ
  let fSeg1 : ℝ → ℂ := fun t => (R - r) • unitPt (alphaStar R r) + t • unitPt (alphaStar R r - Real.pi / 2)
  let fSeg2 : ℝ → ℂ := fun t => (R - r) • unitPt (-alphaStar R r) + t • unitPt (-alphaStar R r + Real.pi / 2)
  have hfArc_lip : LipschitzWith (Real.toNNReal (R - r)) fArc := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [fArc, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      Real.coe_toNNReal _ (le_of_lt hρ)]
    have h := lipschitzWith_unitPt.dist_le_mul a b
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at h ⊢
    exact mul_le_mul_of_nonneg_left h (le_of_lt hρ)
  have hfSeg1_lip : LipschitzWith 1 fSeg1 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [fSeg1, dist_eq_norm, NNReal.coe_one, one_mul]
    have h1 : (R - r) • unitPt (alphaStar R r) + a • unitPt (alphaStar R r - Real.pi / 2) -
        ((R - r) • unitPt (alphaStar R r) + b • unitPt (alphaStar R r - Real.pi / 2)) =
        (a - b) • unitPt (alphaStar R r - Real.pi / 2) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [h1, norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs]
  have hfSeg2_lip : LipschitzWith 1 fSeg2 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [fSeg2, dist_eq_norm, NNReal.coe_one, one_mul]
    have h1 : (R - r) • unitPt (-alphaStar R r) + a • unitPt (-alphaStar R r + Real.pi / 2) -
        ((R - r) • unitPt (-alphaStar R r) + b • unitPt (-alphaStar R r + Real.pi / 2)) =
        (a - b) • unitPt (-alphaStar R r + Real.pi / 2) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [h1, norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs]
  have hSub : horseshoeSet R r ⊆
      fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r) ∪
      fSeg1 '' Set.Icc (0 : ℝ) (tStar R r) ∪
      fSeg2 '' Set.Icc (0 : ℝ) (tStar R r) := by
    intro z hz
    simp only [horseshoeSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, fArc, fSeg1, fSeg2] at hz ⊢
    rcases hz with (⟨θ, hθ, rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩
    · exact Or.inl (Or.inl ⟨θ, hθ, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht', rfl⟩)
    · exact Or.inr ⟨t, ht', rfl⟩
  have h1 : H1 (fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r)) ≤
      ENNReal.ofReal (2 * (Real.pi - alphaStar R r) * (R - r)) := by
    unfold H1
    calc MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r))
        ≤ (Real.toNNReal (R - r) : ENNReal) ^ (1 : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r)) :=
          hfArc_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) _
      _ = ENNReal.ofReal (R - r) * ENNReal.ofReal (2 * Real.pi - alphaStar R r - alphaStar R r) := by
          rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
          rfl
      _ = ENNReal.ofReal (2 * (Real.pi - alphaStar R r) * (R - r)) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hρ)]
          congr 1; ring
  have h2 : H1 (fSeg1 '' Set.Icc (0 : ℝ) (tStar R r)) ≤ ENNReal.ofReal (tStar R r) := by
    unfold H1
    calc MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (fSeg1 '' Set.Icc (0 : ℝ) (tStar R r))
        ≤ (1 : ENNReal) ^ (1 : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (0 : ℝ) (tStar R r)) := by
          simpa using hfSeg1_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Set.Icc (0 : ℝ) (tStar R r))
      _ = ENNReal.ofReal (tStar R r) := by
          rw [ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real,
            Real.volume_Icc, sub_zero]
  have h3 : H1 (fSeg2 '' Set.Icc (0 : ℝ) (tStar R r)) ≤ ENNReal.ofReal (tStar R r) := by
    unfold H1
    calc MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (fSeg2 '' Set.Icc (0 : ℝ) (tStar R r))
        ≤ (1 : ENNReal) ^ (1 : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (0 : ℝ) (tStar R r)) := by
          simpa using hfSeg2_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Set.Icc (0 : ℝ) (tStar R r))
      _ = ENNReal.ofReal (tStar R r) := by
          rw [ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real,
            Real.volume_Icc, sub_zero]
  calc H1 (horseshoeSet R r)
      ≤ H1 (fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r) ∪
            fSeg1 '' Set.Icc (0 : ℝ) (tStar R r) ∪
            fSeg2 '' Set.Icc (0 : ℝ) (tStar R r)) := MeasureTheory.measure_mono hSub
    _ ≤ H1 (fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r) ∪
            fSeg1 '' Set.Icc (0 : ℝ) (tStar R r)) +
        H1 (fSeg2 '' Set.Icc (0 : ℝ) (tStar R r)) := MeasureTheory.measure_union_le _ _
    _ ≤ H1 (fArc '' Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r)) +
        H1 (fSeg1 '' Set.Icc (0 : ℝ) (tStar R r)) +
        H1 (fSeg2 '' Set.Icc (0 : ℝ) (tStar R r)) :=
        add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal (2 * (Real.pi - alphaStar R r) * (R - r)) +
        ENNReal.ofReal (tStar R r) + ENNReal.ofReal (tStar R r) :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (horseshoeLen R r) := by
        rw [← ENNReal.ofReal_add (by nlinarith [hα.2]) (le_of_lt ht),
            ← ENNReal.ofReal_add (by nlinarith [hα.2]) (le_of_lt ht)]
        unfold horseshoeLen; congr 1; ring

/-! ### Radial Projections `projClosedDisk` & `projCircle`, Strict Contraction, and Proposition 2.1 -/

lemma projClosedDisk_lipschitz_one {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (projClosedDisk R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul]
  -- Prove `‖projClosedDisk R x - projClosedDisk R y‖² ≤ ‖x - y‖²` via inner product.
  have hSq : ‖projClosedDisk R x - projClosedDisk R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hNormSq : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
      intro a b
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have hCS : ∀ a b : ℂ, a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := by
      intro a b
      have h1 : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
      exact le_of_sq_le_sq h1 (by positivity)
    simp only [projClosedDisk]
    split_ifs with hx hy hy
    · exact le_rfl
    · have hy0 : 0 < ‖y‖ := lt_trans hR (lt_of_not_ge hy)
      set c := R / ‖y‖
      have hc0 : 0 < c := div_pos hR hy0
      have hc1 : c < 1 := (div_lt_one hy0).2 (lt_of_not_ge hy)
      rw [hNormSq, hNormSq]
      have hcy : c * ‖y‖ = R := div_mul_cancel₀ R (ne_of_gt hy0)
      have hnc : ‖c • y‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hcy]
      rw [hnc]
      have hdot : x.re * (c • y).re + x.im * (c • y).im = c * (x.re * y.re + x.im * y.im) := by
        simp [Complex.real_smul]; ring
      rw [hdot]
      have hcs := hCS x y
      nlinarith [sq_nonneg (‖y‖ - R)]
    · have hx0 : 0 < ‖x‖ := lt_trans hR (lt_of_not_ge hx)
      set c := R / ‖x‖
      have hc0 : 0 < c := div_pos hR hx0
      have hc1 : c < 1 := (div_lt_one hx0).2 (lt_of_not_ge hx)
      rw [hNormSq, hNormSq]
      have hcx : c * ‖x‖ = R := div_mul_cancel₀ R (ne_of_gt hx0)
      have hnc : ‖c • x‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hcx]
      rw [hnc]
      have hdot : (c • x).re * y.re + (c • x).im * y.im = c * (x.re * y.re + x.im * y.im) := by
        simp [Complex.real_smul]; ring
      rw [hdot]
      have hcs := hCS x y
      nlinarith [sq_nonneg (‖x‖ - R)]
    · -- `R < ‖x‖` and `R < ‖y‖`
      have hx0 : 0 < ‖x‖ := lt_trans hR (lt_of_not_ge hx)
      have hy0 : 0 < ‖y‖ := lt_trans hR (lt_of_not_ge hy)
      rw [hNormSq, hNormSq]
      have hnx : ‖(R / ‖x‖) • x‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hx0)]; field_simp
      have hny : ‖(R / ‖y‖) • y‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hy0)]; field_simp
      rw [hnx, hny]
      have hdot : ((R / ‖x‖) • x).re * ((R / ‖y‖) • y).re + ((R / ‖x‖) • x).im * ((R / ‖y‖) • y).im =
          (R ^ 2 / (‖x‖ * ‖y‖)) * (x.re * y.re + x.im * y.im) := by
        simp [Complex.real_smul]; ring
      rw [hdot]
      have hcs := hCS x y
      have hRatio : R ^ 2 / (‖x‖ * ‖y‖) ≤ 1 := by
        rw [div_le_one (mul_pos hx0 hy0)]; nlinarith
      have hNonneg : 0 ≤ ‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im) := by linarith
      have hMain : R ^ 2 * 2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) / (‖x‖ * ‖y‖) ≤
          2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) := by
        have : R ^ 2 * 2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) / (‖x‖ * ‖y‖) =
            (R ^ 2 / (‖x‖ * ‖y‖)) * (2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im))) := by ring
        rw [this]
        nlinarith
      have hRewrite : R ^ 2 + R ^ 2 - 2 * (R ^ 2 / (‖x‖ * ‖y‖) * (x.re * y.re + x.im * y.im)) =
          R ^ 2 * 2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) / (‖x‖ * ‖y‖) := by
        have hne : ‖x‖ * ‖y‖ ≠ 0 := ne_of_gt (mul_pos hx0 hy0)
        field_simp; ring
      rw [hRewrite]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (projClosedDisk R x - projClosedDisk R y), norm_nonneg (x - y)]

lemma projClosedDisk_lipschitz_outer {R S : ℝ} (hR : 0 < R) (hRS : R < S) :
    LipschitzOnWith (Real.toNNReal (R / S))
      (projClosedDisk R) {z : ℂ | S ≤ ‖z‖} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Set.mem_ofPred_eq] at hx hy
  have hS : 0 < S := lt_trans hR hRS
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hS hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hS hy
  have hnx : ¬‖x‖ ≤ R := by linarith
  have hny : ¬‖y‖ ≤ R := by linarith
  simp only [projClosedDisk, hnx, hny, ↓reduceIte,
    Real.coe_toNNReal _ (div_nonneg (le_of_lt hR) (le_of_lt hS)), dist_eq_norm]
  have hSq : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 ≤ (R / S) ^ 2 * ‖x - y‖ ^ 2 := by
    have hNormSq : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
      intro a b
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have hCS : x.re * y.re + x.im * y.im ≤ ‖x‖ * ‖y‖ := by
      have h1 : (x.re * y.re + x.im * y.im) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg (x.re * y.im - x.im * y.re)]
      exact le_of_sq_le_sq h1 (by positivity)
    rw [hNormSq, hNormSq]
    have h1 : ‖(R / ‖x‖) • x‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hx0)]; field_simp
    have h2 : ‖(R / ‖y‖) • y‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hy0)]; field_simp
    rw [h1, h2]
    have hdot : ((R / ‖x‖) • x).re * ((R / ‖y‖) • y).re + ((R / ‖x‖) • x).im * ((R / ‖y‖) • y).im =
        (R ^ 2 / (‖x‖ * ‖y‖)) * (x.re * y.re + x.im * y.im) := by
      simp [Complex.real_smul]; ring
    rw [hdot]
    have hR2 : R ^ 2 + R ^ 2 - 2 * (R ^ 2 / (‖x‖ * ‖y‖) * (x.re * y.re + x.im * y.im)) =
        (R ^ 2 / (‖x‖ * ‖y‖)) * (2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im))) := by
      have hne : ‖x‖ * ‖y‖ ≠ 0 := ne_of_gt (mul_pos hx0 hy0)
      field_simp; ring
    rw [hR2]
    have hBound : R ^ 2 / (‖x‖ * ‖y‖) ≤ (R / S) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (mul_pos hx0 hy0) (sq_pos_of_pos hS)]
      have hSxy : S ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
      exact mul_le_mul_of_nonneg_left hSxy (sq_nonneg R)
    have hNN : 0 ≤ 2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) := by linarith
    have hSqDiff : 2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)) ≤
        ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x.re * y.re + x.im * y.im) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    calc (R ^ 2 / (‖x‖ * ‖y‖)) * (2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im)))
        ≤ (R / S) ^ 2 * (2 * (‖x‖ * ‖y‖ - (x.re * y.re + x.im * y.im))) :=
          mul_le_mul_of_nonneg_right hBound hNN
      _ ≤ (R / S) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x.re * y.re + x.im * y.im)) :=
          mul_le_mul_of_nonneg_left hSqDiff (sq_nonneg _)
  have hRHS_nn : 0 ≤ R / S * ‖x - y‖ := mul_nonneg (div_nonneg (le_of_lt hR) (by linarith)) (norm_nonneg _)
  have hSq' : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 ≤ (R / S * ‖x - y‖) ^ 2 := by
    rw [mul_pow]; exact hSq
  exact le_of_sq_le_sq hSq' hRHS_nn

lemma projCircle_lipschitz_omegaExt {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzOnWith 1 (projCircle ρ) (omegaExt ρ) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx hy
  have hEqx : projCircle ρ x = projClosedDisk ρ x := by
    simp only [projCircle, projClosedDisk]
    split_ifs with hle
    · have heq : ‖x‖ = ρ := le_antisymm hle hx
      rw [heq, div_self (ne_of_gt hρ), one_smul]
    · rfl
  have hEqy : projCircle ρ y = projClosedDisk ρ y := by
    simp only [projCircle, projClosedDisk]
    split_ifs with hle
    · have heq : ‖y‖ = ρ := le_antisymm hle hy
      rw [heq, div_self (ne_of_gt hρ), one_smul]
    · rfl
  rw [hEqx, hEqy]
  exact (projClosedDisk_lipschitz_one hρ).dist_le_mul x y

lemma projClosedDisk_isCompetitor {R r : ℝ} (hr : 0 < r) (hR : r < R)
    {S : Set ℂ} (hComp : IsCompetitor R r S) :
    IsCompetitor R r (projClosedDisk R '' S) := by
  have hLip := projClosedDisk_lipschitz_one (lt_trans hr hR)
  refine ⟨hComp.1.image hLip.continuous, hComp.2.1.image _ hLip.continuous.continuousOn, ?_⟩
  intro Q hQ
  obtain ⟨p, hp, hdist⟩ := hComp.2.2 Q hQ
  refine ⟨projClosedDisk R p, ⟨p, hp, rfl⟩, ?_⟩
  have hQfix : projClosedDisk R Q = Q := by
    rw [circleSet, Metric.mem_sphere, dist_zero_right] at hQ
    simp [projClosedDisk, hQ]
  rw [← hQfix]
  calc dist (projClosedDisk R p) (projClosedDisk R Q)
      ≤ 1 * dist p Q := by simpa using hLip.dist_le_mul p Q
    _ ≤ r := by linarith

lemma projClosedDisk_H1_le {R : ℝ} (hR : 0 < R) (S : Set ℂ) :
    H1 (projClosedDisk R '' S) ≤ H1 S := by
  unfold H1
  simpa using (projClosedDisk_lipschitz_one hR).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) S

/-- Strict `ℋ¹`-shortening under `projClosedDisk R` whenever `S` is a compact connected competitor
    with `H1 S ≠ ⊤` and `¬S ⊆ closedDisk R` (used in both Prop 2.1 and Thm 3.1!). -/
lemma projClosedDisk_H1_lt_of_not_subset {R : ℝ} (hR : 1 < R) {S : Set ℂ}
    (hComp : IsCompetitor R 1 S) (hFin : H1 S ≠ ⊤) (hNotSub : ¬S ⊆ closedDisk R) :
    H1 (projClosedDisk R '' S) < H1 S := by
  have hRpos : 0 < R := by linarith
  obtain ⟨p0, hp0S, hp0Out⟩ := Set.not_subset.1 hNotSub
  simp only [closedDisk, Metric.mem_closedBall, dist_zero_right, not_le] at hp0Out
  set R0 : ℝ := ‖p0‖
  have hR0 : R < R0 := hp0Out
  -- First note `0 < H1 S` since no single point covers `circleSet R` for `R > 1`.
  have hH1_pos : 0 < H1 S := by
    -- Pick two opposite points `R` and `-R` on `circleSet R`. Their covering points in `S` have dist ≥ 2(R - 1) > 0.
    obtain ⟨a, haS, haD⟩ := hComp.2.2 (R : ℂ) (by simp [circleSet, abs_of_pos hRpos])
    obtain ⟨b, hbS, hbD⟩ := hComp.2.2 (-(R : ℂ)) (by simp [circleSet, abs_of_pos hRpos])
    have hab : 2 * (R - 1) ≤ dist a b := by
      have htri := dist_triangle (R : ℂ) a (-(R : ℂ))
      have htri2 := dist_triangle a b (-(R : ℂ))
      have h2R : dist (R : ℂ) (-(R : ℂ)) = 2 * R := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [dist_comm a (R : ℂ)] at haD
      linarith
    let f : ℂ → ℝ := fun z => dist a z
    have hf_lip : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y; simp only [f, NNReal.coe_one, one_mul, Real.dist_eq]
      rw [dist_comm a x, dist_comm a y]
      exact abs_dist_sub_le x y a
    have hIcc : Set.Icc (0 : ℝ) (dist a b) ⊆ f '' S := by
      have hConn : IsConnected (f '' S) := hComp.2.1.image f hf_lip.continuous.continuousOn
      have h0 : (0 : ℝ) ∈ f '' S := ⟨a, haS, by simp [f]⟩
      have hd : dist a b ∈ f '' S := ⟨b, hbS, rfl⟩
      exact hConn.isPreconnected.Icc_subset h0 hd
    have hpos : ENNReal.ofReal (dist a b) ≤ H1 S := by
      calc ENNReal.ofReal (dist a b)
          = MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (0 : ℝ) (dist a b)) := by
              rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc, sub_zero]
        _ ≤ MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (f '' S) := MeasureTheory.measure_mono hIcc
        _ ≤ H1 S := by simpa [H1] using hf_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) S
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by linarith)) hpos
  by_cases hDisj : (S ∩ closedDisk R).Nonempty
  · obtain ⟨q0, hq0S, hq0In⟩ := hDisj
    simp only [closedDisk, Metric.mem_closedBall, dist_zero_right] at hq0In
    set R1 : ℝ := (R + R0) / 2 with hR1_def
    have hRR1 : R < R1 := by linarith [hR1_def]
    have hR1R0 : R1 < R0 := by linarith [hR1_def]
    let U : Set ℂ := S ∩ {z : ℂ | R1 < ‖z‖}
    let V : Set ℂ := S \ U
    have hU_meas : MeasurableSet U :=
      hComp.1.isClosed.measurableSet.inter (isOpen_lt continuous_const continuous_norm).measurableSet
    have hSplit : H1 S = H1 U + H1 V := by
      have h1 : S = U ∪ V := (Set.union_sdiff_cancel Set.inter_subset_left).symm
      rw [h1]
      exact MeasureTheory.measure_union disjoint_sdiff_self_right (hComp.1.isClosed.measurableSet.diff hU_meas)
    let g : ℂ → ℝ := fun z => max ‖z‖ R1
    have hg_lip : LipschitzWith 1 g := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [g, NNReal.coe_one, one_mul, Real.dist_eq]
      calc |max ‖x‖ R1 - max ‖y‖ R1|
          ≤ |‖x‖ - ‖y‖| := abs_max_sub_max_le_abs ‖x‖ ‖y‖ R1
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
        _ = dist x y := (dist_eq_norm x y).symm
    have hIoc : Set.Ioc R1 R0 ⊆ g '' U := by
      have hConn : IsConnected (g '' S) := hComp.2.1.image g hg_lip.continuous.continuousOn
      have hL : R1 ∈ g '' S := ⟨q0, hq0S, max_eq_right (by linarith)⟩
      have hR' : R0 ∈ g '' S := ⟨p0, hp0S, max_eq_left (le_of_lt hR1R0)⟩
      intro t ht
      obtain ⟨z, hzS, hgz⟩ := hConn.isPreconnected.Icc_subset hL hR' ⟨le_of_lt ht.1, ht.2⟩
      have hzU : z ∈ U := by
        refine ⟨hzS, ?_⟩
        by_contra hle
        have hle' : ‖z‖ ≤ R1 := not_lt.mp hle
        have : g z = R1 := max_eq_right hle'
        linarith [ht.1]
      exact ⟨z, hzU, hgz⟩
    have hU_pos : 0 < H1 U := by
      have hge : ENNReal.ofReal (R0 - R1) ≤ H1 U := by
        calc ENNReal.ofReal (R0 - R1)
            = MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Ioc R1 R0) := by
                rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Ioc]
          _ ≤ MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (g '' U) := MeasureTheory.measure_mono hIoc
          _ ≤ H1 U := by simpa [H1] using hg_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) U
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by linarith)) hge
    have hU_fin : H1 U ≠ ⊤ := ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono Set.inter_subset_left)
    have hV_fin : H1 V ≠ ⊤ := ne_top_of_le_ne_top hFin (MeasureTheory.measure_mono Set.sdiff_subset)
    have hProjU : H1 (projClosedDisk R '' U) ≤ ENNReal.ofReal (R / R1) * H1 U := by
      have hSub : U ⊆ {z : ℂ | R1 ≤ ‖z‖} := fun z hz => by
        show R1 ≤ ‖z‖; exact le_of_lt hz.2
      have hLipOn := (projClosedDisk_lipschitz_outer hRpos hRR1).mono hSub
      unfold H1
      have h := hLipOn.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
      rw [ENNReal.rpow_one] at h
      exact h
    have hProjV : H1 (projClosedDisk R '' V) ≤ H1 V := projClosedDisk_H1_le hRpos V
    have hImg : projClosedDisk R '' S = projClosedDisk R '' U ∪ projClosedDisk R '' V := by
      rw [← Set.image_union, Set.union_sdiff_cancel Set.inter_subset_left]
    have hRatioLt : ENNReal.ofReal (R / R1) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ((div_lt_one (by linarith)).2 hRR1)
    have hStrictU : ENNReal.ofReal (R / R1) * H1 U < H1 U := by
      calc ENNReal.ofReal (R / R1) * H1 U < 1 * H1 U :=
            ENNReal.mul_lt_mul_left (ne_of_gt hU_pos) hU_fin hRatioLt
        _ = H1 U := one_mul _
    calc H1 (projClosedDisk R '' S)
        ≤ H1 (projClosedDisk R '' U) + H1 (projClosedDisk R '' V) := by
            rw [hImg]; exact MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (R / R1) * H1 U + H1 V := add_le_add hProjU hProjV
      _ < H1 U + H1 V := ENNReal.add_lt_add_right hV_fin hStrictU
      _ = H1 S := hSplit.symm
  · obtain ⟨zMin, hzMinS, hzMin⟩ := hComp.1.exists_isMinOn hComp.2.1.nonempty continuous_norm.continuousOn
    set Smin : ℝ := ‖zMin‖
    have hSmin_gt : R < Smin := by
      by_contra hle
      push Not at hle
      exact hDisj ⟨zMin, hzMinS, by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hle⟩
    have hSub : S ⊆ {z : ℂ | Smin ≤ ‖z‖} := fun z hz => hzMin hz
    have hLipOn := (projClosedDisk_lipschitz_outer hRpos hSmin_gt).mono hSub
    have hProjS : H1 (projClosedDisk R '' S) ≤ ENNReal.ofReal (R / Smin) * H1 S := by
      unfold H1
      have h := hLipOn.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
      rw [ENNReal.rpow_one] at h
      exact h
    have hRatioLt : ENNReal.ofReal (R / Smin) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ((div_lt_one (by linarith)).2 hSmin_gt)
    calc H1 (projClosedDisk R '' S)
        ≤ ENNReal.ofReal (R / Smin) * H1 S := hProjS
      _ < 1 * H1 S := ENNReal.mul_lt_mul_left (ne_of_gt hH1_pos) hFin hRatioLt
      _ = H1 S := one_mul _

/-- **Proposition 2.1 (Outer-Disk Containment):** -/
theorem prop_2_1_outer_disk_proof
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    S ⊆ closedDisk R ∧
    H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) ∧
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) := by
  have hH1_le : H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) :=
    le_trans (hS.2 (horseshoeSet R 1) (horseshoeSet_isCompetitor (by norm_num) hR))
      (horseshoeSet_H1_le (by norm_num) hR)
  have hFin : H1 S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH1_le
  have hSub : S ⊆ closedDisk R := by
    by_contra hNot
    have hLt := projClosedDisk_H1_lt_of_not_subset hR hS.1 hFin hNot
    have hGe := hS.2 (projClosedDisk R '' S) (projClosedDisk_isCompetitor (by norm_num) hR hS.1)
    exact not_lt_of_ge hGe hLt
  exact ⟨hSub, hH1_le, horseshoeLen_lt_two_pi_rho hR⟩

/-! ### Lower Bound `2πρ ≤ ℋ¹(∂B_ρ(0))` (for Theorem 3.1, Case 1) -/

lemma circleSet_H1_ge {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (2 * Real.pi * ρ) ≤ H1 (circleSet ρ) := by
  -- For every `N ≥ 3`, split `circleSet ρ` into `N` pairwise disjoint measurable half-open arcs
  -- `A_k = {ρ • unitPt θ | θ ∈ [2π k / N, 2π (k+1) / N)}`. Each `A_k` projects 1-Lipschitzly onto
  -- a real interval of length `2 ρ sin(π / N)`, giving `ENNReal.ofReal (2 N ρ sin(π/N)) ≤ H1 (circleSet ρ)`.
  -- Letting `N → ∞` yields `2πρ ≤ H1 (circleSet ρ)`.
  have hStep : ∀ N : ℕ, 3 ≤ N →
      ENNReal.ofReal (2 * (N : ℝ) * ρ * Real.sin (Real.pi / (N : ℝ))) ≤ H1 (circleSet ρ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let θStep : ℝ := 2 * Real.pi / (N : ℝ)
    have hθ_pos : 0 < θStep := div_pos (by positivity) hNpos
    -- Injectivity of `θ ↦ ρ • unitPt θ` on `[0, 2π)`:
    have hUnitInj : ∀ {a b : ℝ}, 0 ≤ a → a < 2 * Real.pi → 0 ≤ b → b < 2 * Real.pi →
        ρ • unitPt a = ρ • unitPt b → a = b := by
      intro a b ha0 ha2 hb0 hb2 heq
      have hu : unitPt a = unitPt b := smul_right_injective ℂ (ne_of_gt hρ) heq
      have hdist : dist (unitPt a) (unitPt b) = 0 := by rw [hu, dist_self]
      rw [dist_unitPt_eq] at hdist
      have hsin0 : Real.sin ((a - b) / 2) = 0 := by
        have : |Real.sin ((a - b) / 2)| = 0 := by linarith
        exact abs_eq_zero.1 this
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨k, hk⟩ := hsin0
      have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have h1 : k < 1 := by exact_mod_cast hk_lt
        have h2 : -1 < k := by exact_mod_cast hk_gt
        omega
      subst hk0
      simp at hk; linarith
    -- Define `A k = (ρ • unitPt '' [k θStep, (k+1) θStep]) \ {ρ • unitPt ((k+1) θStep)}`:
    let A (k : Fin N) : Set ℂ :=
      ((fun θ => ρ • unitPt θ) '' Set.Icc ((k.val : ℝ) * θStep) (((k.val : ℝ) + 1) * θStep)) \
        {ρ • unitPt (((k.val : ℝ) + 1) * θStep)}
    have hA_meas : ∀ k : Fin N, MeasurableSet (A k) := by
      intro k
      exact ((isCompact_Icc.image (continuous_unitPt.const_smul ρ)).isClosed.measurableSet).diff
        isClosed_singleton.measurableSet
    have hA_eq_Ico : ∀ k : Fin N,
        A k = (fun θ => ρ • unitPt θ) '' Set.Ico ((k.val : ℝ) * θStep) (((k.val : ℝ) + 1) * θStep) := by
      intro k
      have hk1 : ((k.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k.isLt
      have hEnd : ((k.val : ℝ) + 1) * θStep ≤ 2 * Real.pi := by
        calc ((k.val : ℝ) + 1) * (2 * Real.pi / (N : ℝ))
            ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_right hk1 (le_of_lt hθ_pos)
          _ = 2 * Real.pi := mul_div_cancel₀ _ (ne_of_gt hNpos)
      ext z
      simp only [A, Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · rintro ⟨⟨θ, ⟨h1, h2⟩, rfl⟩, hne⟩
        refine ⟨θ, ⟨h1, lt_of_le_of_ne h2 (fun heq => hne (by rw [heq]))⟩, rfl⟩
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨θ, ⟨h1, le_of_lt h2⟩, rfl⟩, ?_⟩
        intro heq
        by_cases hFull : ((k.val : ℝ) + 1) * θStep = 2 * Real.pi
        · have h2pi : unitPt (2 * Real.pi) = unitPt 0 := by apply Complex.ext <;> simp [unitPt]
          rw [hFull, h2pi] at heq
          have hθ0 : θ = 0 := hUnitInj (le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hθ_pos)) h1)
            (by linarith) le_rfl (by positivity) heq
          have hkpos : (0 : ℝ) < (k.val : ℝ) * θStep := by
            have hk_ne : k.val ≠ 0 := by
              intro h0
              have : (1 : ℝ) * θStep = 2 * Real.pi := by simpa [h0] using hFull
              simp only [θStep] at this
              have : (N : ℝ) = 1 := by
                have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
                field_simp at this; nlinarith
              have : N = 1 := by exact_mod_cast this
              omega
            exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk_ne) hθ_pos
          linarith
        · have hlt2pi : ((k.val : ℝ) + 1) * θStep < 2 * Real.pi := lt_of_le_of_ne hEnd hFull
          have heqθ := hUnitInj (le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hθ_pos)) h1)
            (lt_trans h2 hlt2pi) (by positivity) hlt2pi heq
          linarith
    have hA_disj : Pairwise fun k₁ k₂ : Fin N => Disjoint (A k₁) (A k₂) := by
      intro k₁ k₂ hne
      rw [hA_eq_Ico, hA_eq_Ico, Set.disjoint_left]
      rintro z ⟨θ₁, hθ1, rfl⟩ ⟨θ₂, hθ2, heq⟩
      have hk1 : ((k₁.val : ℝ) + 1) * θStep ≤ 2 * Real.pi := by
        have hle : ((k₁.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k₁.isLt
        calc ((k₁.val : ℝ) + 1) * (2 * Real.pi / (N : ℝ))
            ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_right hle (le_of_lt hθ_pos)
          _ = 2 * Real.pi := mul_div_cancel₀ _ (ne_of_gt hNpos)
      have hk2 : ((k₂.val : ℝ) + 1) * θStep ≤ 2 * Real.pi := by
        have hle : ((k₂.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k₂.isLt
        calc ((k₂.val : ℝ) + 1) * (2 * Real.pi / (N : ℝ))
            ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_right hle (le_of_lt hθ_pos)
          _ = 2 * Real.pi := mul_div_cancel₀ _ (ne_of_gt hNpos)
      have hθEq : θ₁ = θ₂ := hUnitInj
        (le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hθ_pos)) hθ1.1) (lt_of_lt_of_le hθ1.2 hk1)
        (le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hθ_pos)) hθ2.1) (lt_of_lt_of_le hθ2.2 hk2)
        heq.symm
      subst hθEq
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have h1 : ((k₁.val : ℝ) + 1) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
        nlinarith [hθ1.2, hθ2.1]
      · have h1 : ((k₂.val : ℝ) + 1) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
        nlinarith [hθ2.2, hθ1.1]
    have hA_sub : (⋃ k : Fin N, A k) ⊆ circleSet ρ := by
      refine Set.iUnion_subset (fun k => ?_)
      rw [hA_eq_Ico]
      rintro _ ⟨θ, _, rfl⟩
      simp [circleSet, norm_unitPt, abs_of_pos hρ]
    have hA_ge : ∀ k : Fin N, ENNReal.ofReal (2 * ρ * Real.sin (Real.pi / (N : ℝ))) ≤ H1 (A k) := by
      intro k
      let mid : ℝ := ((k.val : ℝ) + 1 / 2) * θStep
      let fk : ℂ → ℝ := fun z => (z * unitPt (-mid)).im
      have hfk_lip : LipschitzWith 1 fk := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        simp only [fk, NNReal.coe_one, one_mul, Real.dist_eq, ← Complex.sub_im, ← sub_mul]
        calc |((x - y) * unitPt (-mid)).im|
            ≤ ‖(x - y) * unitPt (-mid)‖ := Complex.abs_im_le_norm _
          _ = ‖x - y‖ * ‖unitPt (-mid)‖ := norm_mul _ _
          _ = dist x y := by rw [norm_unitPt, mul_one, dist_eq_norm]
      have hIco : Set.Ico (-(ρ * Real.sin (Real.pi / (N : ℝ)))) (ρ * Real.sin (Real.pi / (N : ℝ))) ⊆
          fk '' A k := by
        rw [hA_eq_Ico]
        intro y hy
        have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
          Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hNpos)
            (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
        have hy_div_ge : -Real.sin (Real.pi / (N : ℝ)) ≤ y / ρ :=
          (le_div_iff₀ hρ).2 (by linarith [hy.1])
        have hy_div_lt : y / ρ < Real.sin (Real.pi / (N : ℝ)) :=
          (div_lt_iff₀ hρ).2 (by linarith [hy.2])
        set δ : ℝ := Real.arcsin (y / ρ)
        have hπN0 : 0 ≤ Real.pi / (N : ℝ) := div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hNpos)
        have hπN : Real.pi / (N : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          nlinarith [Real.pi_pos]
        have hδ_ge : -(Real.pi / (N : ℝ)) ≤ δ := by
          have h1 : -(Real.pi / (N : ℝ)) = Real.arcsin (-Real.sin (Real.pi / (N : ℝ))) := by
            rw [← Real.sin_neg, Real.arcsin_sin (by linarith) (by linarith)]
          rw [h1]
          exact Real.arcsin_le_arcsin hy_div_ge
        have hδ_lt : δ < Real.pi / (N : ℝ) := by
          have h1 : Real.pi / (N : ℝ) = Real.arcsin (Real.sin (Real.pi / (N : ℝ))) :=
            (Real.arcsin_sin (by linarith) hπN).symm
          rw [h1]
          exact Real.arcsin_lt_arcsin (by linarith [Real.sin_le_one (Real.pi / (N : ℝ)), hsin_pos])
            hy_div_lt (Real.sin_le_one _)
        set θ : ℝ := mid + δ
        have hHalfStep : θStep / 2 = Real.pi / (N : ℝ) := by
          dsimp only [θStep]; ring
        have hθ_ge : (k.val : ℝ) * θStep ≤ θ := by
          dsimp only [θ, mid]; linarith
        have hθ_lt : θ < ((k.val : ℝ) + 1) * θStep := by
          dsimp only [θ, mid]; linarith
        refine ⟨ρ • unitPt θ, ⟨θ, ⟨hθ_ge, hθ_lt⟩, rfl⟩, ?_⟩
        simp only [fk, smul_mul_assoc, ← unitPt_add, show θ + -mid = δ by dsimp only [θ]; ring]
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, unitPt]
        rw [Real.sin_arcsin (by linarith [Real.sin_le_one (Real.pi / (N : ℝ))])
          (by linarith [Real.sin_le_one (Real.pi / (N : ℝ))])]
        exact mul_div_cancel₀ y (ne_of_gt hρ)
      calc ENNReal.ofReal (2 * ρ * Real.sin (Real.pi / (N : ℝ)))
          = MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)
              (Set.Ico (-(ρ * Real.sin (Real.pi / (N : ℝ)))) (ρ * Real.sin (Real.pi / (N : ℝ)))) := by
              rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Ico]
              congr 1; ring
        _ ≤ MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (fk '' A k) := MeasureTheory.measure_mono hIco
        _ ≤ H1 (A k) := by simpa [H1] using hfk_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (A k)
    calc ENNReal.ofReal (2 * (N : ℝ) * ρ * Real.sin (Real.pi / (N : ℝ)))
        = ∑ _k : Fin N, ENNReal.ofReal (2 * ρ * Real.sin (Real.pi / (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
            congr 1; ring
      _ ≤ ∑ k : Fin N, H1 (A k) := Finset.sum_le_sum (fun k _ => hA_ge k)
      _ = ∑' k : Fin N, H1 (A k) := (tsum_fintype _).symm
      _ = H1 (⋃ k : Fin N, A k) := (MeasureTheory.measure_iUnion hA_disj hA_meas).symm
      _ ≤ H1 (circleSet ρ) := MeasureTheory.measure_mono hA_sub
  by_cases hTop : H1 (circleSet ρ) = ⊤
  · rw [hTop]; exact le_top
  · rw [← ENNReal.ofReal_toReal hTop]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push Not at hlt
    set ε : ℝ := 2 * Real.pi * ρ - (H1 (circleSet ρ)).toReal
    have hε : 0 < ε := by linarith
    obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.pi ^ 3 * ρ / (3 * ε))
    let N : ℕ := max 3 N0
    have hN3 : 3 ≤ N := le_max_left 3 N0
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge : Real.pi ^ 3 * ρ / (3 * ε) < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 3 N0)
    have hBnd := hStep N hN3
    rw [← ENNReal.ofReal_toReal hTop] at hBnd
    have hReal : 2 * (N : ℝ) * ρ * Real.sin (Real.pi / (N : ℝ)) ≤ (H1 (circleSet ρ)).toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hBnd
    have hSin := sin_ge_deg3 (div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hNpos))
    have hAlg : 2 * (N : ℝ) * ρ * (Real.pi / (N : ℝ) - (Real.pi / (N : ℝ)) ^ 3 / 6) =
        2 * Real.pi * ρ - Real.pi ^ 3 * ρ / (3 * (N : ℝ) ^ 2) := by
      field_simp; ring
    have hErr : Real.pi ^ 3 * ρ / (3 * (N : ℝ) ^ 2) < ε := by
      have h1 : Real.pi ^ 3 * ρ < (N : ℝ) * (3 * ε) := (div_lt_iff₀ (by positivity)).1 hNge
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hMul : 2 * (N : ℝ) * ρ * (Real.pi / (N : ℝ) - (Real.pi / (N : ℝ)) ^ 3 / 6) ≤
        2 * (N : ℝ) * ρ * Real.sin (Real.pi / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hSin (by positivity)
    linarith

/-! ### Lemma 6.1 (Connected Covered Arcs and Closed Trapped Exterior Pockets) -/

/-- A connected set that meets `P` and its complement meets the frontier of `P`. -/
private lemma exists_mem_frontier {A P : Set ℂ} (hA : IsPreconnected A) {x y : ℂ} (hx : x ∈ A) (hxP : x ∈ P)
    (hy : y ∈ A) (hyP : y ∉ P) : ∃ w ∈ A, w ∈ frontier P := by
  by_contra hno
  push Not at hno
  have hcover : A ⊆ interior P ∪ interior Pᶜ := by
    intro z hz
    have h1 := hno z hz
    rw [frontier, Set.mem_diff, not_and_or, not_not] at h1
    rcases h1 with h1 | h1
    · right; rw [interior_compl]; exact h1
    · left; exact h1
  obtain ⟨z, _, hz1, hz2⟩ := hA _ _ isOpen_interior isOpen_interior hcover
    ⟨x, hx, (hcover hx).resolve_right fun h => interior_subset h hxP⟩
    ⟨y, hy, (hcover hy).resolve_left fun h => hyP (interior_subset h)⟩
  exact interior_subset hz2 (interior_subset hz1)

/-- Lemma 6.1 (2) for any bounded open set `P` outside `C` and the closed inner disk whose frontier lies in `C` and on the
    inner circle. The segment from a point of `P` to a point of the outer circle at distance at most one leaves `P` at a
    point of `C`, because a point of the inner circle is too far away. -/
theorem pocket_cover_inclusion (R : ℝ) (C P : Set ℂ) (hR : 1 < R) (hC : IsCompact C)
    (hCsub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hdisj : Disjoint P (C ∪ closedDisk (R - 1))) (hfr : frontier P ⊆ C ∪ circleSet (R - 1)) :
    coveredArc R (closure P) ⊆ coveredArc R C := by
  have hRpos : 0 < R := by linarith
  have hρpos : 0 < R - 1 := by linarith
  have hCn : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx => by
    simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using (hCsub hx).1
  -- a segment from a point of `closure P` that starts inside `P` leaves `P` at a point of `C`
  have key : ∀ x Q : ℂ, ‖Q‖ = R → dist x Q ≤ 1 → R - 1 ≤ ‖x‖ →
      (∃ t₀ ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap x Q t₀ ∈ P) → Q ∈ coveredArc R C := by
    rintro x Q hQ hxQ hx ⟨t₀, ht₀, htP⟩
    have hQP : Q ∉ P := by
      intro hQP
      -- go outward from `Q`: the ray leaves the bounded set `P` at a point of norm at least `R`
      have hray : Set.Nonempty (frontier P ∩ (fun t : ℝ => t • Q) '' Set.Ici 1) := by
        have hconn : IsPreconnected ((fun t : ℝ => t • Q) '' Set.Ici 1) :=
          isPreconnected_Ici.image _ (by fun_prop)
        obtain ⟨M, hM⟩ := hPb.exists_norm_le
        have hout : (max 1 ((M + 1) / R)) • Q ∉ P := by
          intro hmem
          have h1 := hM _ hmem
          rw [norm_smul, hQ, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))] at h1
          have h2 : (M + 1) / R * R ≤ max 1 ((M + 1) / R) * R :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos.le
          rw [div_mul_cancel₀ _ hRpos.ne'] at h2
          linarith
        obtain ⟨w, hw1, hw2⟩ := exists_mem_frontier hconn ⟨1, Set.mem_Ici.2 le_rfl, one_smul _ _⟩ hQP
          ⟨_, Set.mem_Ici.2 (le_max_left _ _), rfl⟩ hout
        exact ⟨w, hw2, hw1⟩
      obtain ⟨z, hz, t, ht, rfl⟩ := hray
      have hzn : ‖t • Q‖ = t * R := by
        rw [norm_smul, hQ, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one ht)]
      have ht1 : (1 : ℝ) ≤ t := ht
      rcases hfr hz with hzC | hzC
      · have h1 := hCn _ hzC
        rw [hzn] at h1
        have : t = 1 := by nlinarith
        subst this
        simp only [one_smul] at hzC
        exact Set.disjoint_left.1 hdisj hQP (Or.inl hzC)
      · simp only [circleSet, Metric.mem_sphere, dist_zero_right] at hzC
        rw [hzn] at hzC; nlinarith
    -- the part of the segment from `t₀` to the end leaves `P`
    have hconn : IsPreconnected ((AffineMap.lineMap x Q : ℝ → ℂ) '' Set.Icc t₀ 1) :=
      isPreconnected_Icc.image _ (AffineMap.lineMap_continuous).continuousOn
    obtain ⟨w, ⟨t, ht, rfl⟩, hwf⟩ := exists_mem_frontier hconn
      ⟨t₀, ⟨le_rfl, ht₀.2.le⟩, rfl⟩ htP ⟨1, ⟨ht₀.2.le, le_rfl⟩, rfl⟩ (by simpa using hQP)
    have hdw : dist (AffineMap.lineMap x Q t : ℂ) Q = (1 - t) * dist x Q := by
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    have ht0 : 0 ≤ t := le_trans ht₀.1 ht.1
    rcases hfr hwf with hwC | hwC
    · exact ⟨by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hQ, _, hwC, by
        rw [hdw]; nlinarith [dist_nonneg (x := x) (y := Q)]⟩
    · -- a point of the inner circle has distance at least one from `Q`
      have hwn : ‖(AffineMap.lineMap x Q t : ℂ)‖ = R - 1 := by
        simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hwC
      have h1 : 1 ≤ dist (AffineMap.lineMap x Q t : ℂ) Q := by
        have h2 := norm_sub_norm_le Q (AffineMap.lineMap x Q t : ℂ)
        have h3 : ‖Q - (AffineMap.lineMap x Q t : ℂ)‖ = dist (AffineMap.lineMap x Q t : ℂ) Q := by
          rw [dist_comm, dist_eq_norm]
        rw [hQ, hwn, h3] at h2; linarith
      rw [hdw] at h1
      have ht00 : t = 0 := by
        by_contra hne
        have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
        have h2 := mul_le_mul_of_nonneg_left hxQ (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
        linarith
      have ht₀0 : t₀ = 0 := le_antisymm (ht00 ▸ ht.1) ht₀.1
      subst ht00
      rw [ht₀0] at htP
      exact absurd hwf (by rw [hP.frontier_eq]; exact fun h => h.2 htP)
  rintro Q ⟨hQ, x, hx, hxQ⟩
  have hQn : ‖Q‖ = R := by simpa [circleSet, Metric.mem_sphere, dist_zero_right] using hQ
  have hxn : R - 1 ≤ ‖x‖ := by
    have h2 := norm_sub_norm_le Q x
    have h3 : ‖Q - x‖ = dist x Q := by rw [dist_comm, dist_eq_norm]
    rw [hQn, h3] at h2; linarith
  by_cases hxC : x ∈ C
  · exact ⟨hQ, x, hxC, hxQ⟩
  by_cases hxP : x ∈ P
  · exact key x Q hQn hxQ hxn ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using hxP⟩
  -- `x` is a frontier point on the inner circle: near `x` the outside of the inner disk belongs to `P`
  have hxf : x ∈ frontier P := by rw [hP.frontier_eq]; exact ⟨hx, hxP⟩
  have hxc : ‖x‖ = R - 1 := by
    rcases hfr hxf with h | h
    · exact absurd h hxC
    · simpa [circleSet, Metric.mem_sphere, dist_zero_right] using h
  -- `Q` lies on the ray through `x`
  have hQx : Q = (R / ‖x‖) • x := by
    have h1 : ‖x - Q‖ = |‖x‖ - ‖Q‖| := by
      refine le_antisymm ?_ (abs_norm_sub_norm_le x Q)
      rw [hxc, hQn, ← dist_eq_norm, show R - 1 - R = -1 by ring, abs_neg, abs_one]; exact hxQ
    have h2 := (sameRay_iff_norm_sub.2 h1).norm_smul_eq
    rw [hQn, hxc] at h2
    rw [hxc, div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul]
  have hClosed : IsClosed (coveredArc R C) := by
    have hEq : coveredArc R C = circleSet R ∩ {Q : ℂ | ∃ x ∈ C, dist x Q ≤ 1} := rfl
    rw [hEq]
    refine Metric.isClosed_sphere.inter ?_
    have : {Q : ℂ | ∃ x ∈ C, dist x Q ≤ 1} = Metric.cthickening 1 C := by
      ext q
      rw [hC.cthickening_eq_biUnion_closedBall zero_le_one]
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, exists_prop, dist_comm]
    rw [this]; exact Metric.isClosed_cthickening
  -- the claim holds for the points of `P` near `x`
  have hcont : ContinuousAt (fun y : ℂ => (R / ‖y‖) • y) x :=
    (continuousAt_const.div continuous_norm.continuousAt (by rw [hxc]; exact hρpos.ne')).smul continuousAt_id
  rw [hQx]
  refine hClosed.closure_subset ((hcont.continuousWithinAt (s := P)).mem_closure hx ?_)
  intro y hy
  have hyρ : R - 1 < ‖y‖ := by
    by_contra hle
    exact Set.disjoint_left.1 hdisj hy (Or.inr (by
      simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using not_lt.1 hle))
  have hy0 : 0 < ‖y‖ := lt_trans hρpos hyρ
  have hyR : ‖y‖ ≤ R := by
    -- otherwise the outward ray from `y` leaves `P` at a point of norm larger than `R`
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM⟩ := hPb.exists_norm_le
    have hMy : ‖y‖ ≤ M := hM y hy
    have hout : ((M + 1) / ‖y‖) • y ∉ P := by
      intro hmem
      have h1 := hM _ hmem
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hy0),
        div_mul_cancel₀ _ hy0.ne'] at h1
      linarith
    have hconn : IsPreconnected ((fun t : ℝ => t • y) '' Set.Ici 1) :=
      isPreconnected_Ici.image _ (by fun_prop)
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := exists_mem_frontier hconn
      ⟨1, Set.mem_Ici.2 le_rfl, one_smul _ _⟩ hy
      ⟨_, Set.mem_Ici.2 ((one_le_div hy0).2 (by linarith)), rfl⟩ hout
    have ht1 : (1 : ℝ) ≤ t := ht
    have hzn : ‖t • y‖ = t * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hbig : R < ‖t • y‖ := by rw [hzn]; nlinarith
    rcases hfr hz with h | h
    · exact absurd (hCn _ h) (not_le.2 hbig)
    · have h2 : ‖t • y‖ = R - 1 := by
        simpa [circleSet, Metric.mem_sphere, dist_zero_right] using h
      linarith
  refine key y _ ?_ ?_ hyρ.le ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using hy⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRpos hy0), div_mul_cancel₀ _ hy0.ne']
  · have h1 : y - (R / ‖y‖) • y = (1 - R / ‖y‖) • y := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
      rw [sub_nonpos, one_le_div hy0]; exact hyR)]
    have : -(1 - R / ‖y‖) * ‖y‖ = R - ‖y‖ := by field_simp; ring
    rw [this]; linarith

/-- **Lemma 6.1 (Connected Covered Arcs and Closed Trapped Exterior Pockets).** -/
theorem lem_6_1_pockets_proof
    (R : ℝ) (hR : 1 < R) (C : Set ℂ)
    (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) :
    (IsCompact (coveredArc R C) ∧ IsConnected (coveredArc R C)) ∧
    (∀ P : Set ℂ,
      IsOpen P → IsPreconnected P → Bornology.IsBounded P →
      Disjoint P (C ∪ closedDisk (R - 1)) → frontier P ⊆ C ∪ circleSet (R - 1) →
      coveredArc R (closure P) ⊆ coveredArc R C) := by
  have hRpos : 0 < R := by linarith
  have hρpos : 0 < R - 1 := by linarith
  refine ⟨⟨?_, ?_⟩, fun P h1 _ h3 h4 h5 =>
    pocket_cover_inclusion R C P hR hC_comp hC_sub h1 h3 h4 h5⟩
  · -- Compactness: `coveredArc R C` is a closed subset of the compact circle `circleSet R`.
    have hClosed : IsClosed (coveredArc R C) := by
      have hEq : coveredArc R C = circleSet R ∩ {Q : ℂ | Metric.infDist Q C ≤ 1} := by
        ext Q
        simp only [coveredArc, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hQ, x, hxC, hxD⟩
          exact ⟨hQ, le_trans (Metric.infDist_le_dist_of_mem hxC) (by simpa [dist_comm] using hxD)⟩
        · rintro ⟨hQ, hInf⟩
          obtain ⟨x, hxC, hxEq⟩ := hC_comp.exists_infDist_eq_dist hC_conn.nonempty Q
          exact ⟨hQ, x, hxC, by rw [dist_comm, ← hxEq]; exact hInf⟩
      rw [hEq]
      exact Metric.isClosed_sphere.inter (isClosed_le (Metric.continuous_infDist_pt C) continuous_const)
    exact (isCompact_sphere (0 : ℂ) R).of_isClosed_subset hClosed (fun _ h => h.1)
  · -- Connectedness: `coveredArc R C = ⋃_{x ∈ C} A_x` where each `A_x = {Q ∈ circleSet R | dist x Q ≤ 1}`
    -- is a connected arc containing `projCircle R x ∈ projCircle R '' C`, and `projCircle R '' C` is connected.
    have hNorm_pos : ∀ x ∈ C, 0 < ‖x‖ := by
      intro x hx
      have h2 := (hC_sub hx).2
      simp only [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at h2
      linarith
    have hProj_cont : ContinuousOn (projCircle R) C := by
      intro x hx
      have hx0 : ‖x‖ ≠ 0 := ne_of_gt (hNorm_pos x hx)
      have hc : ContinuousAt (fun z : ℂ => (R / ‖z‖ : ℝ) • z) x :=
        (continuousAt_const.div continuous_norm.continuousAt hx0).smul continuousAt_id
      exact hc.continuousWithinAt
    let core : Set ℂ := projCircle R '' C
    have hCore_conn : IsConnected core := hC_conn.image (projCircle R) hProj_cont
    have hCore_sub : core ⊆ coveredArc R C := by
      rintro _ ⟨x, hxC, rfl⟩
      have hxIn := hC_sub hxC
      have hle : ‖x‖ ≤ R := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hxIn.1
      have hge : R - 1 ≤ ‖x‖ := by
        simpa [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hxIn.2
      have hx0 : 0 < ‖x‖ := by linarith
      refine ⟨?_, x, hxC, ?_⟩
      · simp only [circleSet, Metric.mem_sphere, dist_zero_right, projCircle, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hRpos hx0)]
        field_simp
      · rw [dist_eq_norm, projCircle]
        have hSub : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul, one_smul]
        rw [hSub, norm_smul, Real.norm_eq_abs]
        have h1 : 1 - R / ‖x‖ ≤ 0 := by
          rw [sub_nonpos, one_le_div hx0]; exact hle
        rw [abs_of_nonpos h1]
        have h2 : -(1 - R / ‖x‖) * ‖x‖ = R - ‖x‖ := by field_simp; ring
        rw [h2]; linarith
    -- For each `x ∈ C`, `A x := {Q ∈ circleSet R | dist x Q ≤ 1}` is connected and contains `projCircle R x`.
    have hAx_conn : ∀ x ∈ C, IsConnected {Q ∈ circleSet R | dist x Q ≤ 1} := by
      intro x hxC
      have hxIn := hC_sub hxC
      have hle : ‖x‖ ≤ R := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hxIn.1
      have hge : R - 1 ≤ ‖x‖ := by
        simpa [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hxIn.2
      have hx0 : 0 < ‖x‖ := by linarith
      let φx : ℝ := Complex.arg x
      have hxEq : x = ‖x‖ • unitPt φx := by
        have h1 := Complex.norm_mul_exp_arg_mul_I x
        rw [← h1]; apply Complex.ext <;> simp [unitPt, φx, Complex.exp_mul_I]
      let c0 : ℝ := (‖x‖ ^ 2 + R ^ 2 - 1) / (2 * ‖x‖ * R)
      have hc0_le1 : c0 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      -- Either `c0 ≤ -1` (whole circle `circleSet R`) or `c0 ∈ (-1, 1]` (arc `[φx - δ, φx + δ]` with `δ = arccos c0`).
      let δ : ℝ := if c0 ≤ -1 then Real.pi else Real.arccos c0
      have hδ_nn : 0 ≤ δ := by
        simp only [δ]; split_ifs
        · exact le_of_lt Real.pi_pos
        · exact Real.arccos_nonneg c0
      have hEqAx : {Q ∈ circleSet R | dist x Q ≤ 1} =
          (fun θ => R • unitPt θ) '' Set.Icc (φx - δ) (φx + δ) := by
        ext Q
        constructor
        · rintro ⟨hQ, hD⟩
          rw [circleSet, Metric.mem_sphere, dist_zero_right] at hQ
          let ψ := Complex.arg (Q * unitPt (-φx))
          have hψ_mem : ψ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
          have hQeq : Q = R • unitPt (φx + ψ) := by
            have hnorm : ‖Q * unitPt (-φx)‖ = R := by rw [norm_mul, hQ, norm_unitPt, mul_one]
            have h1 := Complex.norm_mul_exp_arg_mul_I (Q * unitPt (-φx))
            rw [hnorm] at h1
            have h2 : Q * unitPt (-φx) = R • unitPt ψ := by
              rw [← h1]
              apply Complex.ext
              · simp [unitPt, ψ, Complex.exp_mul_I, Complex.real_smul, Complex.cos_ofReal_re]
              · simp [unitPt, ψ, Complex.exp_mul_I, Complex.real_smul, Complex.sin_ofReal_re]
            calc Q = (Q * unitPt (-φx)) * unitPt φx := by
                    rw [mul_assoc, ← unitPt_add, neg_add_cancel]
                    have hu0 : unitPt 0 = 1 := by apply Complex.ext <;> simp [unitPt]
                    rw [hu0, mul_one]
              _ = (R • unitPt ψ) * unitPt φx := by rw [h2]
              _ = R • (unitPt φx * unitPt ψ) := by rw [smul_mul_assoc, mul_comm]
              _ = R • unitPt (φx + ψ) := by rw [unitPt_add]
          refine ⟨φx + ψ, ?_, hQeq.symm⟩
          have hCos : c0 ≤ Real.cos ψ := by
            have hSq : ‖x - Q‖ ^ 2 ≤ 1 := by
              rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := x) (y := Q)]
            rw [hxEq, hQeq, Complex.sq_norm, Complex.normSq_apply] at hSq
            simp only [unitPt, Complex.sub_re, Complex.sub_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hSq
            have h1 := Real.cos_sq_add_sin_sq φx
            have h2 := Real.cos_sq_add_sin_sq (φx + ψ)
            have h3 : Real.cos φx * Real.cos (φx + ψ) + Real.sin φx * Real.sin (φx + ψ) = Real.cos ψ := by
              have := Real.cos_sub (φx + ψ) φx
              rw [add_sub_cancel_left] at this
              linarith
            have hExp : (‖x‖ * Real.cos φx - R * Real.cos (φx + ψ)) * (‖x‖ * Real.cos φx - R * Real.cos (φx + ψ)) +
                (‖x‖ * Real.sin φx - R * Real.sin (φx + ψ)) * (‖x‖ * Real.sin φx - R * Real.sin (φx + ψ)) =
                ‖x‖ ^ 2 + R ^ 2 - 2 * ‖x‖ * R * Real.cos ψ := by
              calc (‖x‖ * Real.cos φx - R * Real.cos (φx + ψ)) * (‖x‖ * Real.cos φx - R * Real.cos (φx + ψ)) +
                    (‖x‖ * Real.sin φx - R * Real.sin (φx + ψ)) * (‖x‖ * Real.sin φx - R * Real.sin (φx + ψ))
                  = ‖x‖ ^ 2 * (Real.cos φx ^ 2 + Real.sin φx ^ 2) +
                      R ^ 2 * (Real.cos (φx + ψ) ^ 2 + Real.sin (φx + ψ) ^ 2) -
                      2 * ‖x‖ * R * (Real.cos φx * Real.cos (φx + ψ) + Real.sin φx * Real.sin (φx + ψ)) := by ring
                _ = ‖x‖ ^ 2 * 1 + R ^ 2 * 1 - 2 * ‖x‖ * R * Real.cos ψ := by rw [h1, h2, h3]
                _ = ‖x‖ ^ 2 + R ^ 2 - 2 * ‖x‖ * R * Real.cos ψ := by ring
            rw [hExp] at hSq
            simp only [c0]
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hAbs : |ψ| ≤ δ := by
            simp only [δ]
            split_ifs with hle1
            · rw [abs_le]; exact ⟨le_of_lt hψ_mem.1, hψ_mem.2⟩
            · push Not at hle1
              rw [← Real.arccos_cos (abs_nonneg ψ) (by rw [abs_le]; exact ⟨le_of_lt hψ_mem.1, hψ_mem.2⟩),
                Real.cos_abs]
              exact Real.arccos_le_arccos hCos
          rw [abs_le] at hAbs
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨θ, hθMem, rfl⟩
          refine ⟨by simp [circleSet, norm_unitPt, abs_of_pos hRpos], ?_⟩
          rw [dist_eq_norm]
          have hCos : c0 ≤ Real.cos (θ - φx) := by
            have hAbs : |θ - φx| ≤ δ := by rw [abs_le]; exact ⟨by linarith [hθMem.1], by linarith [hθMem.2]⟩
            simp only [δ] at hAbs
            split_ifs at hAbs with hle1
            · exact le_trans hle1 (Real.neg_one_le_cos _)
            · push Not at hle1
              have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ - φx))
                (Real.arccos_le_pi c0) hAbs
              rw [Real.cos_abs, Real.cos_arccos (le_of_lt hle1) hc0_le1] at h1
              exact h1
          have hSq : ‖x - R • unitPt θ‖ ^ 2 ≤ 1 := by
            rw [hxEq, Complex.sq_norm, Complex.normSq_apply]
            simp only [unitPt, Complex.sub_re, Complex.sub_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero]
            have h1 := Real.cos_sq_add_sin_sq φx
            have h2 := Real.cos_sq_add_sin_sq θ
            have h3 : Real.cos φx * Real.cos θ + Real.sin φx * Real.sin θ = Real.cos (θ - φx) := by
              have := Real.cos_sub θ φx; linarith
            have hExp : (‖x‖ * Real.cos φx - R * Real.cos θ) * (‖x‖ * Real.cos φx - R * Real.cos θ) +
                (‖x‖ * Real.sin φx - R * Real.sin θ) * (‖x‖ * Real.sin φx - R * Real.sin θ) =
                ‖x‖ ^ 2 + R ^ 2 - 2 * ‖x‖ * R * Real.cos (θ - φx) := by
              calc (‖x‖ * Real.cos φx - R * Real.cos θ) * (‖x‖ * Real.cos φx - R * Real.cos θ) +
                    (‖x‖ * Real.sin φx - R * Real.sin θ) * (‖x‖ * Real.sin φx - R * Real.sin θ)
                  = ‖x‖ ^ 2 * (Real.cos φx ^ 2 + Real.sin φx ^ 2) +
                      R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
                      2 * ‖x‖ * R * (Real.cos φx * Real.cos θ + Real.sin φx * Real.sin θ) := by ring
                _ = ‖x‖ ^ 2 * 1 + R ^ 2 * 1 - 2 * ‖x‖ * R * Real.cos (θ - φx) := by rw [h1, h2, h3]
                _ = ‖x‖ ^ 2 + R ^ 2 - 2 * ‖x‖ * R * Real.cos (θ - φx) := by ring
            rw [hExp]
            simp only [c0] at hCos
            rw [div_le_iff₀ (by positivity)] at hCos
            nlinarith
          exact le_of_sq_le_sq (by simpa only [one_pow] using hSq) (by norm_num)
      rw [hEqAx]
      exact (isConnected_Icc (by linarith)).image _ (continuous_unitPt.const_smul R).continuousOn
    -- Conclude `IsConnected (coveredArc R C)` since `coveredArc R C = core ∪ ⋃ x ∈ C, A x`.
    have hUnion : coveredArc R C = core ∪ ⋃ x ∈ C, {Q ∈ circleSet R | dist x Q ≤ 1} := by
      ext Q
      simp only [coveredArc, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨hQ, x, hxC, hD⟩; exact Or.inr ⟨x, hxC, hQ, hD⟩
      · rintro (hCore | ⟨x, hxC, hQ, hD⟩)
        · exact hCore_sub hCore
        · exact ⟨hQ, x, hxC, hD⟩
    rw [hUnion]
    refine ⟨hCore_conn.nonempty.mono Set.subset_union_left, ?_⟩
    have hMeet : ∀ x ∈ C, (core ∩ {Q ∈ circleSet R | dist x Q ≤ 1}).Nonempty := by
      intro x hxC
      have hmem := hCore_sub ⟨x, hxC, rfl⟩
      have hxIn := hC_sub hxC
      have hle : ‖x‖ ≤ R := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hxIn.1
      have hge : R - 1 ≤ ‖x‖ := by
        simpa [omegaExt, openDisk, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hxIn.2
      have hx0 : 0 < ‖x‖ := by linarith
      refine ⟨projCircle R x, ⟨x, hxC, rfl⟩, hmem.1, ?_⟩
      rw [dist_eq_norm, projCircle]
      have hSub : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul, one_smul]
      rw [hSub, norm_smul, Real.norm_eq_abs]
      have h1 : 1 - R / ‖x‖ ≤ 0 := by rw [sub_nonpos, one_le_div hx0]; exact hle
      rw [abs_of_nonpos h1]
      have h2 : -(1 - R / ‖x‖) * ‖x‖ = R - ‖x‖ := by field_simp; ring
      rw [h2]; linarith
    have hEq2 : core ∪ (⋃ x ∈ C, {Q ∈ circleSet R | dist x Q ≤ 1}) =
        ⋃₀ ((fun x => core ∪ {Q ∈ circleSet R | dist x Q ≤ 1}) '' C) := by
      ext Q; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sUnion, Set.mem_image]
      constructor
      · rintro (h | ⟨x, hx, hQ⟩)
        · obtain ⟨x0, hx0⟩ := hC_conn.nonempty
          exact ⟨core ∪ {Q ∈ circleSet R | dist x0 Q ≤ 1}, ⟨x0, hx0, rfl⟩, Or.inl h⟩
        · exact ⟨core ∪ {Q ∈ circleSet R | dist x Q ≤ 1}, ⟨x, hx, rfl⟩, Or.inr hQ⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, hx, h⟩
    rw [hEq2]
    obtain ⟨z0, hz0⟩ := hCore_conn.nonempty
    exact isPreconnected_sUnion z0 _ (by rintro _ ⟨x, _, rfl⟩; exact Or.inl hz0)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hCore_conn.isPreconnected).union' (hMeet x hx) (hAx_conn x hx).isPreconnected)

end Lane2

end MPSHorseshoe
end