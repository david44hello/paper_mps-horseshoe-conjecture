/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Forest.Unique

/-!
# The main theorem and the rows around it (Theorem 1.1, Corollary 1.2, Proposition 2.1, Theorems 3.1, 8.2)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Forest

/-- **Proposition 2.1 (Outer-Disk Containment):**
every maximal distance minimizer `S ⊂ ℂ` of
`M = ∂B_R(0)` at distance `r = 1` (`R > 1`) satisfies `S ⊆ cl(B_R(0))` and
`H1 S ≤ ENNReal.ofReal (L_H(R, 1))`, with `L_H(R, 1) < 2π(R - 1)`. -/
theorem prop_2_1_outer_disk
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    S ⊆ closedDisk R ∧
    H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) ∧
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) := by
  exact Lane2.prop_2_1_outer_disk_proof R hR S hS

/-- **Theorem 3.1 (Exterior rigidity for all `R > 1`):**
Every compact connected set `Σ ⊆ Ω_ext(R - 1)` of finite length that covers `∂B_R(0)` at distance `1` has
length at least `L_H(R, 1)`, with equality if and only if it is a rotated copy of the horseshoe. -/
theorem thm_3_1_exterior_rigidity (R : ℝ) (hR : 1 < R) (S : Set ℂ)
    (hComp : IsCompetitor R 1 S) (hExt : S ⊆ omegaExt (R - 1)) (hFin : H1 S ≠ ⊤) :
    horseshoeLen R 1 ≤ H1Real S ∧
    (H1Real S = horseshoeLen R 1 ↔ ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) := by
  exact exterior_rigidity R hR S hComp hExt hFin

/-- **Theorem 8.2 (No interior penetration and proof of Theorem 1.1 for `R > 1`, `r = 1`):**
(1) Every compact connected covering set has length at least `L_H(R)`;
(2) no maximal distance minimizer of `∂B_R(0)` at distance `1` meets `B_{R-1}(0)`, and every one is a rotated
    copy of the horseshoe and has length `L_H(R)`. -/
theorem thm_8_2_completion (R : ℝ) (hR : 1 < R) (S : Set ℂ) :
    (IsCompetitor R 1 S → ENNReal.ofReal (horseshoeLen R 1) ≤ H1 S) ∧
    (IsMDM R 1 S → Disjoint S (openDisk (R - 1)) ∧
      (∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) ∧ H1Real S = horseshoeLen R 1) := by
  refine ⟨fun hS => horseshoeLen_le_H1 hR hS, fun hS => ?_⟩
  obtain ⟨hsub, hle, -⟩ := Lane2.prop_2_1_outer_disk_proof R hR S hS
  have hdis := disjoint_openDisk hR hS.1 hsub hle
  have hfin : H1 S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hext : S ⊆ omegaExt (R - 1) := fun z hz h => Set.disjoint_left.mp hdis hz h
  obtain ⟨hge, hiff⟩ := exterior_rigidity R hR S hS.1 hext hfin
  have hle' : H1Real S ≤ horseshoeLen R 1 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (horseshoeLen_nonneg one_pos hR)] at h
  have heq := le_antisymm hle' hge
  exact ⟨hdis, hiff.mp heq, heq⟩

/-- Every compact connected covering set of `∂B_R(0)` at distance `r` has length at least `L_H(R, r)`. -/
theorem horseshoeLen_le_H1_of_radii {R r : ℝ} (hr : 0 < r) (hR : r < R) {S : Set ℂ} (hS : IsCompetitor R r S) :
    ENNReal.ofReal (horseshoeLen R r) ≤ H1 S := by
  have hc : 0 < 1 / r := div_pos one_pos hr
  have hR' : 1 < R / r := (one_lt_div hr).2 hR
  have hS' : IsCompetitor (R / r) 1 ((fun z : ℂ => (1 / r) • z) '' S) := by
    have h := isCompetitor_smul hc hS
    rwa [one_div_mul_eq_div, one_div_mul_cancel (ne_of_gt hr)] at h
  have h1 := horseshoeLen_le_H1 hR' hS'
  rw [Planar.H1_smulSet hc S] at h1
  rw [← smul_horseshoeLen hr hR, ENNReal.ofReal_mul hr.le]
  have h2 : ENNReal.ofReal r * ENNReal.ofReal (horseshoeLen (R / r) 1) ≤
      ENNReal.ofReal r * (ENNReal.ofReal (1 / r) * H1 S) := by gcongr
  have h3 : ENNReal.ofReal r * (ENNReal.ofReal (1 / r) * H1 S) = H1 S := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_one_div_cancel hr.ne', ENNReal.ofReal_one, one_mul]
  exact h2.trans h3.le

/-- **Theorem 1.1 (The Miranda–Paolini–Stepanov horseshoe conjecture, all `R > r > 0`):**
The horseshoe `Σ_H(R, r)` is a maximal distance minimizer of `∂B_R(0)` at distance `r`, its length is
`L_H(R, r) = 2(π - α^*)ρ + 2(√(2Rr - r²) - r)`, and every maximal distance minimizer is a rotated copy of it.
In particular a minimizer exists. -/
theorem thm_1_1_main (R r : ℝ) (hr : 0 < r) (hR : r < R) :
    IsMDM R r (horseshoeSet R r) ∧
    H1 (horseshoeSet R r) = ENNReal.ofReal (horseshoeLen R r) ∧
    ∀ S : Set ℂ, IsMDM R r S → ∃ φ : ℝ, S = rotSet φ (horseshoeSet R r) := by
  have hcomp := Lane2.horseshoeSet_isCompetitor hr hR
  have hlen : H1 (horseshoeSet R r) = ENNReal.ofReal (horseshoeLen R r) :=
    le_antisymm (Lane2.horseshoeSet_H1_le hr hR) (horseshoeLen_le_H1_of_radii hr hR hcomp)
  refine ⟨⟨hcomp, fun S' hS' => hlen.le.trans (horseshoeLen_le_H1_of_radii hr hR hS')⟩, hlen, fun S hS => ?_⟩
  have hc : 0 < 1 / r := div_pos one_pos hr
  have hR' : 1 < R / r := (one_lt_div hr).2 hR
  set S' : Set ℂ := (fun z : ℂ => (1 / r) • z) '' S
  have hS'_comp : IsCompetitor (R / r) 1 S' := by
    have h := isCompetitor_smul hc hS.1
    rwa [one_div_mul_eq_div, one_div_mul_cancel (ne_of_gt hr)] at h
  have hS'_mdm : IsMDM (R / r) 1 S' := by
    refine ⟨hS'_comp, fun A hA => ?_⟩
    have hAr : IsCompetitor R r ((fun z : ℂ => r • z) '' A) := by
      have h := isCompetitor_smul hr hA
      rwa [mul_div_cancel₀ _ (ne_of_gt hr), mul_one] at h
    have hle := hS.2 _ hAr
    rw [Planar.H1_smulSet hr A] at hle
    rw [Planar.H1_smulSet hc S]
    have hmul : ENNReal.ofReal (1 / r) * H1 S ≤ ENNReal.ofReal (1 / r) * (ENNReal.ofReal r * H1 A) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), one_div_mul_cancel (ne_of_gt hr),
        ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  obtain ⟨-, ⟨φ, hRot⟩, -⟩ := (thm_8_2_completion (R / r) hR' S').2 hS'_mdm
  have hBack : (fun z : ℂ => r • z) '' S' = S := by
    ext w; simp only [S', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [smul_smul, mul_one_div_cancel (ne_of_gt hr), one_smul]
    · intro hw
      exact ⟨(1 / r) • w, ⟨w, hw, rfl⟩, by rw [smul_smul, mul_one_div_cancel (ne_of_gt hr), one_smul]⟩
  have hComm : (fun z : ℂ => r • z) '' rotSet φ (horseshoeSet (R / r) 1) =
      rotSet φ ((fun z : ℂ => r • z) '' horseshoeSet (R / r) 1) := by
    ext w; simp only [rotSet, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r • z, ⟨z, hz, rfl⟩, by rw [Complex.real_smul, Complex.real_smul]; ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨unitPt φ * z, ⟨z, hz, rfl⟩, by rw [Complex.real_smul, Complex.real_smul]; ring⟩
  exact ⟨φ, by rw [← hBack, hRot, hComm, smul_horseshoeSet hr hR]⟩

/-- **Corollary 1.2 (Connected opaque-disk bound via `R → r⁺`):**
Every compact connected set `Γ` whose convex hull contains the open unit disk has length at least `π + 2`. -/
theorem cor_1_2_opaque (Γ : Set ℂ) (hComp : IsCompact Γ) (hConn : IsConnected Γ)
    (hOpaque : openDisk 1 ⊆ convexHull ℝ Γ) :
    ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ := by
  by_cases hTop : H1 Γ = ⊤
  · rw [hTop]; exact le_top
  · -- Finite `H1 Γ`: reduce to `Real.pi + 2 ≤ H1Real Γ`:
    suffices hReal : Real.pi + 2 ≤ H1Real Γ by
      have h1 := ENNReal.ofReal_le_ofReal hReal
      rwa [H1Real, ENNReal.ofReal_toReal hTop] at h1
    -- Bound `Γ ⊆ closedDisk K` for some `K ≥ 2`:
    obtain ⟨R₀, hR₀⟩ := hComp.isBounded.subset_closedBall (0 : ℂ)
    set K : ℝ := max R₀ 2
    have hK2 : 2 ≤ K := le_max_right _ _
    have hKsub : ∀ p ∈ Γ, ‖p‖ ≤ K := fun p hp => by
      have h := hR₀ hp
      simp only [Metric.mem_closedBall, dist_zero_right] at h
      exact le_trans h (le_max_left _ _)
    -- Support-function lemma: for every unit vector `u ∈ ℂ`, `∃ p ∈ Γ, 1 ≤ p.re * u.re + p.im * u.im`:
    have hSupport : ∀ u : ℂ, ‖u‖ = 1 → ∃ p ∈ Γ, 1 ≤ p.re * u.re + p.im * u.im := by
      intro u hu
      let f : ℂ → ℝ := fun z => z.re * u.re + z.im * u.im
      have hfCont : Continuous f :=
        (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)
      obtain ⟨p, hpΓ, hpMax⟩ := hComp.exists_isMaxOn hConn.nonempty hfCont.continuousOn
      refine ⟨p, hpΓ, ?_⟩
      have hConv : Convex ℝ {z : ℂ | f z ≤ f p} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, f, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
        have h1 := mul_le_mul_of_nonneg_left hx ha
        have h2 := mul_le_mul_of_nonneg_left hy hb
        have h3 : a * (p.re * u.re + p.im * u.im) + b * (p.re * u.re + p.im * u.im) = p.re * u.re + p.im * u.im := by
          rw [← add_mul, hab, one_mul]
        linarith
      have hHull : convexHull ℝ Γ ⊆ {z : ℂ | f z ≤ f p} := convexHull_min (fun z hz => hpMax hz) hConv
      have huSq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) hu
        rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
      by_contra hlt; push Not at hlt
      -- Pick `t ∈ (max 0 (f p), 1)` so `t • u ∈ openDisk 1 ⊆ convexHull ℝ Γ`, giving `t = f(t • u) ≤ f p < t`:
      set t : ℝ := (1 + max 0 (f p)) / 2
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith [le_max_left 0 (f p)]
      have ht1 : t < 1 := by dsimp only [t]; linarith [max_lt zero_lt_one hlt]
      have htf : f p < t := by dsimp only [t]; linarith [le_max_right 0 (f p), max_lt zero_lt_one hlt]
      have htu_in : t • u ∈ openDisk 1 := by
        simp only [openDisk, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0, hu, mul_one]
        exact ht1
      have htu_le : f (t • u) ≤ f p := hHull (hOpaque htu_in)
      have hftu : f (t • u) = t := by
        simp only [f, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        nlinarith
      linarith
    -- For every small `ρ > 0`, apply the length bound to `(1 + ρ, r')`:
    set C : ℝ := K ^ 2 - 1
    have hCpos : 0 < C := by dsimp only [C]; nlinarith
    set A : ℝ := C + 1
    have hApos : 0 < A := by dsimp only [A]; linarith
    have hLower : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / (4 * A) →
        Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ ≤ H1Real Γ := by
      intro ρ hρ0 hρLe
      set r' : ℝ := Real.sqrt (1 + C * ρ ^ 2)
      have hr'Ge1 : 1 ≤ r' := by
        dsimp only [r']; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      have hr'Pos : 0 < r' := by linarith
      have hr'Sq : r' ^ 2 = 1 + C * ρ ^ 2 := Real.sq_sqrt (by positivity)
      have hr'Le : r' ≤ 1 + C * ρ ^ 2 / 2 := by
        dsimp only [r']; rw [Real.sqrt_le_left (by positivity)]
        have hSqId : (1 + C * ρ ^ 2 / 2) ^ 2 - (1 + C * ρ ^ 2) = (C * ρ ^ 2 / 2) ^ 2 := by ring
        linarith [sq_nonneg (C * ρ ^ 2 / 2)]
      have hAρ : A * ρ ≤ 1 / 4 := by
        have h := mul_le_mul_of_nonneg_left hρLe (le_of_lt hApos)
        rwa [show A * (1 / (4 * A)) = 1 / 4 by field_simp [ne_of_gt hApos]] at h
      have hCρ : C * ρ ≤ 1 / 4 := by
        have : C * ρ ≤ A * ρ := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (le_of_lt hρ0)
        linarith
      have hr'Lt : r' < 1 + ρ := by
        have : C * ρ ^ 2 / 2 ≤ ρ / 8 := by nlinarith
        linarith
      -- Show `(fun z => ρ • z) '' Γ` is a competitor for `(1 + ρ, r')`:
      have hCompScaled : IsCompetitor (1 + ρ) r' ((fun z : ℂ => ρ • z) '' Γ) := by
        have hContS : Continuous (fun z : ℂ => ρ • z) := continuous_const_smul ρ
        refine ⟨hComp.image hContS, hConn.image _ hContS.continuousOn, ?_⟩
        intro Q hQ
        simp only [circleSet, Metric.mem_sphere, dist_zero_right] at hQ
        set u : ℂ := (1 / (1 + ρ)) • Q
        have huNorm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith)), hQ]
          field_simp
        have huSq : u.re ^ 2 + u.im ^ 2 = 1 := by
          have h := congrArg (fun x : ℝ => x ^ 2) huNorm
          rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
        have hQu : Q = (1 + ρ) • u := by
          dsimp only [u]; rw [smul_smul, mul_one_div_cancel (by linarith), one_smul]
        obtain ⟨p, hpΓ, hpSupp⟩ := hSupport u huNorm
        refine ⟨ρ • p, ⟨p, hpΓ, rfl⟩, ?_⟩
        have hpNormSq : p.re ^ 2 + p.im ^ 2 ≤ K ^ 2 := by
          have h := hKsub p hpΓ
          have hsq : ‖p‖ ^ 2 ≤ K ^ 2 := by nlinarith [norm_nonneg p]
          rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
        have hDistSq : dist (ρ • p) Q ^ 2 ≤ r' ^ 2 := by
          rw [Complex.dist_eq, hQu, Complex.sq_norm, Complex.normSq_apply, hr'Sq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hExpand : (ρ * p.re - (1 + ρ) * u.re) * (ρ * p.re - (1 + ρ) * u.re) +
              (ρ * p.im - (1 + ρ) * u.im) * (ρ * p.im - (1 + ρ) * u.im) =
              ρ ^ 2 * (p.re ^ 2 + p.im ^ 2) - 2 * ρ * (1 + ρ) * (p.re * u.re + p.im * u.im) +
              (1 + ρ) ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
          rw [hExpand, huSq]
          dsimp only [C]
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt hr'Pos) hDistSq
      -- The length bound for every covering set:
      have hH1Le : ENNReal.ofReal (horseshoeLen (1 + ρ) r') ≤ ENNReal.ofReal ρ * H1 Γ := by
        have h := horseshoeLen_le_H1_of_radii hr'Pos hr'Lt hCompScaled
        rwa [Planar.H1_smulSet hρ0 Γ] at h
      have hRealLe : horseshoeLen (1 + ρ) r' ≤ ρ * H1Real Γ := by
        have hFinRhs : ENNReal.ofReal ρ * H1 Γ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTop
        have h := (ENNReal.ofReal_le_iff_le_toReal hFinRhs).mp hH1Le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hρ0)] at h
      -- Elementary lower bound on `horseshoeLen (1 + ρ) r'`:
      have hαLe : alphaStar (1 + ρ) r' ≤ Real.pi / 2 := by
        unfold alphaStar
        have hnn : (0 : ℝ) ≤ (1 + ρ - r') / (1 + ρ) := div_nonneg (by linarith) (by linarith)
        have h := Real.arccos_le_arccos hnn
        rwa [Real.arccos_zero] at h
      have hArc : Real.pi * ρ * (1 - C * ρ / 2) ≤ 2 * (Real.pi - alphaStar (1 + ρ) r') * (1 + ρ - r') := by
        have h1 : Real.pi / 2 ≤ Real.pi - alphaStar (1 + ρ) r' := by linarith
        have h2 : ρ * (1 - C * ρ / 2) ≤ 1 + ρ - r' := by nlinarith
        have h3 : 0 ≤ ρ * (1 - C * ρ / 2) := mul_nonneg (le_of_lt hρ0) (by linarith)
        have h4 := mul_le_mul (show Real.pi ≤ 2 * (Real.pi - alphaStar (1 + ρ) r') by linarith) h2 h3 (by linarith [Real.pi_pos])
        linarith
      have hTan : ρ - A * ρ ^ 2 ≤ tStar (1 + ρ) r' := by
        unfold tStar
        set δr : ℝ := r' - 1
        have hδ0 : 0 ≤ δr := by dsimp only [δr]; linarith
        have hδLe : δr ≤ C * ρ ^ 2 / 2 := by dsimp only [δr]; linarith
        have hTargetNN : 0 ≤ r' + ρ - A * ρ ^ 2 := by
          have : A * ρ ^ 2 ≤ ρ / 4 := by
            have := mul_le_mul_of_nonneg_right hAρ (le_of_lt hρ0); linarith
          linarith
        have hSq : (r' + ρ - A * ρ ^ 2) ^ 2 ≤ 2 * (1 + ρ) * r' - r' ^ 2 := by
          have hDiff : 2 * (1 + ρ) * r' - r' ^ 2 - (r' + ρ - A * ρ ^ 2) ^ 2 =
              ((2 * A - 1) * ρ ^ 2 - 2 * δr) + 2 * A * ρ ^ 3 + 2 * A * δr * ρ ^ 2 - 2 * δr ^ 2 - A ^ 2 * ρ ^ 4 := by
            dsimp only [δr]; ring
          have hTerm1 : A * ρ ^ 2 ≤ (2 * A - 1) * ρ ^ 2 - 2 * δr := by
            have hAeq : (2 * A - 1) * ρ ^ 2 - C * ρ ^ 2 = A * ρ ^ 2 := by dsimp only [A]; ring
            linarith
          have hTerm2 : 2 * δr ^ 2 + A ^ 2 * ρ ^ 4 ≤ A * ρ ^ 2 := by
            have hδSq : 2 * δr ^ 2 ≤ C ^ 2 * ρ ^ 4 / 2 := by
              have := pow_le_pow_left₀ hδ0 hδLe 2
              have hEq : (C * ρ ^ 2 / 2) ^ 2 = C ^ 2 * ρ ^ 4 / 4 := by ring
              linarith
            have hCLeA : C ≤ A := by dsimp only [A]; linarith
            have hCA : C ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (le_of_lt hCpos) hCLeA 2
            have hC4 : C ^ 2 * ρ ^ 4 / 2 ≤ A ^ 2 * ρ ^ 4 / 2 := by
              have := mul_le_mul_of_nonneg_right hCA (pow_nonneg (le_of_lt hρ0) 4); linarith
            have hA1 : 1 ≤ A := by dsimp only [A]; linarith
            have hρ14 : ρ ≤ 1 / 4 := by
              have := mul_le_mul_of_nonneg_right hA1 (le_of_lt hρ0); linarith
            have hAρ2 : A * ρ ^ 2 ≤ 1 / 16 := by
              have := mul_le_mul hAρ hρ14 (le_of_lt hρ0) (by norm_num); linarith
            have hA2ρ4 : A ^ 2 * ρ ^ 4 ≤ (1 / 16 : ℝ) * (A * ρ ^ 2) := by
              have := mul_le_mul_of_nonneg_right hAρ2 (show 0 ≤ A * ρ ^ 2 by positivity)
              have hEq : A * ρ ^ 2 * (A * ρ ^ 2) = A ^ 2 * ρ ^ 4 := by ring
              linarith
            linarith [show 0 ≤ A * ρ ^ 2 by positivity]
          have hNN1 : 0 ≤ 2 * A * ρ ^ 3 := by positivity
          have hNN2 : 0 ≤ 2 * A * δr * ρ ^ 2 := by positivity
          linarith
        have hSqrt : r' + ρ - A * ρ ^ 2 ≤ Real.sqrt (2 * (1 + ρ) * r' - r' ^ 2) :=
          (Real.le_sqrt hTargetNN (by linarith [sq_nonneg (r' + ρ - A * ρ ^ 2)])).2 hSq
        linarith
      have hHLenLow : ρ * (Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ) ≤ horseshoeLen (1 + ρ) r' := by
        unfold horseshoeLen; linarith
      have : ρ * (Real.pi + 2 - (Real.pi * C / 2 + 2 * A) * ρ) ≤ ρ * H1Real Γ := le_trans hHLenLow hRealLe
      exact le_of_mul_le_mul_left this hρ0
    -- Take `ρ → 0⁺` via `by_contra`:
    by_contra hlt; push Not at hlt
    set gap : ℝ := Real.pi + 2 - H1Real Γ
    have hgap0 : 0 < gap := by dsimp only [gap]; linarith
    set M : ℝ := Real.pi * C / 2 + 2 * A
    have hM0 : 0 < M := by dsimp only [M]; nlinarith [Real.pi_pos]
    set ρ : ℝ := min (1 / (4 * A)) (gap / (2 * M))
    have hρ0 : 0 < ρ := lt_min (div_pos one_pos (by positivity)) (div_pos hgap0 (by positivity))
    have h1 := hLower ρ hρ0 (min_le_left _ _)
    have h2 : M * ρ ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / (4 * A)) (gap / (2 * M))) (le_of_lt hM0)
      rw [show M * (gap / (2 * M)) = gap / 2 by field_simp] at this
      exact this
    dsimp only [M, gap] at h1 h2; linarith

end MPSHorseshoe.Rows
end
