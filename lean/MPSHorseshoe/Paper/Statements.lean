/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Topology.Order.Basic
public import MPSHorseshoe.Defs.HorseshoeGeom
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Defs.PlanarForest
public import MPSHorseshoe.Defs.ExternalInputs
import MPSHorseshoe.Proofs.MiddleMulti
import MPSHorseshoe.Proofs.Lane2.Closure
import MPSHorseshoe.Proofs.Lane2.SteinerSurplus

/-!
# Paper Statement Surface — All 29 Numbered Results

This file states all 29 numbered results of *The Miranda–Paolini–Stepanov (2006) Horseshoe
Conjecture Is True* (`v1.10`, 37 pp.):
- Sections 1–8: `thm_1_1_main`, `cor_1_2_opaque`, `prop_2_1_outer_disk`, `lem_2_2_calibrations`,
  `thm_3_1_exterior_rigidity`, `lem_4_1_nonfull_split`, `thm_4_2_master_engine`,
  `thm_4_3_Fmaster_admissible`, `thm_5_1_end_reduction`, `thm_5_2_R_elim`,
  `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_5_5_multi_attach`,
  `lem_5_6_lambda_loose`, `lem_6_1_pockets`, `lem_6_2_no_two_comp`, `thm_6_3_forest_reduction`,
  `thm_6_4_annulus_order`, `thm_6_5_forest_bijection`, `thm_7_1_chord_only`,
  `thm_8_1_steiner_surplus`, `thm_8_2_completion`.
- Appendix B: `lem_B_1_M_dual`, `lem_B_2_M_half_pi`, `thm_B_3_outside_B`,
  `cor_B_4_halfplane_limit`, `lem_B_5_lambda_dual`, `cor_B_6_uncapped_sep`, `lem_B_7_pairing3`.
-/

@[expose] public section

namespace MPSHorseshoe

/-- Assembled Lane 1 analytical bundle feeding the global Lane 2 closure theorems. -/
private lemma lane1Bundle : Lane2.Lane1Bundle where
  lem_2_2 := Proofs.lem_2_2_calibrations
  thm_5_2 := Proofs.thm_5_2_R_elim
  thm_5_3 := Proofs.thm_5_3_lambda_star_props
  thm_5_4 := Proofs.thm_5_4_single_attach
  thm_5_5 := Proofs.thm_5_5_multi_attach
  lem_5_6 := Proofs.lem_5_6_lambda_loose

/-! ### Section 2: Normalization, Outer-Disk Containment, and Global Calibrations -/

/-- **Proposition 2.1 (Outer-Disk Containment):**
100% unconditional in pure Mathlib: every maximal distance minimizer `S ⊂ ℂ` of
`M = ∂B_R(0)` at distance `r = 1` (`R > 1`) satisfies `S ⊆ cl(B_R(0))` and
`H1 S ≤ ENNReal.ofReal (L_H(R, 1))`, with `L_H(R, 1) < 2π(R - 1)`. -/
theorem prop_2_1_outer_disk
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    S ⊆ closedDisk R ∧
    H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) ∧
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) :=
  Lane2.prop_2_1_outer_disk_proof R hR S hS

/-- **Lemma 2.2 (Universal Calibration Bound on Disks and Half-Planes):**
100% unconditional in `Ω̃_1 = [1, ∞) × ℝ` with exact intrinsic path metric `dExt`:
(1) `dExt(X, D_{-u}(R)) ≥ u + φ - F_1(s) - (1/2) G_1(R)`, with `Ψ_-^{(1)}(Q) ≤ -u + (1/2) G_1(R)`
    on `D_{-u}(R)` attaining equality uniquely at `Q_{-u}^*`, and symmetrically for `Ψ_+^{(1)}`
    on `D_b(R)` at `Q_b^*`;
(2) Exact wrapping / non-wrapping distance formula `dExt(X, D_{-u}(R))` for `δ = u + φ ≥ 0`;
(3) `dExt(X, H̃_{+v}) ≥ v - φ - F_1(s) + 1 - π/2` for all `v ≥ 0`. -/
theorem lem_2_2_calibrations
    (R : ℝ) (hR : 1 < R) (X : ℝ × ℝ) (hX : InOtildeOne X) :
    (∀ u : ℝ, 0 ≤ u →
      u + X.2 - F1 X.1 - halfG1 R ≤ distDiskExt R (-u) X ∧
      (∀ Q : ℝ × ℝ, InDiskExt R (-u) Q →
        psiMinus1 Q ≤ -u + halfG1 R ∧
        (psiMinus1 Q = -u + halfG1 R ↔ Q = qStarMinus R u)) ∧
      (∀ Q : ℝ × ℝ, InDiskExt R u Q →
        psiPlus1 Q ≤ -u + halfG1 R ∧
        (psiPlus1 Q = -u + halfG1 R ↔ Q = qStarPlus R u))) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u + X.2 →
      distDiskExt R (-u) X =
        if alphaStar R 1 + gammaRad X.1 ≤ u + X.2 then
          u + X.2 + F1 X.1 - halfG1 R
        else
          max 0 (Real.sqrt (X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) - r1Val R)) ∧
    (∀ v : ℝ, 0 ≤ v →
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X) :=
  Proofs.lem_2_2_calibrations R hR X hX

/-! ### Section 3: Complete Exterior Rigidity for All `R > 1` -/

/-- **Theorem 3.1 (Complete Exterior Rigidity for All `R > 1`):**
Given `PlanarContinuumH1`, every compact connected covering set `Σ ⊂ Ω_ext(R - 1)` of
`M = ∂B_R(0)` at distance `1` with `H1 Σ ≠ ⊤` satisfies `L_H(R, 1) ≤ H1Real Σ`,
with equality iff `Σ` is a rotated copy of `horseshoeSet R 1`. -/
theorem thm_3_1_exterior_rigidity
    (hCont : PlanarContinuumH1)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ)
    (hComp : IsCompetitor R 1 S) (hExt : S ⊆ omegaExt (R - 1)) (hFin : H1 S ≠ ⊤) :
    horseshoeLen R 1 ≤ H1Real S ∧
    (H1Real S = horseshoeLen R 1 ↔ ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) :=
  Lane2.thm_3_1_exterior_rigidity_proof lane1Bundle hCont R hR S hComp hExt hFin

/-! ### Section 4: Master Circle-Steiner Engine (100% Unconditional) -/

/-- **Lemma 4.1 (Non-Full Splitting Lemma):**
For any non-decreasing `W : ℝ → ℝ` on `[0, π/2]` and any non-full decomposition of
`S : CircleTerminals k` (`k ≥ 3`) at a cut-terminal into `S₁ : CircleTerminals k₁` and
`S₂ : CircleTerminals k₂` (`2 ≤ k₁, k₂ < k`) sharing only that cut-terminal with `S₂ \ {a_p}`
strictly inside one gap of `S₁`, omitting one maximum gap gives
`gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂`. -/
theorem lem_4_1_nonfull_split
    (W : ℝ → ℝ) (hW_mono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {k k₁ k₂ : ℕ} (S : CircleTerminals k) (S₁ : CircleTerminals k₁) (S₂ : CircleTerminals k₂)
    (hk3 : 3 ≤ k) (hk₁ : k₁ < k) (hk₂ : k₂ < k)
    (hSplit : k₁ + k₂ = k + 1)
    (p₁ : Fin k₁) (q₁ : Fin k₁)
    (hAdj : (p₁.val + 1) % k₁ = q₁.val)
    (hEmb : ∃ (ι₁ : Fin k₁ → Fin k) (ι₂ : Fin k₂ → Fin k),
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
      (∀ i, S₁.angle i = S.angle (ι₁ i)) ∧
      (∀ j, S₂.angle j = S.angle (ι₂ j)) ∧
      Set.range ι₁ ∪ Set.range ι₂ = Set.univ ∧
      Set.range ι₁ ∩ Set.range ι₂ = {ι₁ p₁} ∧
      (∀ j : Fin k₂, ι₂ j ≠ ι₁ p₁ →
        S₁.angle p₁ < S₂.angle j ∧
        S₂.angle j < (if p₁.val + 1 < k₁ then S₁.angle q₁ else S₁.angle q₁ + 2 * Real.pi)))
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax)
    (iMax₁ : Fin k₁) (hiMax₁ : IsMaxGapIdx S₁ iMax₁)
    (iMax₂ : Fin k₂) (hiMax₂ : IsMaxGapIdx S₂ iMax₂) :
    gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ :=
  Lane2.lem_4_1_nonfull_split_proof W hW_mono S S₁ S₂ hk3 hk₁ hk₂ hSplit p₁ q₁ hAdj hEmb
    iMax hiMax iMax₁ hiMax₁ iMax₂ hiMax₂

/-- **Theorem 4.2 (Master Circle-Steiner Lower Bound):**
Part (1) is 100% unconditional for every `W` satisfying `(A1)–(A4)`, every `k ≥ 2`, every
`S : CircleTerminals k`, and every minimal planar Euclidean Steiner tree `T` spanning `S`:
`gapSumOmit W S iMax < T.length`.
Part (2) extends to any compact connected finite-`ℋ¹` continuum `T ⊂ ℂ` spanning `S` given
`MDMExistenceAndSMT`. -/
theorem thm_4_2_master_engine
    (W : ℝ → ℝ) (hW : AdmissibleW W)
    {k : ℕ} (S : CircleTerminals k)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    (∀ (T : CircleSteinerTree S), T.IsMinimalPlanar → gapSumOmit W S iMax < T.length) ∧
    (MDMExistenceAndSMT → ∀ (T : Set ℂ), IsCompact T → IsConnected T →
      (∀ i : Fin k, unitPt (S.angle i) ∈ T) → H1 T ≠ ⊤ →
      gapSumOmit W S iMax < H1Real T) :=
  Lane2.thm_4_2_master_engine_proof W hW S iMax hiMax

/-- **Theorem 4.3 (Admissibility and Outward Breakpoints of `F_master`):**
100% unconditional: `ψ_0 ∈ (0.666239, 0.666240)`, `b_super ∈ (0.394219, 0.394220)`,
`u_C ∈ (0.885780, 0.885781)`, `F_master` is the exact least concave majorant of
`max(g_1 1_{[0, 0.30]}, Φ_0)` on `[0, ∞)` bridging `g_1` to `Φ_0` along a unique common tangent
segment `[ψ_a, ψ_b]` with `ψ_a ∈ (0.235603, 0.235604)`, `ψ_b ∈ (0.301291, 0.301292)`, and slope
`m_ab ∈ (1.674589, 1.674590)`, and satisfies `AdmissibleW Fmaster`. -/
theorem thm_4_3_Fmaster_admissible :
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
    AdmissibleW Fmaster :=
  Lane2.thm_4_3_Fmaster_admissible_proof

/-! ### Appendix B Auxiliaries & Section 5: End-Component `R`-Elimination and Middle Separation -/

/-- **Lemma B.1 (Four-Regime Dual Lower Bound for `M(α, β)` and Dominance of `Λ̃`):**
100% unconditional:
(1) For `α, β ∈ [0, π/2]`, `Mdual α β ≤ Mfunc α β`, and for `(α + β) / 2 ≤ π/3`,
    `1 / Real.cos ((α + β) / 2) - 1 ≤ Mfunc α β`;
(2) For all `u ≥ 0`, `c064 u ≤ LambdaTilde u`. -/
theorem lem_B_1_M_dual :
    (∀ α β : ℝ, 0 ≤ α → α ≤ Real.pi / 2 → 0 ≤ β → β ≤ Real.pi / 2 →
      Mdual α β ≤ Mfunc α β ∧
      ((α + β) / 2 ≤ Real.pi / 3 → 1 / Real.cos ((α + β) / 2) - 1 ≤ Mfunc α β)) ∧
    (∀ u : ℝ, 0 ≤ u → c064 u ≤ LambdaTilde u) :=
  Proofs.lem_B_1_M_dual

/-- **Lemma B.2 (Exact Value of `M(π/2, v)`):**
100% unconditional: for every `v ∈ [0, π]`, `Mfunc (Real.pi / 2) v = 1 + LambdaTilde v`. -/
theorem lem_B_2_M_half_pi (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Mfunc (Real.pi / 2) v = 1 + LambdaTilde v :=
  Proofs.lem_B_2_M_half_pi v hv0 hvpi

/-- **Theorem B.3 (Zero-Wrapping Bound Outside the Trapezoid `ℬ(R)`):**
100% unconditional: for every `R > 1` and `(u, v) ∈ ([0, ∞) × [0, π]) \ ℬ(R)`,
`u - halfG1 R + LambdaTilde v ≤ Lend u v R`. -/
theorem thm_B_3_outside_B
    (R u v : ℝ) (hR : 1 < R) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    (hOut : ¬TrapezoidB R u v) :
    u - halfG1 R + LambdaTilde v ≤ Lend u v R :=
  Proofs.thm_B_3_outside_B R u v hR hu hv0 hvpi hOut

/-- **Corollary B.4 (Half-Plane Limit of Theorem B.3):**
100% unconditional: for every `u ≥ 0` and `v ∈ [0, π]`,
`Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v))`,
and outside `ℬ_0`, `LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1`. -/
theorem cor_B_4_halfplane_limit
    (u v : ℝ) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v)) ∧
    (¬TrapezoidB0 u v → LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1) :=
  Proofs.cor_B_4_halfplane_limit u v hu hv0 hvpi

/-- **Lemma B.5 (Closed-Form Dual Lower Bound for `Λ_*(v)`):**
100% unconditional: for every `v ∈ (0, π/2]` and `ψ ∈ [π/3, π/2]` satisfying the
lower- and upper-range admissibility conditions, `min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v`. -/
theorem lem_B_5_lambda_dual
    (v ψ : ℝ) (hv0 : 0 < v) (hv : v ≤ Real.pi / 2)
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2)
    (hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2)
    (hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ Real.sqrt 3 * (1 - Real.cos v)) :
    min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v :=
  Proofs.lem_B_5_lambda_dual v ψ hv0 hv hψ1 hψ2 hLow hHigh

/-- **Theorem 5.1 (Multi-Attachment End-Component Reduction):**
Proved given the branch point `hBranch`: for any `R > 1`, `Δ ≥ 0`, `θ₁⁻ ≥ 0`, `θ₁⁺ ∈ [0, π]`, and any branch
point `X ∈ Ω̃_1` with `dExt (1, Δ) X + dExt(X, D_{-θ₁⁻}(R)) + dExt(X, H̃_{Δ + θ₁⁺}) ≤ L_C`,
shifting polar angles by `-Δ` yields
`Lend (θ₁⁻ + Δ) θ₁⁺ R - (θ₁⁻ + Δ) + halfG1 R ≤ L_C - Δ - θ₁⁻ + halfG1 R`. -/
theorem thm_5_1_end_reduction
    (R Δ θ1m θ1p L_C : ℝ) (hR : 1 < R) (hΔ : 0 ≤ Δ) (h1m : 0 ≤ θ1m)
    (h1p0 : 0 ≤ θ1p) (h1ppi : θ1p ≤ Real.pi)
    (hBranch : ∃ X : ℝ × ℝ, InOtildeOne X ∧
      dExt (1, Δ) X + distDiskExt R (-θ1m) X + distHalfPlaneExt (Δ + θ1p) X ≤ L_C) :
    Lend (θ1m + Δ) θ1p R - (θ1m + Δ) + halfG1 R ≤ L_C - Δ - θ1m + halfG1 R :=
  Proofs.thm_5_1_end_reduction R Δ θ1m θ1p L_C hR hΔ h1m h1p0 h1ppi hBranch

/-- **Theorem 5.2 (Universal `R`-Elimination Theorem):**
100% unconditional:
(1) `φ + xiElim s ≤ distDiskExt R (-u) (s, φ) - u + halfG1 R` for all `s ≥ 1, R > 1, u ≥ 0`;
(2) for `φ ≤ deltaStar s`, setting `ũ_* = deltaStar s - φ ≥ 0` gives
    `distHalfPlaneExt (-ũ_*) (s, φ) - ũ_* + π/2 - 1 ≤ φ + xiElim s`;
(3) consequently `LambdaStar v ≤ Lend u v R - u + halfG1 R` for all `R > 1, u ≥ 0, v ∈ [0, π]`. -/
theorem thm_5_2_R_elim :
    (∀ (X : ℝ × ℝ) (R u : ℝ), InOtildeOne X → 1 < R → 0 ≤ u →
      X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R) ∧
    (∀ (X : ℝ × ℝ), InOtildeOne X → X.2 ≤ deltaStar X.1 →
      let uStar := deltaStar X.1 - X.2
      0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1) ∧
    (∀ (R u v : ℝ), 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      LambdaStar v ≤ Lend u v R - u + halfG1 R) :=
  Proofs.thm_5_2_R_elim

/-- **Theorem 5.3 (Properties of `Λ_*(v)`, Uniform Strictness, and `ℬ(R)` Deficit Bound):**
100% unconditional:
(1) `Λ_*(v) = Λ̃(v) = v + 1 - π/2` on `[π/2, π]`;
(2) `Λ_*(v) = Λ̃(v) = 1 - cos v` on `[3π/8, π/2]`;
(3) `etaEnd v ≤ LambdaStar v - (v - Real.sin v)` and `0 < etaEnd v` on `(0, π/2]`, with
    `StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2))`;
(4) `deficitE u v R = 0` outside `ℬ(R)`, and universally
    `deficitE u v R ≤ max 0 (c064 v - LambdaStar v) < 389 / 10000`. -/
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
      max 0 (c064 v - LambdaStar v) < (389 / 10000 : ℝ)) :=
  Proofs.thm_5_3_lambda_star_props

/-- **Theorem 5.4 (Single-Attachment Middle-Component Separation):**
100% unconditional: for every `α, β ≥ 0`, `c064 α + c064 β ≤ Mfunc α β`. -/
theorem thm_5_4_single_attach (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    c064 α + c064 β ≤ Mfunc α β :=
  Proofs.thm_5_4_single_attach α β hα hβ

/-- **Corollary B.6 (Global Uncapped Separation):**
100% unconditional: for every `α, β ≥ 0`, `muBar α + muBar β ≤ Mfunc α β`. -/
theorem cor_B_6_uncapped_sep (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    muBar α + muBar β ≤ Mfunc α β :=
  Proofs.cor_B_6_uncapped_sep α β hα hβ

/-- **Lemma B.7 (Elimination of Crossing Pairing 3 in the Relaxed Free-Contact Problem):**
Given `PlanarJordanTopology`, any 4-terminal crossing Pairing-3 competitor admits a Pairing-1
or Pairing-2 sub-competitor of length `≤ L`. -/
theorem lem_B_7_pairing3
    (hJor : PlanarJordanTopology)
    (Δ α β L : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hP3 : ∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L) :
    (∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
    (∃ U V : ℝ × ℝ, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) :=
  Proofs.lem_B_7_pairing3 hJor Δ α β L hΔ hα0 hαpi hβ0 hβpi hP3

/-- **Theorem 5.5 (Complete Multi-Attachment Middle-Component Separation):**
Unconditional for Pairing 1 and Pairing 2 (Parts 1 & 2); full 3-pairing separation
given `PlanarJordanTopology` (Part 3). -/
theorem thm_5_5_multi_attach
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    (∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      c064 α + c064 β ≤ pairing1Len Δ α β Y X - Δ) ∧
    (∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
      c064 α + c064 β ≤ pairing2Len Δ α β U V - Δ) ∧
    (PlanarJordanTopology → ∀ L : ℝ,
      ((∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
       (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) ∨
       (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L)) →
      c064 α + c064 β ≤ L - Δ) :=
  Proofs.thm_5_5_multi_attach Δ α β hΔ hα0 hαpi hβ0 hβpi

/-- **Lemma 5.6 (Global Non-Negative and Uniform Strict `Λ_loose` Bounds for Middle Components):**
Unconditional for single-attachment, Pairing 1, and Pairing 2; full 3-pairing version
given `PlanarJordanTopology`:
(1) `Λ_loose(α) + Λ_loose(β) ≤ L - Δ`;
(2) for `θ_* ∈ (0, π/2]`, `0 < etaMid θ_*` and whenever `max α β ∈ [θ_*, 2.20]`,
    `etaMid θ_* ≤ L - Δ - Λ_loose(α) - Λ_loose(β)`. -/
theorem lem_5_6_lambda_loose
    (α β : ℝ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    (LambdaLoose α + LambdaLoose β ≤ Mfunc α β) ∧
    (∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
      LambdaLoose α + LambdaLoose β ≤ pairing1Len Δ α β Y X - Δ) ∧
    (∀ Δ : ℝ, 0 < Δ → ∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
      LambdaLoose α + LambdaLoose β ≤ pairing2Len Δ α β U V - Δ) ∧
    (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 →
      0 < etaMid θs ∧
      (θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ Mfunc α β - LambdaLoose α - LambdaLoose β ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ Y X : ℝ × ℝ, InOtildeOne Y → InOtildeOne X →
          etaMid θs ≤ pairing1Len Δ α β Y X - Δ - LambdaLoose α - LambdaLoose β) ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ U V : ℝ × ℝ, InOtildeOne U → InOtildeOne V →
          etaMid θs ≤ pairing2Len Δ α β U V - Δ - LambdaLoose α - LambdaLoose β))) ∧
    (PlanarJordanTopology → ∀ Δ L : ℝ, 0 < Δ →
      ((∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
       (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L) ∨
       (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L)) →
      LambdaLoose α + LambdaLoose β ≤ L - Δ ∧
      (∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ L - Δ - LambdaLoose α - LambdaLoose β)) :=
  Proofs.lem_5_6_lambda_loose α β hα0 hαpi hβ0 hβpi

/-! ### Section 6: Finite Full-Component Forest Reduction, Pockets, Ordering & Gap Bijection -/

/-- **Lemma 6.1 (Connected Covered Arcs and Closed Trapped Exterior Pockets):**
(1) Unconditional: `coveredArc R C` is compact and connected in `ℂ` for any compact connected
    `C ⊆ cl(B_R(0)) ∩ Ω_ext(R - 1)` (`R > 1`);
(2) Given `PlanarJordanTopology`: any bounded component `𝒫` of `ℂ \ (C ∪ cl(B_{R-1}(0)))`
    satisfies `coveredArc R (closure 𝒫) ⊆ coveredArc R C`. -/
theorem lem_6_1_pockets
    (R : ℝ) (hR : 1 < R) (C : Set ℂ)
    (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) :
    (IsCompact (coveredArc R C) ∧ IsConnected (coveredArc R C)) ∧
    (PlanarJordanTopology → ∀ P : Set ℂ,
      IsOpen P → IsPreconnected P → Bornology.IsBounded P →
      Disjoint P (C ∪ closedDisk (R - 1)) → frontier P ⊆ C ∪ circleSet (R - 1) →
      coveredArc R (closure P) ⊆ coveredArc R C) :=
  Lane2.lem_6_1_pockets_proof R hR C hC_comp hC_conn hC_sub

/-- **Lemma 6.2 (No Two-Component Exterior Cover):**
Given `PlanarJordanTopology`, any two disjoint compact connected exterior sets `C₁, C₂`
covering `M` bridged across `B_ρ(0)` at central angle `2ψ₁ ∈ (0, π]` (`ψ₁ ≥ ψ_min > 0`)
satisfy `L_H(R, 1) + (R - 1) * etaTwoComp R ψ_min ≤ H1Real C₁ + H1Real C₂ + H1Real T`
and `0 < etaTwoComp R ψ_min`. -/
theorem lem_6_2_no_two_comp
    (hJor : PlanarJordanTopology)
    (R ψ₁ ψmin : ℝ) (hR : 1 < R) (hψmin0 : 0 < ψmin) (hψmin : ψmin ≤ ψ₁) (hψ1 : ψ₁ ≤ Real.pi / 2)
    (C₁ C₂ T : Set ℂ)
    (hC1_comp : IsCompact C₁) (hC1_conn : IsConnected C₁)
    (hC2_comp : IsCompact C₂) (hC2_conn : IsConnected C₂)
    (hC1_sub : C₁ ⊆ closedDisk R ∩ omegaExt (R - 1))
    (hC2_sub : C₂ ⊆ closedDisk R ∩ omegaExt (R - 1))
    (hDisj : Disjoint C₁ C₂) (hCov : CoversCircle R 1 (C₁ ∪ C₂))
    (hFin1 : H1 C₁ ≠ ⊤) (hFin2 : H1 C₂ ≠ ⊤) (hFinT : H1 T ≠ ⊤)
    (hTlen : 2 * (R - 1) * Real.sin ψ₁ ≤ H1Real T) :
    0 < etaTwoComp R ψmin ∧
    horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real C₁ + H1Real C₂ + H1Real T :=
  Lane2.lem_6_2_no_two_comp_proof lane1Bundle hJor R ψ₁ ψmin hR hψmin0 hψmin hψ1 C₁ C₂ T
    hC1_comp hC1_conn hC2_comp hC2_conn hC1_sub hC2_sub hDisj hCov hFin1 hFin2 hFinT hTlen

/-- **Theorem 6.3 (Coarea Finite-Forest Full-Component Reduction):**
Given `MDMExistenceAndSMT`, any MDM `Σ` intersecting `Int(B_ρ(0))` at `x₀` (`d₀ = ρ - ‖x₀‖ > 0`)
admits for every `ε ∈ (0, ε₀(d₀, R))` a `FiniteForestApprox R` with `m ≥ 3` essential exterior
components and `H1Real Σ ≤ F.totalLen ≤ H1Real Σ + ε`. -/
theorem thm_6_3_forest_reduction
    (hMDM : MDMExistenceAndSMT)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S)
    (x₀ : ℂ) (hx₀ : x₀ ∈ S) (hx₀_in : ‖x₀‖ < R - 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < epsZero (R - 1 - ‖x₀‖) R) :
    0 < epsZero (R - 1 - ‖x₀‖) R ∧
    ∃ F : FiniteForestApprox R, H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε :=
  Lane2.thm_6_3_forest_reduction_proof lane1Bundle hMDM R hR S hS x₀ hx₀ hx₀_in ε hε0 hε

/-- **Theorem 6.4 (Attachment Hulls and Non-Crossing Annulus Ordering):**
Given `PlanarJordanTopology`, every `FiniteForestApprox R` satisfies either
`L_H(R, 1) + (R - 1) * G_1(R) ≤ F.totalLen` or admits an ordered `PlanarArcForest F.m F.r`
with largest omitted gap `β_{m-1}` and non-negative reaches obeying the exact `2π`
angle-partition identity. -/
theorem thm_6_4_annulus_order
    (hJor : PlanarJordanTopology)
    (R : ℝ) (hR : 1 < R) (F : FiniteForestApprox R) :
    (horseshoeLen R 1 + (R - 1) * G1 R ≤ F.totalLen) ∨
    (∃ (P : PlanarArcForest F.m F.r) (_ : Fin F.m ≃ Fin F.m) (θm θp : Fin F.m → ℝ),
      (∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen) ∧
      (∀ j : Fin F.m, 0 ≤ θm j ∧ 0 ≤ θp j) ∧
      (∑ j : Fin F.m, (P.arcR j - P.arcL j)) +
        (θm ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩ +
         θp ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩) +
        (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi ∧
      (∀ j : Fin (F.m - 1),
        let jL : Fin F.m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩
        let jR : Fin F.m := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
        θp jL ≤ Real.pi ∧ θm jR ≤ Real.pi ∧ θp jL + θm jR = P.gapLen j)) :=
  Lane2.thm_6_4_annulus_order_proof hJor R hR F

/-- **Theorem 6.5 (Planar Forest Gap-Assignment Bijection & Forest-to-Single-Tree Lift):**
100% unconditional combinatorial induction on `r ≥ 1`:
(1) There exists an explicit bijection `e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1)`
    assigning each non-omitted gap `β_j` to a non-root gap `G_{i, ℓ}` of `V_i` with
    `G_{i, ℓ}.left ≤ β_j.left` and `β_j.right ≤ G_{i, ℓ}.right` (hence `|β_j| ≤ |G_{i, ℓ}|`);
(2) For any non-decreasing `W : ℝ → ℝ` on `[0, π/2]`, when `β_{m-1}` is the largest gap,
    `∑_j W(|β_j| / 2) ≤ ∑_i ∑_{ℓ ≠ ℓ_max(i)} W(|G_{i, ℓ}| / 2)`. -/
theorem thm_6_5_forest_bijection
    {m r : ℕ} (F : PlanarArcForest m r) :
    (∃ e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2) ∧
    (∀ (W : ℝ → ℝ), MonotoneOn W (Set.Icc 0 (Real.pi / 2)) →
      (∀ j : Fin (m - 1), F.gapLen j ≤ F.omittedGapLen) →
      ∀ (iMax : (i : Fin r) → Fin (F.k i)),
        (∀ i : Fin r, ∀ ℓ : Fin (F.k i),
          (if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) ≤
          (if h : (iMax i).val + 1 < F.k i then F.compGapLen i ⟨(iMax i).val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i)) →
        ∑ j : Fin (m - 1), W (F.gapLen j / 2) ≤
          ∑ i : Fin r, ∑ ℓ ∈ Finset.univ.erase (iMax i),
            W ((if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) / 2)) :=
  Lane2.thm_6_5_forest_bijection_proof F

/-! ### Section 7: Complete Elimination of All Chord-Only Interior Forests -/

/-- **Theorem 7.1 (Complete Elimination of All Chord-Only Interior Forests):**
Given `PlanarContinuumH1` and `PlanarJordanTopology`, any chord-only (`k_i = 2` for all `i`)
`FiniteForestApprox R` approximating an interior-penetrating MDM `Σ` within
`ε < min(ε₀(d₀, R), d₀ / (32 ln(16π/δ)))` satisfies
`L_H(R, 1) + (R - 1) * etaChord δ ≤ F.totalLen` with `0 < etaChord δ` independent of `ε`. -/
theorem thm_7_1_chord_only
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S)
    (x₀ : ℂ) (hx₀ : x₀ ∈ S) (hx₀_in : ‖x₀‖ < R - 1)
    (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < min (epsZero (R - 1 - ‖x₀‖) R)
                  ((R - 1 - ‖x₀‖) / (32 * Real.log (16 * Real.pi / ((R - 1 - ‖x₀‖) / (R - 1))))))
    (F : FiniteForestApprox R)
    (hLow : H1Real S ≤ F.totalLen) (hHigh : F.totalLen ≤ H1Real S + ε)
    (hChord : ∀ i : Fin F.r, F.k i = 2) :
    0 < etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ∧
    horseshoeLen R 1 + (R - 1) * etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤ F.totalLen :=
  Lane2.thm_7_1_chord_only_proof lane1Bundle hCont hJor R hR S hS x₀ hx₀ hx₀_in ε hε0 hε F hLow hHigh hChord

/-! ### Section 8 & Section 1: Quantitative Circle-Steiner Surplus, Main Theorem, and Opaque Disk -/

/-- **Theorem 8.1 (Quantitative Circle-Steiner Surplus):**
100% unconditional: for every `κ ≥ 3`, every `S : CircleTerminals κ`, and every planar
embedded straight-line tree `T` spanning `S` with nonzero edges, degree-1 terminal leaves on `S¹`,
and `120°` force-balanced trivalent interior vertices in `B_1(0)` (`T.IsFull` and `T.IsPlanar`,
covering both full length-minimizing Euclidean Steiner trees and stationary non-minimizing
configurations satisfying the same hypotheses), omitting one maximum gap `iMax`,
`(780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax`. -/
theorem thm_8_1_steiner_surplus
    {κ : ℕ} (hκ : 3 ≤ κ) (S : CircleTerminals κ)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin κ) (hiMax : IsMaxGapIdx S iMax) :
    (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax :=
  Lane2.thm_8_1_steiner_surplus_proof hκ S T hFull hPlanar iMax hiMax

/-- **Theorem 8.2 (No Interior Penetration and Normalized Main Theorem for `R > 1`):**
Given `PlanarContinuumH1`, `PlanarJordanTopology`, and `MDMExistenceAndSMT`, no MDM `Σ` of
`∂B_R(0)` at distance `1` (`R > 1`) intersects `Int(B_{R-1}(0))`, and hence `Σ` is uniquely
up to rotation `horseshoeSet R 1` with `H1Real Σ = horseshoeLen R 1`. -/
theorem thm_8_2_completion
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    Disjoint S (openDisk (R - 1)) ∧
    (∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) ∧
    H1Real S = horseshoeLen R 1 :=
  Lane2.thm_8_2_completion_proof lane1Bundle (@Lane2.thm_8_1_steiner_surplus_proof) hCont hJor hMDM R hR S hS

/-- **Theorem 1.1 (The Miranda–Paolini–Stepanov Horseshoe Conjecture, All `R > r > 0`):**
Scaling Theorem 8.2 back by `r > 0`: for every `R > r > 0`, every maximal distance minimizer
`S ⊂ ℂ` of `∂B_R(0)` at distance `r` is uniquely up to rotation about the origin the symmetric
optimal horseshoe `horseshoeSet R r`, with exact length `H1Real S = horseshoeLen R r`. -/
theorem thm_1_1_main
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (R r : ℝ) (hr : 0 < r) (hR : r < R) (S : Set ℂ) (hS : IsMDM R r S) :
    (∃ φ : ℝ, S = rotSet φ (horseshoeSet R r)) ∧
    H1Real S = horseshoeLen R r :=
  Lane2.thm_1_1_main_proof lane1Bundle (@Lane2.thm_8_1_steiner_surplus_proof) hCont hJor hMDM R r hr hR S hS

/-- **Corollary 1.2 (Connected Opaque-Disk Theorem via `R → r⁺`):**
Given `PlanarContinuumH1`, `PlanarJordanTopology`, and `MDMExistenceAndSMT` (invoked only via
`thm_1_1_main` and MDM existence), every compact connected set `Γ ⊂ ℂ` satisfying
`openDisk 1 ⊆ convexHull ℝ Γ` has `ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ`. -/
theorem cor_1_2_opaque
    (hCont : PlanarContinuumH1) (hJor : PlanarJordanTopology) (hMDM : MDMExistenceAndSMT)
    (Γ : Set ℂ) (hComp : IsCompact Γ) (hConn : IsConnected Γ)
    (hOpaque : openDisk 1 ⊆ convexHull ℝ Γ) :
    ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ :=
  Lane2.cor_1_2_opaque_proof lane1Bundle (@Lane2.thm_8_1_steiner_surplus_proof) hCont hJor hMDM Γ hComp hConn hOpaque

end MPSHorseshoe
end
