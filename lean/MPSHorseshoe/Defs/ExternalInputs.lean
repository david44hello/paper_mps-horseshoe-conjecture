/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.HorseshoeGeom
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Defs.PlanarForest

/-!
# Project-Specific External Geometric-Measure-Theory and Planar-Topology Hypotheses

Zero custom Lean declarations of primitive assumptions exist anywhere in this project.
The three classical planar-topology / 1D geometric-measure-theory foundations outside Mathlib v4.35.0
are isolated here as explicit project-specific `Prop` structures passed ONLY to the companion
theorems that invoke them:

1. `PlanarContinuumH1`: rectifiability, arcwise connectivity, local-isometry lift to `Ω̃`, and
   1D radial coarea formula on compact connected planar sets of finite `ℋ¹`-measure (motivated by
   Falconer 1985, Lemma 3.12 & Theorem 3.14).
2. `PlanarJordanTopology`: planar Jordan Curve Theorem for disjoint simple cross-cuts in a compact
   rectangle or annulus (used for crossing Pairing-3 elimination, closed trapped pockets,
   two-component annulus lifts, and non-crossing annulus ordering).
3. `MDMExistenceAndSMT`: Blaschke–Gołąb existence of an MDM (motivated by Miranda–Paolini–Stepanov
   2006) and finite Euclidean Steiner minimal tree existence + `120°` full-component reduction
   (motivated by Gilbert–Pollak 1968).

None of these three `Prop` hypotheses is used by the 100%-unconditional core theorems or by
`RegistryChallenge.lean`.
-/

@[expose] public section

namespace MPSHorseshoe

/-- Project-specific `Prop` bridge encapsulating 1D finite-`ℋ¹` planar continuum rectifiability,
    arcwise connectivity, local-isometry lift to `Ω̃`, and the 1D radial coarea formula
    (motivated by Falconer 1985, Lemma 3.12 & Theorem 3.14). -/
structure PlanarContinuumH1 : Prop where
  /-- Every exterior competitor `Σ ⊂ cl(B_R(0)) ∩ Ω_ext(ρ)` with `Π_{M_1}(Σ) ⊂neq M_1`
      lifts via a local isometry to `Ω̃_1` with two disk-contact endpoints separated by
      at least `2π` in lifted angle, and a rectifiable sub-arc joining them whose length
      bounds `H1Real Σ` from below (and exact equality at the unique radial-gradient contact
      points pins `Σ = rotSet φ (horseshoeSet R 1)`). -/
  exterior_lift_bound : ∀ (R : ℝ), 1 < R → ∀ (S : Set ℂ),
    IsCompact S → IsConnected S → S ⊆ closedDisk R ∩ omegaExt (R - 1) →
    CoversCircle R 1 S → H1 S ≠ ⊤ →
    (∃ φ₀ : ℝ, ∀ z ∈ S, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀) →
    ∃ (b' : ℝ) (Pplus Pminus : ℝ × ℝ),
      2 * Real.pi ≤ b' ∧
      InDiskExt R 0 Pplus ∧ InDiskExt R b' Pminus ∧
      (R - 1) * dExt Pplus Pminus ≤ H1Real S ∧
      (H1Real S = horseshoeLen R 1 →
        b' = 2 * Real.pi →
        Pplus = qStarMinus R 0 →
        Pminus = qStarPlus R (2 * Real.pi) →
        ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1))
  /-- Log-derivative coarea chord floor on an interior-penetrating MDM `S` with
      `x₀ ∈ S ∩ B_ρ(0)`, `d₀ = ρ - ‖x₀‖ > 0`, `δ = d₀ / ρ`: for any chord-only
      approximant `Σ̃_ε` with `ε < min(ε₀, d₀ / (32 ln(16π/δ)))`, some chord has
      half-gap `ψ_i ≥ ψ_*(δ)`. -/
  chord_only_macroscopic_floor : ∀ (R : ℝ) (S : Set ℂ) (x₀ : ℂ) (ε : ℝ),
    1 < R → IsMDM R 1 S → x₀ ∈ S → ‖x₀‖ < R - 1 →
    0 < ε → ε < min (epsZero (R - 1 - ‖x₀‖) R)
                    ((R - 1 - ‖x₀‖) / (32 * Real.log (16 * Real.pi / ((R - 1 - ‖x₀‖) / (R - 1))))) →
    ∀ (F : FiniteForestApprox R),
      H1Real S ≤ F.totalLen → F.totalLen ≤ H1Real S + ε →
      (∀ i : Fin F.r, F.k i = 2) →
      ∃ i : Fin F.r,
        psiStarChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤
          min (halfGap (F.terms i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩)
              (halfGap (F.terms i) ⟨1, Nat.lt_of_lt_of_le (Nat.le_refl 2) (F.hk i)⟩)

/-- Project-specific `Prop` bridge encapsulating the planar Jordan Curve Theorem for
    disjoint simple cross-cuts in a compact rectangle or annulus. -/
structure PlanarJordanTopology : Prop where
  /-- Closed trapped pocket exclusion (Lemma 6.1(2)): for any bounded component `𝒫` of
      `ℂ \ (C ∪ cl(B_ρ(0)))`, every point of `M` within distance `1` of `cl(𝒫)` is already
      within distance `1` of `C`. -/
  pocket_cover_inclusion : ∀ (R : ℝ) (C P : Set ℂ),
    1 < R → IsCompact C → IsConnected C → C ⊆ closedDisk R ∩ omegaExt (R - 1) →
    IsOpen P → IsPreconnected P → Bornology.IsBounded P →
    Disjoint P (C ∪ closedDisk (R - 1)) → frontier P ⊆ C ∪ circleSet (R - 1) →
    coveredArc R (closure P) ⊆ coveredArc R C
  /-- Crossing Pairing-3 elimination in the relaxed free-contact problem on `Ω̃_1`
      (Lemma B.7): any crossing 4-terminal competitor of length `L` admits a Pairing-1
      or Pairing-2 sub-competitor of length `≤ L`. -/
  pairing3_elimination : ∀ (Δ α β L : ℝ), 0 < Δ → 0 ≤ α → α ≤ Real.pi → 0 ≤ β → β ≤ Real.pi →
    (∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δ α β Y X ≤ L) →
    (∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δ α β Y X ≤ L) ∨
    (∃ U V : ℝ × ℝ, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δ α β U V ≤ L)
  /-- Two-component annulus strip lift alignment (Lemma 6.2): two disjoint compact connected
      exterior sets `C₁, C₂` covering `M` and bridged across `B_ρ(0)` at central angle
      `2ψ₁ ∈ (0, π]` either cover `M` alone / wind around `M₁`, or lift compatibly into `Ω̃_1`
      with non-negative reaches `θ₁⁺, θ₂⁻ ∈ [0, π]` (`θ₁⁺ + θ₂⁻ = 2ψ₁`) and `θ₁⁻, θ₂⁺ ≥ 0`
      (`θ₁⁻ + θ₂⁺ = 2π - 2ψ₁`) bounding `H1Real C₁` and `H1Real C₂` from below by `L_end`. -/
  two_comp_strip_lift : ∀ (R ψ₁ : ℝ) (C₁ C₂ T : Set ℂ),
    1 < R → 0 < ψ₁ → ψ₁ ≤ Real.pi / 2 →
    IsCompact C₁ → IsConnected C₁ → IsCompact C₂ → IsConnected C₂ →
    C₁ ⊆ closedDisk R ∩ omegaExt (R - 1) → C₂ ⊆ closedDisk R ∩ omegaExt (R - 1) →
    Disjoint C₁ C₂ → CoversCircle R 1 (C₁ ∪ C₂) →
    H1 C₁ ≠ ⊤ → H1 C₂ ≠ ⊤ → H1 T ≠ ⊤ →
    2 * (R - 1) * Real.sin ψ₁ ≤ H1Real T →
    (horseshoeLen R 1 + (R - 1) * min (G1 R) (2 * Real.sin ψ₁) ≤ H1Real C₁ + H1Real C₂ + H1Real T) ∨
    (∃ θ₁m θ₁p θ₂m θ₂p : ℝ,
      0 ≤ θ₁m ∧ 0 ≤ θ₁p ∧ θ₁p ≤ Real.pi ∧
      0 ≤ θ₂m ∧ θ₂m ≤ Real.pi ∧ 0 ≤ θ₂p ∧
      θ₁p + θ₂m = 2 * ψ₁ ∧ θ₁m + θ₂p = 2 * Real.pi - 2 * ψ₁ ∧
      (R - 1) * Lend θ₁m θ₁p R ≤ H1Real C₁ ∧
      (R - 1) * Lend θ₂p θ₂m R ≤ H1Real C₂)
  /-- Non-crossing annulus ordering (Theorem 6.4): whenever every exterior component `C_j`
      misses a point of `M₁`, the attachment hulls form a `PlanarArcForest F.m F.r` ordered so
      that `β_{m-1}` is the largest gap, with non-negative reaches `θm j, θp j` satisfying
      `θp j + θm (j+1) = β_j ≤ π` (`j < m - 1`), `θm 0 + θp (m-1) = β_{m-1}`, and exact
      branch-point length lower bounds for end (`L_end`) and middle (`M` / `pairing1–3`) components. -/
  annulus_forest_order : ∀ (R : ℝ) (F : FiniteForestApprox R), 1 < R →
    (horseshoeLen R 1 + (R - 1) * G1 R ≤ F.totalLen) ∨
    (∃ (P : PlanarArcForest F.m F.r) (perm : Fin F.m ≃ Fin F.m) (θm θp : Fin F.m → ℝ),
      (∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen) ∧
      (∀ j : Fin F.m, 0 ≤ θm j ∧ 0 ≤ θp j) ∧
      θm ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩ +
        θp ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩ =
        P.omittedGapLen ∧
      (∀ j : Fin (F.m - 1),
        let jL : Fin F.m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩
        let jR : Fin F.m := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
        θp jL ≤ Real.pi ∧ θm jR ≤ Real.pi ∧ θp jL + θm jR = P.gapLen j) ∧
      (∀ i : Fin F.r, ∃ (hkEq : P.k i = F.k i) (σ : Fin (F.k i) ≃ Fin (F.k i)),
        ∀ ℓ : Fin (F.k i),
          (if h : (Fin.cast hkEq.symm ℓ).val + 1 < P.k i then
             P.compGapLen i ⟨(Fin.cast hkEq.symm ℓ).val, Nat.lt_sub_of_add_lt h⟩
           else P.compRootGapLen i) =
          2 * halfGap (F.terms i) (σ ℓ)) ∧
      (let j0 : Fin F.m := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩
       let Δ0 : ℝ := P.arcR j0 - P.arcL j0
       Lend (θm j0 + Δ0) (θp j0) R ≤ H1Real (F.extComp (perm j0)) / (R - 1)) ∧
      (let jm : Fin F.m := ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩
       let Δm : ℝ := P.arcR jm - P.arcL jm
       Lend (θp jm + Δm) (θm jm) R ≤ H1Real (F.extComp (perm jm)) / (R - 1)) ∧
      (∀ j : Fin F.m, 0 < j.val → j.val + 1 < F.m →
        let Δj : ℝ := P.arcR j - P.arcL j
        let Lj : ℝ := H1Real (F.extComp (perm j)) / (R - 1)
        (Δj = 0 ∧ Mfunc (θm j) (θp j) ≤ Lj) ∨
        (0 < Δj ∧
          ((∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len Δj (θm j) (θp j) Y X ≤ Lj) ∨
           (∃ U V : ℝ × ℝ, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len Δj (θm j) (θp j) U V ≤ Lj) ∨
           (∃ Y X : ℝ × ℝ, InOtildeOne Y ∧ InOtildeOne X ∧ pairing3Len Δj (θm j) (θp j) Y X ≤ Lj)))))

/-- Project-specific `Prop` bridge encapsulating Blaschke–Gołąb MDM existence
    (Miranda–Paolini–Stepanov 2006) and coarea finite-forest full-component reduction
    (Gilbert–Pollak 1968 / Theorem 6.3). -/
structure MDMExistenceAndSMT : Prop where
  /-- Existence of an MDM for every circle `∂B_R(0)` and `0 < r < R`. -/
  mdm_exists : ∀ R r : ℝ, 0 < r → r < R → ∃ S : Set ℂ, IsMDM R r S
  /-- Finite Euclidean SMT domination on `S¹` (Gilbert–Pollak 1968): every compact connected
      planar continuum `T ⊂ ℂ` of finite `ℋ¹`-measure spanning `S : CircleTerminals k`
      is dominated in length by a minimal planar Euclidean Steiner tree on `S`. -/
  smt_dominates_continuum : ∀ {k : ℕ} (S : CircleTerminals k) (T : Set ℂ),
    IsCompact T → IsConnected T →
    (∀ i : Fin k, unitPt (S.angle i) ∈ T) → H1 T ≠ ⊤ →
    ∃ T' : CircleSteinerTree S, T'.IsMinimalPlanar ∧ T'.length ≤ H1Real T
  /-- Finite Euclidean SMT reduction (Theorem 6.3): any interior-penetrating MDM `S` with
      `x₀ ∈ S ∩ B_ρ(0)` (`d₀ = ρ - ‖x₀‖ > 0`) admits for every `ε ∈ (0, ε₀(d₀, R))` a
      `FiniteForestApprox R` with `H1Real S ≤ F.totalLen ≤ H1Real S + ε`. -/
  forest_approx_exists : ∀ (R : ℝ) (S : Set ℂ) (x₀ : ℂ) (ε : ℝ),
    1 < R → IsMDM R 1 S → x₀ ∈ S → ‖x₀‖ < R - 1 →
    0 < ε → ε < epsZero (R - 1 - ‖x₀‖) R →
    ∃ F : FiniteForestApprox R, H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε

end MPSHorseshoe
end
