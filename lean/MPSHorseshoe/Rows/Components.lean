/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Bounds
public import MPSHorseshoe.Cover.Paths

/-!
# Length bounds for end and middle components (Theorems 5.1, 5.5, Lemmas 5.6, B.7)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Cover

/-- **Theorem 5.1 (Multi-attachment end-component reduction):**
Let `C ⊆ Ω̃_1` be compact and connected, of finite length in the path metric, and contain `(1, 0)` and
`(1, Δ)`, with `R > 1` and `Δ, θ⁻, θ⁺ ≥ 0`. If `θ⁺ ≤ π` and `C` meets the covering disk `D_{-θ⁻}(R)` and the
half-plane `H̃_{Δ + θ⁺}`, then `ℋ¹(C) - Δ - θ⁻ + G_1/2 ≥ L_end(θ⁻ + Δ, θ⁺; R) - (θ⁻ + Δ) + G_1/2`.
The second part is the reflected statement: if `θ⁻ ≤ π` and `C` meets `D_{Δ + θ⁺}(R)` and `H̃_{-θ⁻}`, then
`ℋ¹(C) - Δ - θ⁺ + G_1/2 ≥ L_end(θ⁺ + Δ, θ⁻; R) - (θ⁺ + Δ) + G_1/2`. -/
theorem thm_5_1_end_reduction
    (R Δ θm θp : ℝ) (hR : 1 < R) (hΔ : 0 ≤ Δ) (hm0 : 0 ≤ θm) (hp0 : 0 ≤ θp)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C) :
    (θp ≤ Real.pi → (∃ X ∈ C, InDiskExt R (-θm) X) → (∃ X ∈ C, InHalfPlaneExt (Δ + θp) X) →
      Lend (θm + Δ) θp R - (θm + Δ) + halfG1 R ≤ (H1Ext C).toReal - Δ - θm + halfG1 R) ∧
    (θm ≤ Real.pi → (∃ X ∈ C, InHalfPlaneExt (-θm) X) → (∃ X ∈ C, InDiskExt R (Δ + θp) X) →
      Lend (θp + Δ) θm R - (θp + Δ) + halfG1 R ≤ (H1Ext C).toReal - Δ - θp + halfG1 R) := by
  have hcov := hasSmallCovers_of_H1Ext hComp hIn hFin
  constructor
  · intro _ hD hH
    have h := end_bound (a := -θm) (p := Δ) (b := Δ + θp) hR hIn hConn hcov h1 hD hH
    rw [show Δ - -θm = θm + Δ by ring, show Δ + θp - Δ = θp by ring] at h
    linarith
  · intro _ hH hD
    have h := end_bound_mirror (a := -θm) (p := 0) (b := Δ + θp) hR hIn hConn hcov h0 hH hD
    rw [show Δ + θp - 0 = θp + Δ by ring, show (0 : ℝ) - -θm = θm by ring] at h
    linarith

/-- **Lemma B.7 (Elimination of crossing Pairing 3 in the relaxed free-contact problem):**
For `α, β ∈ [0, π]` let `C ⊆ Ω̃_1` be compact and connected, of finite length, contain `u₁ = (1, 0)` and `u_d = (1, Δ)` with `Δ > 0`, and meet
`H̃_{-α}` and `H̃_{Δ + β}`. Then there are a compact connected `C' ⊆ C` with `ℋ¹(C') ≤ ℋ¹(C)` and contact points
`P⁻ ∈ H̃_{-α}`, `P⁺ ∈ H̃_{Δ + β}` in `C'` such that `C'` has the type Pairing 1 (`{u₁, P⁻} | {u_d, P⁺}`) or Pairing 2
(`{u₁, u_d} | {P⁻, P⁺}`), and no compact connected proper subset of `C'` contains `u₁`, `u_d`, `P⁻` and `P⁺`. So the crossing type
Pairing 3 is never needed. Moreover `C'` is a shortest one among all compact connected subsets of `C` that contain `u₁` and `u_d`
and meet both half-planes. -/
theorem lem_B_7_pairing3
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    ∃ C' ⊆ C, IsCompact C' ∧ IsConnected C' ∧ H1Ext C' ≤ H1Ext C ∧
      (∃ Pm ∈ C', ∃ Pp ∈ C', InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
        (IsTwoBranchTree C' (1, 0) Pm (1, Δ) Pp ∨ IsTwoBranchTree C' (1, 0) (1, Δ) Pm Pp) ∧
        ∀ D ⊆ C', IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D → Pm ∈ D → Pp ∈ D →
          D = C') ∧
      ∀ D ⊆ C, IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D →
        (∃ X ∈ D, InHalfPlaneExt (-α) X) → (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → H1Ext C' ≤ H1Ext D := by
  obtain ⟨C', hC', h2, h3, h4, h5⟩ := exists_shortest_tree hΔ hα0 hβ0 hComp hIn hConn hFin h0 h1 hMinus hPlus
  exact ⟨C', hC', h2, h3, H1Ext_mono hC', h4, h5⟩

/-- **Theorem 5.5 (Multi-attachment middle-component separation):**
Every compact connected `C ⊆ Ω̃_1` of finite length that contains `(1, 0)` and `(1, Δ)` with `Δ > 0` and
meets `H̃_{-α}` and `H̃_{Δ + β}`, where `α, β ∈ [0, π]`, satisfies `ℋ¹(C) - Δ ≥ c_{0.64}(α) + c_{0.64}(β)`. -/
theorem thm_5_5_multi_attach
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    c064 α + c064 β ≤ (H1Ext C).toReal - Δ := by
  have h := middle_bound_c064 (p := 0) (q := Δ) hΔ.le hα0 hαpi hβ0 hβpi hIn hConn
    (hasSmallCovers_of_H1Ext hComp hIn hFin) h0 h1 (by simpa using hMinus) hPlus
  linarith

/-- **Lemma 5.6 (Global non-negative and uniform strict `Λ_loose` bounds for middle components):**
Let `C ⊆ Ω̃_1` be compact and connected, of finite length, contain `(1, 0)` and `(1, Δ)` (`Δ ≥ 0`, one
attachment for `Δ = 0`), and meet `H̃_{-α}` and `H̃_{Δ + β}`, where `α, β ∈ [0, π]`. Then
(1) `ℋ¹(C) - Δ ≥ Λ_loose(α) + Λ_loose(β)`;
(2) for `θ_* ∈ (0, π/2]` the margin `η_mid(θ_*)` is positive, and it is gained whenever
    `max α β ∈ [θ_*, 2.20]`. -/
theorem lem_5_6_lambda_loose
    (Δ α β : ℝ) (hΔ : 0 ≤ Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    LambdaLoose α + LambdaLoose β ≤ (H1Ext C).toReal - Δ ∧
    ∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 →
      0 < etaMid θs ∧
      (θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ (H1Ext C).toReal - Δ - LambdaLoose α - LambdaLoose β) := by
  obtain ⟨h2, h3⟩ := middle_bound_loose (p := 0) (q := Δ) hΔ hα0 hαpi hβ0 hβpi hIn hConn
    (hasSmallCovers_of_H1Ext hComp hIn hFin) h0 h1 (by simpa using hMinus) hPlus
  refine ⟨by linarith, fun θs hθ0 hθ1 => ⟨?_, fun hle1 hle2 => ?_⟩⟩
  · exact ((Proofs.lem_5_6_lambda_loose α β hα0 hαpi hβ0 hβpi).2.2.2.1 θs hθ0 hθ1).1
  · have h4 := h3 θs hθ0 hθ1 hle1 hle2
    linarith

end MPSHorseshoe.Rows
end
