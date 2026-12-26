/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Rows.Main

/-!
# Pockets, forests and chords (Lemmas 6.1, 6.2, Theorems 6.3, 7.1)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Forest

/-- **Lemma 6.1 (Connected covered arcs and closed trapped exterior pockets):**
For compact connected `C ⊆ cl(B_R(0)) \ B_{R-1}(0)`: (1) the covered set `q(C)` is compact and connected;
(2) for every bounded connected component `𝒫` of the complement of `C ∪ cl(B_{R-1}(0))`, the closure of
`𝒫` covers no point of `∂B_R(0)` that `C` does not cover. -/
theorem lem_6_1_pockets
    (R : ℝ) (hR : 1 < R) (C : Set ℂ) (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) :
    (IsCompact (coveredArc R C) ∧ IsConnected (coveredArc R C)) ∧
    ∀ x ∈ (C ∪ closedDisk (R - 1))ᶜ,
      Bornology.IsBounded (connectedComponentIn (C ∪ closedDisk (R - 1))ᶜ x) →
      coveredArc R (closure (connectedComponentIn (C ∪ closedDisk (R - 1))ᶜ x)) ⊆ coveredArc R C := by
  obtain ⟨h1, h2⟩ := Lane2.lem_6_1_pockets_proof R hR C hC_comp hC_conn hC_sub
  refine ⟨h1, fun x hx hbdd => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = (C ∪ closedDisk (R - 1))ᶜ := ⟨_, rfl⟩
  rw [← hU] at hx hbdd ⊢
  have hUo : IsOpen U := by
    rw [hU]
    exact (hC_comp.isClosed.union Metric.isClosed_closedBall).isOpen_compl
  obtain ⟨P, hP⟩ : ∃ P : Set ℂ, P = connectedComponentIn U x := ⟨_, rfl⟩
  rw [← hP] at hbdd ⊢
  have hPo : IsOpen P := hP ▸ hUo.connectedComponentIn
  have hPU : P ⊆ U := hP ▸ connectedComponentIn_subset U x
  have hPc : IsPreconnected P := hP ▸ isPreconnected_connectedComponentIn
  have hdis : Disjoint P (C ∪ closedDisk (R - 1)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have := hPU hz
    rw [hU] at this
    exact this hz'
  refine h2 P hPo hPc hbdd hdis fun z hz => ?_
  have hzP : z ∉ P := by
    intro h
    rw [hPo.frontier_eq] at hz
    exact hz.2 h
  have hzcl : z ∈ closure P := hz.1
  have hzU : z ∉ U := by
    intro hzU
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hzcl _ hUo.connectedComponentIn (mem_connectedComponentIn hzU)
    have heq : connectedComponentIn U z = connectedComponentIn U x := by
      rw [connectedComponentIn_eq hw1, connectedComponentIn_eq (hP ▸ hw2 : w ∈ connectedComponentIn U x)]
    exact hzP (hP ▸ heq ▸ mem_connectedComponentIn hzU)
  rw [hU, Set.notMem_compl_iff] at hzU
  rcases hzU with h | h
  · exact Or.inl h
  · refine Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp h) ?_))
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hzcl (Metric.ball 0 (R - 1)) Metric.isOpen_ball (mem_ball_zero_iff.mpr hlt)
    exact Set.disjoint_left.mp hdis hw2 (Or.inr (Metric.ball_subset_closedBall hw1))

/-- **Lemma 6.2 (No two-component exterior cover):**
Let `Σ̃ ⊆ cl(B_R(0))` be a compact connected covering set of finite length. Suppose its part outside
`B_ρ(0)`, `ρ = R - 1`, contains two disjoint compact connected sets `C₁, C₂` that together cover `∂B_R(0)`,
and a connected `T ⊆ Σ̃ ∩ cl(B_ρ(0))` with `ℋ¹(T ∩ (C₁ ∪ C₂)) = 0` contains a point `u₁` of `C₁` and a point
`u₂` of `C₂` on `∂B_ρ(0)`. Then `ℋ¹(Σ̃) > L_H(R)`, and if the shorter central angle `2ψ₁` between `u₁` and
`u₂` has `ψ₁ ≥ ψ_min > 0`, the excess is at least `ρ η_2(R, ψ_min) > 0`. -/
theorem lem_6_2_no_two_comp
    (R : ℝ) (hR : 1 < R) (S C₁ C₂ T : Set ℂ)
    (hS : IsCompetitor R 1 S) (hSsub : S ⊆ closedDisk R) (hFin : H1 S ≠ ⊤)
    (hC1_comp : IsCompact C₁) (hC1_conn : IsConnected C₁) (hC1_sub : C₁ ⊆ S ∩ omegaExt (R - 1))
    (hC2_comp : IsCompact C₂) (hC2_conn : IsConnected C₂) (hC2_sub : C₂ ⊆ S ∩ omegaExt (R - 1))
    (hDisj : Disjoint C₁ C₂) (hCov : CoversCircle R 1 (C₁ ∪ C₂))
    (hT_conn : IsConnected T) (hT_sub : T ⊆ S ∩ closedDisk (R - 1)) (hT_zero : H1 (T ∩ (C₁ ∪ C₂)) = 0)
    (u₁ u₂ : ℂ) (hu₁ : u₁ ∈ C₁ ∩ T ∩ circleSet (R - 1)) (hu₂ : u₂ ∈ C₂ ∩ T ∩ circleSet (R - 1)) :
    horseshoeLen R 1 < H1Real S ∧
    ∀ ψ₁ ψmin : ℝ, 0 < ψmin → ψmin ≤ ψ₁ → ψ₁ ≤ Real.pi / 2 → dist u₁ u₂ = 2 * (R - 1) * Real.sin ψ₁ →
      0 < etaTwoComp R ψmin ∧ horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real S := by
  exact no_two_comp R hR S C₁ C₂ T hS hSsub hFin hC1_comp hC1_conn hC1_sub hC2_comp hC2_conn hC2_sub hDisj hCov hT_conn
    hT_sub hT_zero u₁ u₂ hu₁ hu₂

/-- The number of outer parts of a finite forest. -/
theorem forest_count {R : ℝ} (F : FiniteForest R) : F.m = 1 + ∑ i : Fin F.r, (F.k i - 1) := by
  exact tree_count (fun i => by have := F.hk i; omega) F.owner_injective F.isTree

/-- **Theorem 6.3 (Finite-forest full-component reduction):**
(1) Every compact connected covering set `Σ ⊆ cl(B_R(0))` of finite length has, for every `ε > 0`, a finite
full-component forest `Σ̃` of length at most `ℋ¹(Σ) + ε` which is again a compact connected covering set. Its outer
parts lie within `ε` of `Σ` and are together at most `ε` longer than the part of `Σ` outside `B_ρ(0)`, `ρ = R - 1`, and
`m = 1 + ∑ (k_i - 1)`. The case of one outer part and no tree is allowed: it occurs when one part covers alone.
This holds without any minimality.
(2) If `Σ` is a maximal distance minimizer and contains a point `x₀` with `‖x₀‖ < ρ`, then for every
`0 < ε < ε₀(ρ - ‖x₀‖, R)` there is such a forest with at least three outer parts and `ℋ¹(Σ) ≤ ℋ¹(Σ̃) ≤ ℋ¹(Σ) + ε`. By Theorem 8.2
there is no such `Σ`. -/
theorem thm_6_3_forest_reduction (R : ℝ) (hR : 1 < R) (S : Set ℂ) :
    (IsCompetitor R 1 S → S ⊆ closedDisk R → H1 S ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
      ∃ F : FiniteForest R, IsCompetitor R 1 F.toSet ∧ F.toSet ⊆ closedDisk R ∧
        H1Real F.toSet = F.totalLen ∧ F.totalLen ≤ H1Real S + ε ∧
        (∑ j : Fin F.m, H1Real (F.extComp j)) ≤ H1Real (S \ openDisk (R - 1)) + ε ∧
        (∀ j, ∀ z ∈ F.extComp j, ∃ s ∈ S, dist z s ≤ ε) ∧
        F.m = 1 + ∑ i : Fin F.r, (F.k i - 1)) ∧
    (IsMDM R 1 S → ∀ x₀ ∈ S, ‖x₀‖ < R - 1 →
      0 < epsZero (R - 1 - ‖x₀‖) R ∧
      ∀ ε : ℝ, 0 < ε → ε < epsZero (R - 1 - ‖x₀‖) R →
        ∃ F : FiniteForest R, 3 ≤ F.m ∧ IsCompetitor R 1 F.toSet ∧ F.toSet ⊆ closedDisk R ∧
          H1Real F.toSet = F.totalLen ∧ H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε) := by
  constructor
  · intro hS hsub hfin ε hε
    obtain ⟨F, h1, h2, h3⟩ := exists_forest hR hS hsub hfin hε
    obtain ⟨h4, h5, h6⟩ := toSet_isCompetitor hR F
    exact ⟨F, h4, h5, h6, h1, h2, h3, forest_count F⟩
  · intro hS x₀ hx₀ hlt
    have hdis := ((thm_8_2_completion R hR S).2 hS).1
    exact absurd (mem_ball_zero_iff.mpr hlt) (Set.disjoint_left.mp hdis hx₀)

/-- **Theorem 7.1 (Exclusion of chord-only interior forests):**
(1) A chord-only finite forest with a chord of half-gap at least `ψ ∈ (0, π/2]` has length at least
    `L_H(R) + ρ η` with `η = etaChordOf ψ > 0`, which depends on `ψ` alone (step 3 of the proof);
(2) every chord-only finite forest has length at least `L_H(R)`;
(3) if `Σ` is a maximal distance minimizer that contains a point `x₀` with `‖x₀‖ < ρ`, `δ = 1 - ‖x₀‖ / ρ`, then
    every chord-only finite forest with length between `ℋ¹(Σ)` and `ℋ¹(Σ) + ε`, `0 < ε` below the printed bound, has
    length at least `L_H(R) + ρ η_chord(δ)`. By Theorem 8.2 there is no such `Σ`. -/
theorem thm_7_1_chord_only (R : ℝ) (hR : 1 < R) :
    (∀ F : FiniteForest R, (∀ i, F.k i = 2) → ∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 →
      (∃ i : Fin F.r, ∀ ℓ : Fin (F.k i), ψ ≤ halfGap (F.terms i) ℓ) →
      0 < etaChordOf ψ ∧ horseshoeLen R 1 + (R - 1) * etaChordOf ψ ≤ F.totalLen) ∧
    (∀ F : FiniteForest R, (∀ i, F.k i = 2) → horseshoeLen R 1 ≤ F.totalLen) ∧
    (∀ S : Set ℂ, IsMDM R 1 S → ∀ x₀ ∈ S, ‖x₀‖ < R - 1 → ∀ ε : ℝ, 0 < ε →
      ε < min (epsZero (R - 1 - ‖x₀‖) R)
        ((R - 1 - ‖x₀‖) / (32 * Real.log (16 * Real.pi / ((R - 1 - ‖x₀‖) / (R - 1))))) →
      ∀ F : FiniteForest R, H1Real S ≤ F.totalLen → F.totalLen ≤ H1Real S + ε → (∀ i, F.k i = 2) →
        0 < etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ∧
        horseshoeLen R 1 + (R - 1) * etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤ F.totalLen) := by
  refine ⟨fun F hF ψ hψ0 hψ1 hψ => (forest_bound hR F).2.2 hF ψ hψ0 hψ1 hψ,
    fun F _ => (forest_bound hR F).1, fun S hS x₀ hx₀ hlt => ?_⟩
  have hdis := ((thm_8_2_completion R hR S).2 hS).1
  exact absurd (mem_ball_zero_iff.mpr hlt) (Set.disjoint_left.mp hdis hx₀)

end MPSHorseshoe.Rows
end
